--
-- INFOB3CC Concurrency
-- Practical 1: IBAN calculator
--
-- https://ics-websites.science.uu.nl/docs/vakken/b3cc/assessment.html
--
module IBAN (

  Mode(..), Config(..),
  count, list, search

) where

import Control.Concurrent
import Crypto.Hash.SHA1
import Data.Atomics                                       ( readForCAS, casIORef, peekTicket, Ticket )
import Data.IORef
import Data.List                                          ( elemIndex )
import Data.Word
import Data.Maybe                                         ( fromJust )
import System.Environment
import System.IO
import Data.ByteString.Char8                              ( ByteString )
import qualified Data.ByteString                          as B
import qualified Data.ByteString.Char8                    as B8


-- -----------------------------------------------------------------------------
-- 0. m-test
-- -----------------------------------------------------------------------------

-- Perform the m-test on 'number'. Use `div` and `mod` to extract digits from
-- the number; do not use `show`, as it is too slow.

calculate :: Int -> Int -> Int
calculate number mult
  | number < 10 = number * mult
  | otherwise = (number `mod` 10) * mult + calculate (number `div` 10) (mult + 1)

mtest :: Int -> Int -> Bool
mtest m number = ((calculate number 1) `mod` m) == 0


-- -----------------------------------------------------------------------------
-- 1. Counting mode (3pt)
-- -----------------------------------------------------------------------------

makeCountList :: Int -> Int -> Int -> Int -> [Int]
makeCountList times jump lower upper = if times > 0 
                                       then if calculation >= upper then makeCountList (times - 1) jump lower upper else calculation : (makeCountList (times - 1) jump lower upper)
                                       else []
  where calculation = lower + jump * (times - 1)

casLoop :: IORef Int -> Ticket Int -> Int -> IO ()
casLoop ref oldTicket acc = do let newValue = peekTicket oldTicket + acc
                               (success, ticket) <- casIORef ref oldTicket newValue
                               if success then return () else casLoop ref ticket acc
                         
countFunction :: Int -> Int -> Int
countFunction m number = if mtest m number then 1 else 0

countLoop :: Int -> Int -> Int -> Int -> Int -> Int
countLoop m jump lower upper acc 
  | lower >= upper = acc
  | otherwise = let add = countFunction m lower
                in countLoop m jump (lower + jump) upper (acc + add)

countHelper :: Config -> IORef Int -> Int -> IO ()
countHelper config ref number = do let total = countLoop (cfgModulus config) (cfgThreads config) (cfgLower config + number) (cfgUpper config) 0
                                   oldTicket <- readForCAS ref 
                                   casLoop ref oldTicket total

count :: Config -> IO Int
count config = do ref <- newIORef 0
                  forkThreads (cfgThreads config) (countHelper config ref)
                  value <- readIORef ref
                  return value

-- -----------------------------------------------------------------------------
-- 2. List mode (3pt)
-- -----------------------------------------------------------------------------

listHelper :: Handle -> Int -> MVar Int -> MVar Int -> Int -> Int -> IO ()
listHelper handle m mvarCurrent mvarSequence upper number = do testValue <- takeMVar mvarCurrent
                                                               if testValue >= upper
                                                               then do putMVar mvarCurrent testValue
                                                               else do putMVar mvarCurrent (testValue + 1)
                                                                       if mtest m testValue
                                                                       then do sequence <- takeMVar mvarSequence
                                                                               hPutStrLn handle ((show sequence) ++ " " ++ (show testValue))
                                                                               putMVar mvarSequence (sequence + 1)
                                                                               listHelper handle m mvarCurrent mvarSequence upper number
                                                                       else do listHelper handle m mvarCurrent mvarSequence upper number
                                        
list :: Handle -> Config -> IO ()
list handle config = do mvarCurrent <- newEmptyMVar
                        mvarSequence <- newEmptyMVar
                        putMVar mvarSequence 1
                        putMVar mvarCurrent (cfgLower config)
                        forkThreads (cfgThreads config) (listHelper handle (cfgModulus config) mvarCurrent mvarSequence (cfgUpper config))

-- -----------------------------------------------------------------------------
-- 3. Search mode (4pt)
-- -----------------------------------------------------------------------------

data Queue a = Queue (MVar (List a)) (MVar (List a))
type List a = MVar (Item a)
data Item a = Item a (List a)
data Range a = Range a a deriving Eq

newQueue :: IO (Queue a)
newQueue = do hole <- newEmptyMVar
              readLock <- newMVar hole
              writeLock <- newMVar hole
              return (Queue readLock writeLock)

enqueue :: Queue a -> a -> IO ()
enqueue (Queue _ writeLock) val = do newHole <- newEmptyMVar
                                     let item = Item val newHole
                                     oldHole <- takeMVar writeLock
                                     putMVar oldHole item
                                     putMVar writeLock newHole

dequeue :: Queue a -> IO a
dequeue (Queue readLock _) = do firstList <- takeMVar readLock
                                (Item val newList) <- takeMVar firstList
                                putMVar readLock newList
                                return val

takeRange :: Int -> Int -> [Int]
takeRange lower times 
  | times <= 0 = []
  | otherwise = lower : takeRange (lower + 1) (times - 1)

splitList :: Int -> Int -> (Maybe (Range Int), Maybe (Range Int))
splitList lower numItems = (Just (Range lower (lower + split)), Just (Range (lower + split) (lower + numItems)))
  where split = numItems `div` 2

evaluateSearch :: Int -> ByteString -> Int -> Maybe Int
evaluateSearch m query number = if mtest m number 
                                then if checkHash query (show number)
                                     then Just number
                                     else Nothing
                                else Nothing

firstJust :: [Maybe Int] -> Maybe Int
firstJust []           = Nothing
firstJust (Nothing:xs) = firstJust xs
firstJust (result:_)   = result

searchHelper :: MVar (Maybe Int) -> Queue (Maybe (Range Int)) -> Int -> ByteString -> Int -> IO ()
searchHelper result queue m query id = do range <- dequeue queue
                                          if range == Nothing 
                                          then do enqueue queue Nothing
                                          else let Just (Range lower upper) = range
                                                   numItems = upper - lower
                                                   numTake = 4
                                                   (evaluateList, (rangeLeft, rangeRight)) = if numItems <= numTake
                                                                                             then (takeRange lower numItems, (Nothing, Nothing))
                                                                                             else (takeRange lower numTake, splitList (lower + numTake) (numItems - numTake))
                                                   evaluatedList = map (evaluateSearch m query) evaluateList
                                                   newResult = firstJust evaluatedList
                                               in do if rangeLeft == Nothing
                                                     then if rangeRight == Nothing
                                                          then enqueue queue Nothing
                                                          else enqueue queue rangeRight
                                                     else do enqueue queue rangeLeft
                                                             enqueue queue rangeRight
                                                     if newResult == Nothing
                                                     then searchHelper result queue m query id
                                                     else do maybe <- takeMVar result
                                                             putMVar result newResult
                                       
search :: Config -> ByteString -> IO (Maybe Int)
search config query = do queue <- newQueue
                         enqueue queue (Just (Range (cfgLower config) (cfgUpper config)))
                         result <- newEmptyMVar
                         putMVar result Nothing
                         forkThreads (cfgThreads config) (searchHelper result queue (cfgModulus config) query)
                         resultValue <- takeMVar result
                         return resultValue                       

-- -----------------------------------------------------------------------------
-- Starting framework
-- -----------------------------------------------------------------------------

data Mode = Count | List | Search ByteString
  deriving Show

data Config = Config
  { cfgLower   :: !Int
  , cfgUpper   :: !Int
  , cfgModulus :: !Int
  , cfgThreads :: !Int
  }
  deriving Show

-- Evaluates a term, before continuing with the next IO operation.
--
evaluate :: Int -> IO ()
evaluate x = x `seq` return ()

-- Forks 'n' threads. Waits until those threads have finished. Each thread
-- runs the supplied function given its thread ID in the range [0..n).
--
forkThreads :: Int -> (Int -> IO ()) -> IO ()
forkThreads n work = do
  -- Fork the threads and create a list of the MVars which
  -- per thread tell whether the work has finished.
  finishVars <- mapM work' [0 .. n - 1]
  -- Wait on all MVars
  mapM_ takeMVar finishVars
  where
    work' :: Int -> IO (MVar ())
    work' index = do
      var <- newEmptyMVar
      _   <- forkOn index (work index >> putMVar var ())
      return var

-- Checks whether 'value' has the expected hash.
--
checkHash :: ByteString -> String -> Bool
checkHash expected value = expected == hash (B8.pack value)