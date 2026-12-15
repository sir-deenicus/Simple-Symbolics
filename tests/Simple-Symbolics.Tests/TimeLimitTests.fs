module SimpleSymbolics.Tests.TimeLimitTests

open System
open System.Threading
open System.Threading.Tasks
open Expecto
open MathNet.Symbolics

[<Tests>]
let tests =
    testList "Time limit" [
        test "a lane is freed on both paths where f never runs" {
            let lane = TimeLimit.Lane()
            Expect.equal (lane.TryRun(TimeSpan.Zero, fun () -> 1)) (Some TimedOut) "zero limit"
            Expect.throwsT<ArgumentOutOfRangeException>
                (fun () -> lane.TryRun(TimeSpan.FromDays 25., fun () -> 1) |> ignore)
                "limit above Int32.MaxValue ms"
            Expect.equal (lane.TryRun(Timeout.InfiniteTimeSpan, fun () -> 1)) (Some(Completed 1)) "lane still free"
        }

        test "an occupied lane refuses a call without running it" {
            let lane = TimeLimit.Lane()
            let release = new ManualResetEventSlim()
            try
                Expect.equal (lane.TryRun(TimeSpan.FromMilliseconds 1., fun () -> release.Wait())) (Some TimedOut) "blocked call"
                Expect.isNone (lane.TryRun(Timeout.InfiniteTimeSpan, fun () -> failtest "f ran on an occupied lane")) "occupied lane"
            finally
                release.Set()
        }

        test "an exception within the limit is rethrown unwrapped" {
            Expect.throwsT<InvalidOperationException>
                (fun () -> TimeLimit.run (TimeSpan.FromMinutes 1.) (fun () -> raise (InvalidOperationException()) : int) |> ignore)
                "not wrapped in an AggregateException"
        }

        test "a timed-out cancellable call signals the worker's token" {
            let lane = TimeLimit.Lane()
            let guard = TimeSpan.FromSeconds 10.
            let cancelled = TaskCompletionSource<bool>()
            let waitForCancellation (token: CancellationToken) =
                cancelled.SetResult(token.WaitHandle.WaitOne guard)
            Expect.equal
                (lane.TryRunCancellable(TimeSpan.FromMilliseconds 1., waitForCancellation))
                (Some TimedOut)
                "the worker cannot finish before cancellation is requested"
            Expect.isTrue (cancelled.Task.Wait guard) "the worker reported its cancellation state"
            Expect.isTrue cancelled.Task.Result "the worker's token was signalled"
        }
    ]
