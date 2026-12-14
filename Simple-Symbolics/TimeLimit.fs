/// <summary>Runs a computation under a wall-clock time limit.</summary>
namespace MathNet.Symbolics

open System
open System.Runtime.ExceptionServices
open System.Threading
open System.Threading.Tasks

/// The outcome of a computation run under a time limit.
type Bounded<'T> =
    | Completed of 'T
    | TimedOut

/// <summary>
/// Runs a computation under a time limit. .NET cannot stop a running thread, so a computation
/// that outlives its limit keeps running on a thread-pool thread until it returns, and its
/// result is discarded. A <c>Lane</c> bounds such abandoned computations to one.
/// </summary>
module TimeLimit =
    /// Task.Wait(TimeSpan) accepts no longer finite wait than Int32.MaxValue milliseconds.
    let private longestWait = TimeSpan.FromTicks(int64 Int32.MaxValue * TimeSpan.TicksPerMillisecond)

    /// Raises ArgumentOutOfRangeException for a positive limit above Int32.MaxValue milliseconds,
    /// about 24.8 days. Every other limit is valid: Timeout.InfiniteTimeSpan means no limit, and
    /// any other limit of zero or less times out without running the computation.
    let checkLimit (limit: TimeSpan) =
        if limit > longestWait then
            raise (ArgumentOutOfRangeException(nameof limit, limit, "A finite time limit must be at most Int32.MaxValue milliseconds."))

    let private rethrow (e: exn) : 'a =
        ExceptionDispatchInfo.Capture(e).Throw()
        Unchecked.defaultof<'a>

    /// Runs f under a limit already checked. settle runs once f has returned or raised, or at
    /// once when f is never called.
    let private runChecked (limit: TimeSpan) (settle: unit -> unit) (f: unit -> 'T) : Bounded<'T> =
        if limit = Timeout.InfiniteTimeSpan then
            try Completed(f ()) finally settle ()
        elif limit <= TimeSpan.Zero then
            settle ()
            TimedOut
        else
            let task = Task.Run<'T>(Func<'T>(fun () -> try f () finally settle ()))
            let finished =
                try task.Wait limit
                with :? AggregateException as e -> rethrow e.InnerException
            if finished then Completed task.Result
            else
                // Reading the exception of a late fault keeps it from surfacing as an unobserved task exception.
                task.ContinueWith((fun (late: Task<'T>) -> late.Exception |> ignore), CancellationToken.None, TaskContinuationOptions.OnlyOnFaulted, TaskScheduler.Default)
                |> ignore
                TimedOut

    /// <summary>
    /// <c>Completed (f ())</c> when f returns within limit, and <c>TimedOut</c> when the limit runs
    /// out first. An exception f raises within the limit is rethrown as raised.
    /// Timeout.InfiniteTimeSpan calls f on the caller's thread.
    /// </summary>
    let run (limit: TimeSpan) (f: unit -> 'T) : Bounded<'T> =
        checkLimit limit
        runChecked limit ignore f

    /// Runs at most one computation at a time. A computation abandoned after its limit occupies
    /// the lane until it returns.
    type Lane() =
        let mutable occupied = 0

        /// <summary>
        /// <c>None</c>, without calling f, while the lane is occupied; otherwise <c>Some</c> of the
        /// outcome <c>run</c> gives. The limit is checked before the lane is taken.
        /// </summary>
        member _.TryRun(limit: TimeSpan, f: unit -> 'T) : Bounded<'T> option =
            checkLimit limit
            if Interlocked.CompareExchange(&occupied, 1, 0) = 0 then
                Some(runChecked limit (fun () -> Interlocked.Exchange(&occupied, 0) |> ignore) f)
            else None
