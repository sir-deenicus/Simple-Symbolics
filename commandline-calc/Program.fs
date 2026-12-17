open System
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open System.Collections.Generic
open FSharp.Data.Adaptive
open SimpleSymbolics.MathLang.Eval

let previousMsgs = ResizeArray([""])

let convertSuperscripts (input: string) =
    let superscripts = "⁰¹²³⁴⁵⁶⁷⁸⁹"
    input.ToCharArray()
    |> Array.map (fun c ->
        match superscripts.IndexOf(c) with
        | -1 -> c.ToString()
        | n -> "^" + n.ToString())
    |> String.concat ""

let rec getInputWithHistory (prompt: string) prefillmsg pos (prevMsg:string) =
    let mutable currentPos = pos
    let mutable currentInput = if prefillmsg then prevMsg else ""
    let mutable cursorIndex = currentInput.Length
    let promptLen = prompt.Length
    // First input index shown after the prompt; the row shows a window of the input.
    let mutable viewStart = 0

    // Draws the prompt and the window of the input that fits in the buffer row,
    // leaving the last column unwritten, and places the cursor inside the window.
    let writeInput() =
        let avail = max 1 (Console.BufferWidth - 1 - promptLen)
        // Show as much text as fits when the input end is in view, then scroll to the cursor.
        viewStart <- min viewStart (max 0 (currentInput.Length + 1 - avail))
        if cursorIndex < viewStart then viewStart <- cursorIndex
        elif cursorIndex >= viewStart + avail then viewStart <- cursorIndex - avail + 1
        let visible = currentInput.Substring(viewStart, min avail (currentInput.Length - viewStart))
        Console.SetCursorPosition(0, Console.CursorTop)
        Console.Write(prompt + visible.PadRight avail)
        Console.SetCursorPosition(promptLen + cursorIndex - viewStart, Console.CursorTop)

    writeInput()
    let mutable key = Console.ReadKey(true)

    while key.Key <> ConsoleKey.Enter do
        match key.Key with
        | ConsoleKey.LeftArrow ->
            if cursorIndex > 0 then
                cursorIndex <- cursorIndex - 1
                writeInput()
        | ConsoleKey.RightArrow ->
            if cursorIndex < currentInput.Length then
                cursorIndex <- cursorIndex + 1
                writeInput()
        | ConsoleKey.UpArrow ->
            if currentPos > 0 then
                currentPos <- currentPos - 1
                currentInput <- previousMsgs.[currentPos]
                cursorIndex <- currentInput.Length
                writeInput()
        | ConsoleKey.DownArrow ->
            if currentPos < previousMsgs.Count - 1 then
                currentPos <- currentPos + 1
                currentInput <- previousMsgs.[currentPos]
                cursorIndex <- currentInput.Length
                writeInput()
        | ConsoleKey.Backspace ->
            if cursorIndex > 0 then
                currentInput <- currentInput.Remove(cursorIndex - 1, 1)
                cursorIndex <- cursorIndex - 1
                writeInput()
        | ConsoleKey.Home ->
            cursorIndex <- 0
            writeInput()
        | ConsoleKey.End ->
            cursorIndex <- currentInput.Length
            writeInput()
        | _ ->
            if not (Char.IsControl(key.KeyChar)) then
                currentInput <- currentInput.Insert(cursorIndex, key.KeyChar.ToString())
                cursorIndex <- cursorIndex + 1
                writeInput()
        
        key <- Console.ReadKey(true)
    
    Console.WriteLine()
    currentInput

let printNotes notes = for note in notes do printfn "Note: %s" note

let printBlock block = for line in block do printfn "  %s" line

let continuationPrompt = "   ...: "

/// Reads statement number `counter` through `read`, prompting with `...:` while the statement
/// is pending. None means that the user quit.
let rec readReplStatement prefilloutput read counter pending prevOutput =
    let prompt, prefill =
        match pending with
        | None -> $"In [{counter}]: ", prefilloutput
        | Some _ -> continuationPrompt, false
    let line = getInputWithHistory prompt prefill (previousMsgs.Count - 1) prevOutput
    if pending.IsNone && line.ToLower() = "q" then None
    else
        match read pending line with
        | Complete statement -> Some statement
        | Pending statement -> readReplStatement prefilloutput read counter (Some statement) prevOutput

let rec generalRepl prefilloutput read parseFunc evalFunc prettyPrintFunc counter prevOutput =
    match readReplStatement prefilloutput read counter None prevOutput with
    | None -> printfn "Exiting REPL."
    | Some (statement: CompleteStatement) ->
        // History recall redraws one console row, so a multi-line statement is kept on one row.
        // Inside a list, which is the only place a statement spans lines, a line break is space.
        previousMsgs.Add(String.concat " " statement.Lines)
        let input = statement.Joined
        match parseFunc input with
        | Result.Ok parsedExpr ->
            let result = evalFunc parsedExpr
            let block, output, notes = prettyPrintFunc input result
            printBlock block
            printfn $"Out[{counter}]: {output}"
            printNotes notes
            generalRepl prefilloutput read parseFunc evalFunc prettyPrintFunc (counter + 1) (convertSuperscripts output)
        | Result.Error msg ->
            printfn "Error: %s" msg
            generalRepl prefilloutput read parseFunc evalFunc prettyPrintFunc counter prevOutput

let env = Env.Create()

/// Renders the trace and result of a Mathlang line at the output boundary.
let private formatMathlangLine (line: LineOutcome) =
    let notes = line.Notes
    match (try Result.Ok line.Block with Failure message -> Result.Error message) with
    | Result.Error message -> Result.Error message, [], notes
    | Result.Ok block ->
        let result =
            match line.Result with
            | EvaluationError message -> Result.Error message
            | result ->
                try Result.Ok(result.PrettyPrint())
                with Failure message -> Result.Error message
        result, block, notes

let repl =
    generalRepl
        true
        (fun pending line -> readStatement pending 0 line)
        (parseStatement env >> Result.mapError (fun error -> error.Message))
        (evalLine env >> AVal.force)
        (fun _ line ->
            let outcome, block, notes = formatMathlangLine line
            let output =
                match outcome with
                | Result.Ok text | Result.Error text -> text
            block, output, notes)

let dicerepl =
    generalRepl
        false
        (fun _ line -> Complete { FirstLine = 0; Lines = [ line ]; Joined = line })
        DiceRollerMathParser.runParser
        (_.Eval())
        (fun _ result ->
            let output = match result with Result.Ok dice -> DiceRollerMathParser.DiceExpr.InfoString dice | Result.Error s -> s
            [], output, [])

/// A statement's printed result, or its error message with the physical line that the error
/// belongs to, together with the block and the notes of its evaluation.
let evaluateFileStatement env (statement: CompleteStatement) =
    match parseStatement env statement.Joined with
    | Result.Error error -> Result.Error(statement.FirstLine + int error.Line - 1, error.Message), [], []
    | Result.Ok expression ->
        let outcome, block, notes = evalLine env expression |> AVal.force |> formatMathlangLine
        Result.mapError (fun message -> statement.FirstLine, message) outcome, block, notes

/// Prints a statement's physical lines, block, result and notes. Gives true when the statement failed.
let runFileStatement env (statement: CompleteStatement) =
    statement.Lines
    |> List.iteri (fun i line ->
        if i = 0 then printfn $"In [{statement.FirstLine}]: {line}"
        else printfn "%s%s" continuationPrompt line)
    let outcome, block, notes = evaluateFileStatement env statement
    printBlock block
    let failed =
        match outcome with
        | Result.Ok output ->
            printfn $"Out[{statement.FirstLine}]: {output}"
            false
        | Result.Error(lineNumber, message) ->
            printfn "Error on line %d: %s" lineNumber message
            true
    printNotes notes
    failed

let runFile env path =
    try
        let pending, failed =
            IO.File.ReadLines path
            |> Seq.indexed
            |> Seq.fold (fun (pending, failed) (index, source) ->
                match pending with
                | None when String.IsNullOrWhiteSpace source -> None, failed
                | _ ->
                    match readStatement pending (index + 1) source with
                    | Pending statement -> Some statement, failed
                    | Complete statement -> None, runFileStatement env statement || failed) (None, false)
        let unclosed =
            match pending with
            | Some statement ->
                let lineNumber, message = unclosedList statement
                printfn "Error on line %d: %s" lineNumber message
                true
            | None -> false
        if failed || unclosed then 1 else 0
    with
    | error when (error :? ArgumentException || error :? IO.IOException || error :? UnauthorizedAccessException) ->
        eprintfn "File error: %s" error.Message
        1

[<EntryPoint>]
let main argv =
    Console.OutputEncoding <- Text.Encoding.UTF8
    match argv with
    | [| "--file"; path |] when not (String.IsNullOrWhiteSpace path) ->
        let exitCode = runFile env path
        if not Console.IsInputRedirected && not Console.IsOutputRedirected then
            printfn "Continuing in the calculator. Type 'q' to quit."
            repl 1 ""
        exitCode
    | args when Array.contains "--file" args ->
        eprintfn "Usage: commandline-calc --file <path>"
        1
    | _ ->
        printfn "Welcome to the mathlang REPL. Type 'q' to quit."
        printfn "Run a script: commandline-calc --file <path>"

        let replChoice =
            if argv.Length > 0 then argv.[0]
            else
                printfn "Choose REPL mode: 0 for calc, 1 for dice"
                Console.ReadLine()

        match replChoice with
        | "0" | "--calc" | "-c" -> printfn "Calculator mode selected."; repl 1 ""
        | "1" | "--dice" | "-d" -> printfn "Dice calculator mode selected."; dicerepl 1 ""
        | _ -> printfn "Invalid choice. Exiting."

        0
