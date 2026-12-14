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

let rec getInputWithHistory prefillmsg pos (prevMsg:string) =
    let mutable currentPos = pos
    let mutable currentInput = if prefillmsg then prevMsg else ""
    let mutable cursorIndex = currentInput.Length
    let promptLen = $"In [{pos+1}]: ".Length
    
    let writeInput() =
        Console.SetCursorPosition(0, Console.CursorTop)
        Console.Write(new string(' ', Console.WindowWidth - 1))
        Console.SetCursorPosition(0, Console.CursorTop)
        Console.Write($"In [{pos+1}]: " + currentInput)
        Console.SetCursorPosition(cursorIndex + promptLen, Console.CursorTop)

    writeInput()
    let mutable key = Console.ReadKey(true)
    
    while key.Key <> ConsoleKey.Enter do
        match key.Key with
        | ConsoleKey.LeftArrow ->
            if cursorIndex > 0 then
                cursorIndex <- cursorIndex - 1
                Console.SetCursorPosition(cursorIndex + promptLen, Console.CursorTop)
        | ConsoleKey.RightArrow ->
            if cursorIndex < currentInput.Length then
                cursorIndex <- cursorIndex + 1
                Console.SetCursorPosition(cursorIndex + promptLen, Console.CursorTop)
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
            Console.SetCursorPosition(promptLen, Console.CursorTop)
        | ConsoleKey.End ->
            cursorIndex <- currentInput.Length
            Console.SetCursorPosition(cursorIndex + promptLen, Console.CursorTop)      
        | _ ->
            if not (Char.IsControl(key.KeyChar)) then
                currentInput <- currentInput.Insert(cursorIndex, key.KeyChar.ToString())
                cursorIndex <- cursorIndex + 1
                writeInput()
        
        key <- Console.ReadKey(true)
    
    Console.WriteLine()
    currentInput

let printNotes notes = for note in notes do printfn "Note: %s" note

let rec generalRepl prefilloutput parseFunc evalFunc prettyPrintFunc counter prevOutput =
    printf $"In [{counter}]: "
    let input = getInputWithHistory prefilloutput (previousMsgs.Count - 1) prevOutput
    previousMsgs.Add(input)
    
    if input.ToLower() <> "q" then 
        match parseFunc input with
        | Result.Ok parsedExpr ->  
            let result = evalFunc parsedExpr
            let output, notes = prettyPrintFunc input result
            printfn $"Out[{counter}]: {output}" 
            printNotes notes
            generalRepl prefilloutput parseFunc evalFunc prettyPrintFunc (counter + 1) (convertSuperscripts output)
        | Result.Error msg -> 
            printfn "Error: %s" msg
            generalRepl prefilloutput parseFunc evalFunc prettyPrintFunc counter prevOutput
    else 
        printfn "Exiting REPL."

let env = Env.Create()

let repl =
    generalRepl
        true
        (parse env)
        (evalLiveWithNotes env >> AVal.force)
        (fun _ (exprchoice: ExpressionChoice, notes) -> exprchoice.PrettyPrint(), notes)

let dicerepl = 
    generalRepl 
        false
        DiceRollerMathParser.runParser 
        (_.Eval()) 
        (fun _ result ->
            let output = match result with Result.Ok dice -> DiceRollerMathParser.DiceExpr.InfoString dice | Result.Error s -> s
            output, [])

/// A line's printed result or error message, and the notes of its evaluation.
let evaluateFileLine env source =
    match parse env source with
    | Result.Error message -> Result.Error message, []
    | Result.Ok expression ->
        match evalLiveWithNotes env expression |> AVal.force with
        | EvaluationError message, notes -> Result.Error message, notes
        | result, notes -> (try Result.Ok (result.PrettyPrint()) with Failure msg -> Result.Error msg), notes

let runFile env path =
    try
        let _, failed =
            IO.File.ReadLines path
            |> Seq.fold (fun (previousLine, failed) source ->
                let lineNumber = previousLine + 1
                if String.IsNullOrWhiteSpace source then
                    lineNumber, failed
                else
                    printfn $"In [{lineNumber}]: {source}"
                    let outcome, notes = evaluateFileLine env source
                    let lineFailed =
                        match outcome with
                        | Result.Ok output ->
                            printfn $"Out[{lineNumber}]: {output}"
                            false
                        | Result.Error message ->
                            printfn "Error on line %d: %s" lineNumber message
                            true
                    printNotes notes
                    lineNumber, (failed || lineFailed)) (0, false)
        if failed then 1 else 0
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
