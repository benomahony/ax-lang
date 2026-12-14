import Ax
import Ax.Analysis
import Ax.Analysis.Conformance
import Ax.Execution
import Ax.Execution.Conformance
import Ax.Repl
import Ax.Repl.Conformance

private def checkFile (path : String) : IO UInt32 := do
  try
    let source ← IO.FS.readFile path
    match Ax.Analysis.checkSource source with
    | .ok _ =>
      IO.println s!"{path}: static check passed"
      return (0 : UInt32)
    | .error d =>
      IO.eprintln (d.render path)
      return (1 : UInt32)
  catch err =>
    IO.eprintln s!"{path}: error[read-failed]: {err}"
    return (2 : UInt32)

private def reportError (path : String) (err : Ax.Execution.ExecutionError) : IO Unit :=
  match err with
  | .sourceError d => IO.eprintln (d.render path)
  | other => IO.eprintln s!"{path}: error[execution-failed]: {reprStr other}"

private def runSource (path source : String) : IO UInt32 := do
  match Ax.Execution.executeSource source with
  | .error err =>
    reportError path err
    return (1 : UInt32)
  | .ok results =>
    for result in results do
      IO.println result.render
    return (if results.any Ax.Execution.Result.assertionFailed then 1 else 0)

private def runFile (path : String) : IO UInt32 := do
  try
    runSource path (← IO.FS.readFile path)
  catch err =>
    IO.eprintln s!"{path}: error[read-failed]: {err}"
    return (2 : UInt32)

private def interactive (input : IO.FS.Stream) : IO UInt32 := do
  let output ← IO.getStdout
  IO.println "Ax\nA language for reasoning."
  let mut program : Ax.Syntax.Program := []
  let mut pending := ""
  repeat
    output.putStr (if pending.isEmpty then ">>> " else "... ")
    output.flush
    let line ← input.getLine
    if line.isEmpty then
      if !pending.isEmpty then
        match Ax.Repl.submit program pending with
        | .error err =>
          reportError "<stdin>" err
          return (1 : UInt32)
        | .ok _ => pure ()
      return (0 : UInt32)
    pending := pending ++ line
    if !Ax.Repl.needsMore pending then
      match Ax.Repl.submit program pending with
      | .error err => reportError "<stdin>" err
      | .ok submission =>
        for result in submission.results do
          IO.println result.render
        if !submission.accepted then IO.eprintln "Submission rejected; environment unchanged."
        program := submission.program
      pending := ""
  return (0 : UInt32)

private def readInput (input : IO.FS.Stream) : IO String := do
  let mut lines : Array String := #[]
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    lines := lines.push line
  return String.join lines.toList

private def stdinMain : IO UInt32 := do
  let input ← IO.getStdin
  if ← input.isTty then
    interactive input
  else
    runSource "<stdin>" (← readInput input)

private def formatFile (path : String) : IO UInt32 := do
  try
    let source ← IO.FS.readFile path
    match Ax.Formatting.formatSource source with
    | .error err =>
      IO.eprintln ((Ax.Analysis.fromParseError source err).render path)
      return (1 : UInt32)
    | .ok formatted =>
      if source != formatted then IO.FS.writeFile path formatted
      return (0 : UInt32)
  catch err =>
    IO.eprintln s!"{path}: error[format-io]: {err}"
    return (2 : UInt32)

private def explainRule (code : String) : IO UInt32 := do
  match Ax.Diagnostics.explain code with
  | some info => IO.println info.render; return (0 : UInt32)
  | none => IO.eprintln s!"Unknown diagnostic: {code}"; return (2 : UInt32)

private def languageServer : IO UInt32 := do
  try
    Ax.Lsp.serve (← IO.getStdin) (← IO.getStdout)
  catch err =>
    IO.eprintln s!"LSP transport error: {err}"
    return (1 : UInt32)

private def usage : String := "Usage: ax [file.ax] | ax check <file.ax> | ax fmt <file.ax> | ax explain <code> | ax lsp | ax --version"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => stdinMain
  | ["--help"] => IO.println usage; return (0 : UInt32)
  | ["check", path] => checkFile path
  | ["fmt", path] => formatFile path
  | ["explain", code] => explainRule code
  | ["lsp"] => languageServer
  | ["--version"] => IO.println "ax 0.1.0-dev"; return (0 : UInt32)
  | [path] =>
    if path.startsWith "-" || ["check", "fmt", "explain", "run", "demo", "lint", "repl"].contains path then
      IO.eprintln usage
      return (2 : UInt32)
    else runFile path
  | _ => IO.eprintln usage; return (2 : UInt32)
