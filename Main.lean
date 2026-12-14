import Ax
import Ax.Analysis
import Ax.Analysis.Conformance
import Ax.Execution
import Ax.Execution.Conformance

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

private def runFile (path : String) : IO UInt32 := do
  try
    let source ← IO.FS.readFile path
    match Ax.Execution.executeSource source with
    | .error (.sourceError d) =>
      IO.eprintln (d.render path)
      return (1 : UInt32)
    | .error err =>
      IO.eprintln s!"{path}: error[execution-failed]: {reprStr err}"
      return (1 : UInt32)
    | .ok results =>
      for result in results do
        IO.println result.render
      return (if results.any Ax.Execution.Result.assertionFailed then 1 else 0 : UInt32)
  catch err =>
    IO.eprintln s!"{path}: error[read-failed]: {err}"
    return (2 : UInt32)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", path] => checkFile path
  | ["run", path] => runFile path
  | ["demo"] =>
    for (name, result) in Ax.Conformance.demo do
      IO.println s!"{name}: {reprStr result}"
    return (0 : UInt32)
  | _ =>
    IO.println "Usage: ax check <file.ax> | ax run <file.ax> | ax demo"
    return (if args.isEmpty || args == ["--help"] then 0 else 2)
