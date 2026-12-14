import Ax
import Ax.Analysis
import Ax.Analysis.Conformance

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

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", path] => checkFile path
  | ["demo"] =>
    for (name, result) in Ax.Conformance.demo do
      IO.println s!"{name}: {reprStr result}"
    return (0 : UInt32)
  | _ =>
    IO.println "Usage: ax check <file.ax> | ax demo"
    return (if args.isEmpty || args == ["--help"] then 0 else 2)
