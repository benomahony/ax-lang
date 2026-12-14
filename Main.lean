import Ax

def main (args : List String) : IO UInt32 := do
  if args == ["demo"] then
    for (name, result) in Ax.Conformance.demo do
      IO.println s!"{name}: {reprStr result}"
    return 0
  else
    IO.println "Usage: ax demo"
    return (if args.isEmpty || args == ["--help"] then 0 else 2)
