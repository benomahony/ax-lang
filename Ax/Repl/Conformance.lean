import Ax.Repl

namespace Ax.Repl.Conformance

open Ax.Repl Ax.Syntax Ax.Execution

private def submitOK (p : Program) (s : String) : Bool :=
  match submit p s with
  | .ok result => result.accepted
  | .error _ => false

#guard needsMore "Assert"
#guard needsMore "Type T = {A,"
#guard !(needsMore "Assert true.")
#guard !(needsMore "Assert @")
#guard submitOK [] "Type T = {A}."
#guard (match submit [] "Relation r() is closed. Fact r()." with
  | .ok result =>
    match submit result.program "Prove r()." with
    | .ok next => next.accepted && next.program.length == 2 &&
        next.results.map Result.render == ["Prove: entailed"]
    | .error _ => false
  | .error _ => false)
#guard (match submit [] "Assert false." with
  | .ok result => !result.accepted && result.program.isEmpty
  | .error _ => false)
#guard (match submit [] "Relation r() is closed. Assert not r()." with
  | .ok result =>
    match submit result.program "Fact r()." with
    | .ok next => !next.accepted && next.program.length == 2 &&
        next.results.map Result.render == ["Assert: failed (refuted)"]
    | .error _ => false
  | .error _ => false)
#guard !(submitOK [] "Fact missing().")
#guard (match submit [] "Prove false." with
  | .ok result => result.accepted && result.program.isEmpty
  | .error _ => false)

end Ax.Repl.Conformance
