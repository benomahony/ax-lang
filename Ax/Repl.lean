import Ax.Execution

namespace Ax.Repl

open Ax.Syntax Ax.Execution

/-- Only declarations that affect subsequent reasoning are retained.
    Queries and proof requests are observations of the current environment. -/
private def persistent : Declaration → Bool
  | .prove _ _ | .find _ _ _ => false
  | _ => true

private def resultIndex : Result → Nat
  | .assertion i _ | .proof i _ | .obligation i _ _ | .query i _ => i

structure Submission where
  program : Program
  results : List Result
  accepted : Bool
  deriving Repr

/-- Commit a submission atomically only when its entire model is valid and
    every assertion (including previously established invariants) holds. -/
def submit (current : Program) (source : String) : Except ExecutionError Submission := do
  let located ← (Ax.Parsing.parseLocated source).mapError
    (fun err => .sourceError (Ax.Analysis.fromParseError source err))
  let added := located.map Ax.Parsing.LocatedDeclaration.value
  let candidate := current ++ added
  match Ax.ProgramChecking.checkProgram candidate with
  | .error err =>
    let localError := { err with declarationIndex := err.declarationIndex - current.length }
    throw (.sourceError (Ax.Analysis.fromStaticError source located localError))
  | .ok _ => pure ()
  let results ← execute candidate
  let fresh := results.filter (fun result => resultIndex result >= current.length)
  if results.any Result.assertionFailed then
    let failures := results.filter (fun result =>
      resultIndex result < current.length && result.assertionFailed)
    pure ⟨current, failures ++ fresh, false⟩
  else
    pure ⟨current ++ added.filter persistent, fresh, true⟩

/-- A syntactic failure at EOF may be completed on a following line. -/
def needsMore (source : String) : Bool :=
  match Ax.Parsing.parseLocated source with
  | .error err => err.found == "end of input"
  | .ok _ => false

end Ax.Repl
