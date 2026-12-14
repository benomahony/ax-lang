import Ax.Analysis
import Ax.Grounding

namespace Ax.Execution

open Ax.Syntax Ax.Grounding

abbrev Judgment := Ax.Judgment GroundAtom

inductive ExecutionError where
  | sourceError : Ax.Analysis.Diagnostic → ExecutionError
  | groundingError : GroundError → ExecutionError
  | modelError : Ax.Outcome GroundAtom → ExecutionError
  | unknownObligation : Name → ExecutionError
  | unknownDomain : Name → ExecutionError
  deriving Repr

structure SetResult where
  certain : List Name
  possible : List Name
  deriving Repr, DecidableEq

inductive Result where
  | assertion : Nat → Judgment → Result
  | proof : Nat → Judgment → Result
  | obligation : Nat → Name → Judgment → Result
  | query : Nat → SetResult → Result
  deriving Repr

private def liftGround (x : Except GroundError α) : Except ExecutionError α :=
  x.mapError ExecutionError.groundingError

private def formula (g : GroundedProgram) (p : Expr) (bindings : List Binding := []) :
    Except ExecutionError GroundFormula :=
  liftGround (groundExpr g.environment.signature bindings p)

private def assertion (g : GroundedProgram) (p : Expr) : Except ExecutionError Judgment := do
  let f ← formula g p
  pure (Ax.assertModel g.model f)

/-- Local assertions must hold for all parameter assignments, not merely
    assignments where the enclosing relation is true. -/
private def closeAssertion (d : Definition) (p : Expr) : Expr :=
  d.parameters.foldr (fun param body => Expr.all param.name param.typeName body) p

private def premise (g : GroundedProgram) (name : Name) :
    Except ExecutionError (Ax.Premise GroundAtom) := do
  let p ← match Ax.Typing.lookup name g.environment.obligations with
    | none => .error (.unknownObligation name)
    | some p => .ok p
  let f ← formula g p
  pure ⟨name, .deferredProof, f⟩

/-- An unconditional proof takes precedence. Already discharged premises
    are omitted; otherwise retain the explicitly selected unresolved context.
    This is a conservative dependency set, not necessarily a minimal one. -/
private def prove (g : GroundedProgram) (p : Expr) (names : List Name) :
    Except ExecutionError Judgment := do
  let f ← formula g p
  let base := Ax.reason g.model f
  if base.outcome.status == .entailed then
    pure base
  else
    let premises ← names.mapM (premise g)
    let unresolved := premises.filter (fun p => !Ax.canDischarge g.model p)
    pure (Ax.reason g.model f unresolved)

private def query (g : GroundedProgram) (name ty : Name) (p : Expr) :
    Except ExecutionError SetResult := do
  let entities ← match Ax.Typing.lookup ty g.environment.signature.domains with
    | none => .error (.unknownDomain ty)
    | some entities => .ok entities
  let mut certain := []
  let mut possible := []
  for e in entities do
    let f ← formula g p [⟨name, ty, e⟩]
    let outcome := (Ax.reason g.model f).outcome
    match outcome with
    | .entailed _ =>
      certain := certain ++ [e]
      possible := possible ++ [e]
    | .contingent _ _ => possible := possible ++ [e]
    | .refuted _ => pure ()
    | other => throw (.modelError other)
  pure ⟨certain, possible⟩

/-- Run a statically valid programme against one base model. Results never
    alter the model; assertions and proof obligations cannot become facts. -/
def execute (program : Program) : Except ExecutionError (List Result) := do
  let g ← liftGround (groundProgram program)
  let base := (Ax.reason g.model (.truth true)).outcome
  match base with
  | .entailed _ => pure ()
  | other => throw (.modelError other)
  let mut results := []
  for (decl, i) in program.zipIdx do
    match decl with
    | .assertion p =>
      let j ← assertion g p
      results := results ++ [.assertion i j]
    | .define d =>
      for p in d.assertions do
        let j ← assertion g (closeAssertion d p)
        results := results ++ [.assertion i j]
    | .prove p names =>
      let j ← prove g p names
      results := results ++ [.proof i j]
    | .deferProof name p =>
      let j ← assertion g p
      results := results ++ [.obligation i name j]
    | .find name ty p =>
      let set ← query g name ty p
      results := results ++ [.query i set]
    | _ => pure ()
  pure results

def executeSource (source : String) : Except ExecutionError (List Result) := do
  let checked ← (Ax.Analysis.checkSource source).mapError ExecutionError.sourceError
  execute (checked.declarations.map Ax.Parsing.LocatedDeclaration.value)

def Result.assertionFailed : Result → Bool
  | .assertion _ j => decide (j.outcome.status ≠ .entailed)
  | _ => false

def statusText : Ax.Status → String
  | .invalid => "invalid"
  | .unknown => "unknown"
  | .inconsistent => "inconsistent"
  | .entailed => "entailed"
  | .refuted => "refuted"
  | .contingent => "contingent"

private def formatSet (names : List Name) : String :=
  "{" ++ String.intercalate ", " names ++ "}"

def Result.render : Result → String
  | .assertion _ j =>
    if j.outcome.status == .entailed then "Assert: satisfied"
    else s!"Assert: failed ({statusText j.outcome.status})"
  | .proof _ j =>
    let status := statusText j.outcome.status
    if j.context.isEmpty then s!"Prove: {status}"
    else s!"Prove: {status} assuming {String.intercalate ", " (j.context.map (fun p => p.name))}"
  | .obligation _ name j =>
    if j.outcome.status == .entailed then s!"Defer {name}: discharged"
    else s!"Defer {name}: unresolved ({statusText j.outcome.status})"
  | .query _ set =>
    s!"Find: certain {formatSet set.certain}; possible {formatSet set.possible}"

end Ax.Execution
