import Ax.Core
import Ax.ProgramChecking

namespace Ax.Grounding

open Ax.Syntax Ax.Typing

/-- Relation signatures determine the sorts of all positional arguments. -/
structure GroundAtom where
  relation : Name
  arguments : List Name
  deriving Repr, DecidableEq

abbrev GroundFormula := Ax.Formula GroundAtom

structure Binding where
  name : Name
  typeName : Name
  entity : Name
  deriving Repr

inductive GroundError where
  | staticError : Ax.ProgramChecking.Diagnostic → GroundError
  | invalidExpression
  | invalidBinding : Name → GroundError
  | unknownDomain : Name → GroundError
  | unknownVariable : Name → GroundError
  | nonPositive
  | coreError : Ax.Diagnostic → GroundError
  deriving Repr

private def domain (sig : Signature) (ty : Name) : Except GroundError (List Name) :=
  match lookup ty sig.domains with
  | some xs => .ok xs
  | none => .error (.unknownDomain ty)

private def termValue (values : Bindings Name) : Term → Except GroundError Name
  | .entity name => .ok name
  | .bound name =>
    match lookup name values with
    | some value => .ok value
    | none => .error (.unknownVariable name)

private def application (values : Bindings Name) (name : Name)
    (args : List Term) : Except GroundError GroundAtom := do
  let entities ← args.mapM (termValue values)
  pure ⟨name, entities⟩

/-- Finite quantification is expanded in declaration order. Empty domains have
    the usual universal truth and existential falsehood semantics. -/
private def expand (sig : Signature) (values : Bindings Name) :
    Expr → Except GroundError GroundFormula
  | .truth b => .ok (.truth b)
  | .relation name args => do
    let atom ← application values name args
    pure (.atom atom)
  | .equal lhs rhs _ => do
    let left ← termValue values lhs
    let right ← termValue values rhs
    pure (.truth (left == right))
  | .neg p => do
    let formula ← expand sig values p
    pure (.neg formula)
  | .conj p q => do
    let lhs ← expand sig values p
    let rhs ← expand sig values q
    pure (.conj lhs rhs)
  | .disj p q => do
    let lhs ← expand sig values p
    let rhs ← expand sig values q
    pure (.disj lhs rhs)
  | .implies p q => do
    let lhs ← expand sig values p
    let rhs ← expand sig values q
    pure (.implies lhs rhs)
  | .all name ty p => do
    let entities ← domain sig ty
    let formulas ← entities.mapM (fun e => expand sig ((name, e) :: values) p)
    pure (formulas.foldr Ax.Formula.conj (.truth true))
  | .ex name ty p => do
    let entities ← domain sig ty
    let formulas ← entities.mapM (fun e => expand sig ((name, e) :: values) p)
    pure (formulas.foldr Ax.Formula.disj (.truth false))

def groundExpr (sig : Signature) (bindings : List Binding)
    (expr : Expr) : Except GroundError GroundFormula := do
  for binding in bindings do
    let entities ← domain sig binding.typeName
    if !entities.contains binding.entity then
      throw (.invalidBinding binding.name)
  let ctx := bindings.map (fun b => (b.name, b.typeName))
  if !checkExpr sig ctx expr then
    throw .invalidExpression
  expand sig (bindings.map (fun b => (b.name, b.entity))) expr

private def tuples (sig : Signature) : List Name → Except GroundError (List (List Name))
  | [] => .ok [[]]
  | ty :: tys => do
    let entities ← domain sig ty
    let rest ← tuples sig tys
    pure (entities.flatMap (fun e => rest.map (fun xs => e :: xs)))

/-- Positive Boolean formula to disjunction of conjunctions. Each conjunction
    becomes a Horn-rule body. This is intentionally a reference implementation. -/
private def clauses : GroundFormula → Except GroundError (List (List GroundAtom))
  | .truth true => .ok [[]]
  | .truth false => .ok []
  | .atom a => .ok [[a]]
  | .conj p q => do
    let lhs ← clauses p
    let rhs ← clauses q
    pure (lhs.flatMap (fun a => rhs.map (fun b => a ++ b)))
  | .disj p q => do
    let lhs ← clauses p
    let rhs ← clauses q
    pure (lhs ++ rhs)
  | .neg _ => .error .nonPositive
  | .implies _ _ => .error .nonPositive

private def relationAtoms (sig : Signature) (name : Name)
    (params : List Parameter) : Except GroundError (List GroundAtom) := do
  let args ← tuples sig (params.map Parameter.typeName)
  pure (args.map (GroundAtom.mk name))

private def definitionRules (sig : Signature) (d : Definition)
    (heads : List GroundAtom) : Except GroundError (List (Ax.Rule GroundAtom)) := do
  let groups ← heads.mapM (fun head => do
    let values := (d.parameters.zip head.arguments).map (fun (p, e) => (p.name, e))
    let formula ← expand sig values d.body
    let bodies ← clauses formula
    pure (bodies.map (Ax.Rule.mk head)))
  pure (groups.flatMap id)

structure GroundedProgram where
  environment : Ax.ProgramChecking.Environment
  model : Ax.Model GroundAtom
  deriving Repr

/-- Build the model only. Assertions, proof requests, obligations and set
    queries are not facts and must be executed separately against this model. -/
def groundProgram (program : Program) : Except GroundError GroundedProgram := do
  let env ← match Ax.ProgramChecking.checkProgram program with
    | .ok env => .ok env
    | .error err => .error (.staticError err)
  let sig := env.signature
  let mut model : Ax.Model GroundAtom := {
    closedAtoms := []
    openAtoms := []
    derivedAtoms := []
  }
  for decl in program do
    match decl with
    | .relation name params mode =>
      let atoms ← relationAtoms sig name params
      model := match mode with
        | .closed => { model with closedAtoms := model.closedAtoms ++ atoms }
        | .openWorld => { model with openAtoms := model.openAtoms ++ atoms }
    | .fact name args positive =>
      let atom ← application [] name args
      if positive then
        model := { model with positive := model.positive ++ [atom] }
      else
        model := { model with negative := model.negative ++ [atom] }
    | .define d =>
      let heads ← relationAtoms sig d.name d.parameters
      let rules ← definitionRules sig d heads
      model := { model with derivedAtoms := model.derivedAtoms ++ heads, rules := model.rules ++ rules }
    | _ => pure ()
  match Ax.validate model [] (.truth true) with
  | some err => .error (.coreError err)
  | none => .ok ⟨env, model⟩

end Ax.Grounding
