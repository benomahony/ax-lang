import Ax.Typing

namespace Ax.ProgramChecking

open Ax.Syntax Ax.Typing

inductive Problem where
  | duplicateType
  | duplicateEntity
  | duplicateRelation
  | duplicateParameter
  | duplicateObligation
  | unknownType
  | unknownRelation
  | factOnDefinition
  | invalidFact
  | invalidDefinition
  | nonPositiveDefinition
  | invalidAssertion
  | invalidProof
  | unknownObligation
  | repeatedObligation
  | invalidQuery
  deriving Repr, DecidableEq

def Problem.code : Problem → String
  | .duplicateType => "duplicate-type"
  | .duplicateEntity => "duplicate-entity"
  | .duplicateRelation => "duplicate-relation"
  | .duplicateParameter => "duplicate-parameter"
  | .duplicateObligation => "duplicate-obligation"
  | .unknownType => "unknown-type"
  | .unknownRelation => "unknown-relation"
  | .factOnDefinition => "fact-on-definition"
  | .invalidFact => "invalid-fact"
  | .invalidDefinition => "invalid-definition"
  | .nonPositiveDefinition => "non-positive-definition"
  | .invalidAssertion => "invalid-assertion"
  | .invalidProof => "invalid-proof"
  | .unknownObligation => "unknown-obligation"
  | .repeatedObligation => "repeated-obligation"
  | .invalidQuery => "invalid-query"

structure Diagnostic where
  problem : Problem
  declarationIndex : Nat
  subject : Name
  deriving Repr

structure Environment where
  signature : Signature := { domains := [], relations := [] }
  primitiveRelations : Bindings RelationMode := []
  obligations : Bindings Expr := []
  deriving Repr

private def failure (i : Nat) (problem : Problem) (subject : Name) : Diagnostic :=
  ⟨problem, i, subject⟩

private def addRelation (env : Environment) (i : Nat) (name : Name)
    (params : List Parameter) : Except Diagnostic Environment :=
  if (lookup name env.signature.relations).isSome then
    .error (failure i .duplicateRelation name)
  else
    let types := params.map Parameter.typeName
    let sig := { env.signature with relations := (name, types) :: env.signature.relations }
    .ok { env with signature := sig }

private def addHeader (env : Environment) (i : Nat) :
    Declaration → Except Diagnostic Environment
  | .finiteType name entities =>
    if (lookup name env.signature.domains).isSome then
      .error (failure i .duplicateType name)
    else if !unique entities then
      .error (failure i .duplicateEntity name)
    else
      let sig := { env.signature with domains := (name, entities) :: env.signature.domains }
      .ok { env with signature := sig }
  | .relation name params mode => do
    let next ← addRelation env i name params
    pure { next with primitiveRelations := (name, mode) :: next.primitiveRelations }
  | .define d => addRelation env i d.name d.parameters
  | .deferProof name proposition =>
    if (lookup name env.obligations).isSome then
      .error (failure i .duplicateObligation name)
    else .ok { env with obligations := (name, proposition) :: env.obligations }
  | _ => .ok env

private def collect (env : Environment) (i : Nat) :
    Program → Except Diagnostic Environment
  | [] => .ok env
  | d :: ds => do
    let next ← addHeader env i d
    collect next (i + 1) ds

/-- The initial evaluator accepts only positive finite definitions.
    Negation and implication remain available in queries and assertions. -/
def positiveBody : Expr → Bool
  | .truth _ => true
  | .relation _ _ => true
  | .equal _ _ _ => true
  | .neg _ => false
  | .implies _ _ => false
  | .conj p q => positiveBody p && positiveBody q
  | .disj p q => positiveBody p && positiveBody q
  | .all _ _ p => positiveBody p
  | .ex _ _ p => positiveBody p

private def checkParams (sig : Signature) (i : Nat) (name : Name)
    (params : List Parameter) : Except Diagnostic Unit :=
  if !unique (params.map Parameter.name) then
    .error (failure i .duplicateParameter name)
  else
    match params.find? (fun p => !knownType sig p.typeName) with
    | some p => .error (failure i .unknownType p.typeName)
    | none => .ok ()

private def require (condition : Bool) (err : Diagnostic) : Except Diagnostic Unit :=
  if condition then .ok () else .error err

private def checkDecl (env : Environment) (i : Nat) :
    Declaration → Except Diagnostic Unit
  | .finiteType _ _ => .ok ()
  | .relation name params _ => checkParams env.signature i name params
  | .fact name args _ => do
    require ((lookup name env.signature.relations).isSome) (failure i .unknownRelation name)
    require ((lookup name env.primitiveRelations).isSome) (failure i .factOnDefinition name)
    require (checkExpr env.signature [] (.relation name args)) (failure i .invalidFact name)
  | .define d => do
    checkParams env.signature i d.name d.parameters
    let ctx := parameterContext d.parameters
    require (checkExpr env.signature ctx d.body) (failure i .invalidDefinition d.name)
    require (positiveBody d.body) (failure i .nonPositiveDefinition d.name)
    require (d.assertions.all (checkExpr env.signature ctx)) (failure i .invalidAssertion d.name)
  | .assertion p =>
    require (checkExpr env.signature [] p) (failure i .invalidAssertion "")
  | .prove p names => do
    require (checkExpr env.signature [] p) (failure i .invalidProof "")
    require (unique names) (failure i .repeatedObligation "")
    match names.find? (fun n => (lookup n env.obligations).isNone) with
    | some n => .error (failure i .unknownObligation n)
    | none => .ok ()
  | .deferProof name p =>
    require (checkExpr env.signature [] p) (failure i .invalidProof name)
  | .find name ty p => do
    require (knownType env.signature ty) (failure i .unknownType ty)
    require (checkExpr env.signature [(name, ty)] p) (failure i .invalidQuery name)

private def checkAll (env : Environment) (i : Nat) :
    Program → Except Diagnostic Unit
  | [] => .ok ()
  | d :: ds => do
    checkDecl env i d
    checkAll env (i + 1) ds

/-- Two passes: collect all headers, then check declarations in source order.
    Declaration indices are zero-based; a future parser will attach spans. -/
def checkProgram (program : Program) : Except Diagnostic Environment := do
  let env ← collect {} 0 program
  checkAll env 0 program
  pure env

end Ax.ProgramChecking
