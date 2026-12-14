import Ax.Syntax

namespace Ax.Typing

open Ax.Syntax

abbrev Bindings (α : Type) := List (Name × α)
abbrev Context := Bindings Name

def lookup (name : Name) : Bindings α → Option α
  | [] => none
  | (key, value) :: rest => if name = key then some value else lookup name rest

structure Signature where
  domains : Bindings (List Name)
  relations : Bindings (List Name)
  deriving Repr

def unique : List Name → Bool
  | [] => true
  | x :: xs => !(decide (x ∈ xs)) && unique xs

def knownType (sig : Signature) (ty : Name) : Bool :=
  (lookup ty sig.domains).isSome

def Signature.valid (sig : Signature) : Bool :=
  unique (sig.domains.map Prod.fst) &&
  unique (sig.relations.map Prod.fst) &&
  sig.domains.all (fun entry => unique entry.2) &&
  sig.relations.all (fun entry => entry.2.all (knownType sig))

/-- Declarative typing judgments. Entity literals are resolved in the expected
    domain; bound variables use lexical scope (innermost binding first). -/
def TermTyped (sig : Signature) (ctx : Context) (ty : Name) : Term → Prop
  | .entity name =>
    match lookup ty sig.domains with
    | some entities => name ∈ entities
    | none => False
  | .bound name => lookup name ctx = some ty

def checkTerm (sig : Signature) (ctx : Context) (ty : Name) : Term → Bool
  | .entity name =>
    match lookup ty sig.domains with
    | some entities => decide (name ∈ entities)
    | none => false
  | .bound name => decide (lookup name ctx = some ty)

theorem checkTerm_iff (sig : Signature) (ctx : Context) (ty : Name) (t : Term) :
    checkTerm sig ctx ty t = true ↔ TermTyped sig ctx ty t := by
  cases t with
  | entity name =>
    cases h : lookup ty sig.domains <;> simp [checkTerm, TermTyped, h]
  | bound name => simp [checkTerm, TermTyped]

instance termTypedDecidable (sig : Signature) (ctx : Context) (ty : Name) (t : Term) :
    Decidable (TermTyped sig ctx ty t) :=
  decidable_of_iff (checkTerm sig ctx ty t = true) (checkTerm_iff sig ctx ty t)

 /-- Equality without an explicit sort is permitted only when exactly one
    declared sort types both operands. Explicit sorts disambiguate literals. -/
def equalitySorts (sig : Signature) (ctx : Context) (lhs rhs : Term) : List Name :=
  (sig.domains.map Prod.fst).filter (fun ty =>
    decide (TermTyped sig ctx ty lhs ∧ TermTyped sig ctx ty rhs))

def EqualityTyped (sig : Signature) (ctx : Context) (lhs rhs : Term) :
    Option Name → Prop
  | some ty => knownType sig ty = true ∧ TermTyped sig ctx ty lhs ∧ TermTyped sig ctx ty rhs
  | none => (equalitySorts sig ctx lhs rhs).length = 1

def checkEquality (sig : Signature) (ctx : Context) (lhs rhs : Term) :
    Option Name → Bool
  | some ty => knownType sig ty && (checkTerm sig ctx ty lhs && checkTerm sig ctx ty rhs)
  | none => decide ((equalitySorts sig ctx lhs rhs).length = 1)

theorem checkEquality_iff (sig : Signature) (ctx : Context) (lhs rhs : Term)
    (ty : Option Name) :
    checkEquality sig ctx lhs rhs ty = true ↔ EqualityTyped sig ctx lhs rhs ty := by
  cases ty <;> simp [checkEquality, EqualityTyped, checkTerm_iff, Bool.and_eq_true]

def ArgsTyped (sig : Signature) (ctx : Context) : List Name → List Term → Prop
  | [], [] => True
  | ty :: tys, t :: ts => TermTyped sig ctx ty t ∧ ArgsTyped sig ctx tys ts
  | _, _ => False

def WellTyped (sig : Signature) (ctx : Context) : Expr → Prop
  | .truth _ => True
  | .relation name args =>
    match lookup name sig.relations with
    | some tys => ArgsTyped sig ctx tys args
    | none => False
  | .equal lhs rhs ty => EqualityTyped sig ctx lhs rhs ty
  | .neg p => WellTyped sig ctx p
  | .conj p q => WellTyped sig ctx p ∧ WellTyped sig ctx q
  | .disj p q => WellTyped sig ctx p ∧ WellTyped sig ctx q
  | .implies p q => WellTyped sig ctx p ∧ WellTyped sig ctx q
  | .all name ty p => knownType sig ty = true ∧ WellTyped sig ((name, ty) :: ctx) p
  | .ex name ty p => knownType sig ty = true ∧ WellTyped sig ((name, ty) :: ctx) p

/-- Executable static checker for the abstract expression fragment. -/
def checkArgs (sig : Signature) (ctx : Context) : List Name → List Term → Bool
  | [], [] => true
  | ty :: tys, t :: ts => checkTerm sig ctx ty t && checkArgs sig ctx tys ts
  | _, _ => false

def checkExpr (sig : Signature) (ctx : Context) : Expr → Bool
  | .truth _ => true
  | .relation name args =>
    match lookup name sig.relations with
    | some tys => checkArgs sig ctx tys args
    | none => false
  | .equal lhs rhs ty => checkEquality sig ctx lhs rhs ty
  | .neg p => checkExpr sig ctx p
  | .conj p q => checkExpr sig ctx p && checkExpr sig ctx q
  | .disj p q => checkExpr sig ctx p && checkExpr sig ctx q
  | .implies p q => checkExpr sig ctx p && checkExpr sig ctx q
  | .all name ty p => knownType sig ty && checkExpr sig ((name, ty) :: ctx) p
  | .ex name ty p => knownType sig ty && checkExpr sig ((name, ty) :: ctx) p

theorem checkArgs_iff (sig : Signature) (ctx : Context) (tys : List Name)
    (ts : List Term) :
    checkArgs sig ctx tys ts = true ↔ ArgsTyped sig ctx tys ts := by
  induction ts generalizing tys with
  | nil => cases tys <;> simp [checkArgs, ArgsTyped]
  | cons t ts ih =>
    cases tys with
    | nil => simp [checkArgs, ArgsTyped]
    | cons ty tys => simp [checkArgs, ArgsTyped, checkTerm_iff, ih]

theorem checkExpr_iff (sig : Signature) (ctx : Context) (e : Expr) :
    checkExpr sig ctx e = true ↔ WellTyped sig ctx e := by
  induction e generalizing ctx with
  | truth b => simp [checkExpr, WellTyped]
  | relation name args =>
    cases h : lookup name sig.relations <;>
      simp [checkExpr, WellTyped, h, checkArgs_iff]
  | equal lhs rhs ty => exact checkEquality_iff sig ctx lhs rhs ty
  | neg p ih => simp [checkExpr, WellTyped, ih]
  | conj p q ihp ihq => simp [checkExpr, WellTyped, ihp, ihq]
  | disj p q ihp ihq => simp [checkExpr, WellTyped, ihp, ihq]
  | implies p q ihp ihq => simp [checkExpr, WellTyped, ihp, ihq]
  | all name ty p ih => simp [checkExpr, WellTyped, ih]
  | ex name ty p ih => simp [checkExpr, WellTyped, ih]

/-- A checked expression carries its typing evidence, erased at runtime. -/
def checkedExpr (sig : Signature) (ctx : Context) (e : Expr) :
    Option {p : Expr // WellTyped sig ctx p} :=
  if h : checkExpr sig ctx e = true then
    some ⟨e, (checkExpr_iff sig ctx e).mp h⟩
  else none

def parameterContext (params : List Parameter) : Context :=
  params.map (fun p => (p.name, p.typeName))

def checkDefinition (sig : Signature) (d : Definition) : Bool :=
  let ctx := parameterContext d.parameters
  unique (ctx.map Prod.fst) &&
  d.parameters.all (fun p => knownType sig p.typeName) &&
  decide (lookup d.name sig.relations = some (ctx.map Prod.snd)) &&
  checkExpr sig ctx d.body &&
  d.assertions.all (checkExpr sig ctx)

end Ax.Typing
