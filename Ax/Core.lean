import Std

namespace Ax

abbrev World (Atom : Type) := List Atom

def has [DecidableEq Atom] (w : World Atom) (a : Atom) : Bool :=
  w.any (fun b => decide (a = b))

inductive Formula (Atom : Type) where
  | truth : Bool → Formula Atom
  | atom : Atom → Formula Atom
  | neg : Formula Atom → Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | disj : Formula Atom → Formula Atom → Formula Atom
  | implies : Formula Atom → Formula Atom → Formula Atom
  deriving Repr

def Formula.eval [DecidableEq Atom] (w : World Atom) : Formula Atom → Bool
  | .truth b => b
  | .atom a => has w a
  | .neg p => !(Formula.eval w p)
  | .conj p q => Formula.eval w p && Formula.eval w q
  | .disj p q => Formula.eval w p || Formula.eval w q
  | .implies p q => !(Formula.eval w p) || Formula.eval w q

def Formula.atoms : Formula Atom → List Atom
  | .truth _ => []
  | .atom a => [a]
  | .neg p => p.atoms
  | .conj p q | .disj p q | .implies p q => p.atoms ++ q.atoms

structure Rule (Atom : Type) where
  head : Atom
  body : List Atom
  deriving Repr

inductive PremiseKind where
  | assumption
  | hypothesis
  | deferredProof
  deriving Repr, DecidableEq

structure Premise (Atom : Type) where
  name : String
  kind : PremiseKind
  proposition : Formula Atom
  deriving Repr

structure Model (Atom : Type) where
  closedAtoms : List Atom
  openAtoms : List Atom
  derivedAtoms : List Atom
  positive : List Atom := []
  negative : List Atom := []
  rules : List (Rule Atom) := []
  axioms : List (Formula Atom) := []
  deriving Repr

private def distinct [DecidableEq Atom] : List Atom → Bool
  | [] => true
  | a :: rest => !(has rest a) && distinct rest

private def within [DecidableEq Atom] (domain xs : List Atom) : Bool :=
  xs.all (fun a => has domain a)

inductive Diagnostic where
  | duplicateAtom
  | invalidFact
  | inconsistentFacts
  | invalidRule
  | undefinedAtom
  | duplicatePremise
  deriving Repr, DecidableEq

def validate [DecidableEq Atom] (m : Model Atom)
    (context : List (Premise Atom)) (claim : Formula Atom) : Option Diagnostic :=
  let primitive := m.closedAtoms ++ m.openAtoms
  let domain := primitive ++ m.derivedAtoms
  if !(distinct domain) then some .duplicateAtom
  else if !(within primitive (m.positive ++ m.negative)) then some .invalidFact
  else if m.positive.any (fun a => has m.negative a) then some .inconsistentFacts
  else if !(m.rules.all (fun r => has m.derivedAtoms r.head && within domain r.body)) then
    some .invalidRule
  else if !(distinct (context.map (fun p => p.name))) then some .duplicatePremise
  else if !((claim :: (m.axioms ++ context.map (fun p => p.proposition))).all
      (fun p => within domain p.atoms)) then some .undefinedAtom
  else none

def additions [DecidableEq Atom] (m : Model Atom) (w : World Atom) : List Atom :=
  m.derivedAtoms.filter (fun a => !(has w a) && m.rules.any (fun r =>
    decide (r.head = a) && r.body.all (fun b => has w b)))

def close [DecidableEq Atom] (m : Model Atom) : Nat → World Atom → Option (World Atom)
  | 0, w => if (additions m w).isEmpty then some w else none
  | fuel + 1, w =>
    let fresh := additions m w
    if fresh.isEmpty then some w else close m fuel (w ++ fresh)

def subsets : List Atom → List (List Atom)
  | [] => [[]]
  | a :: rest =>
    let smaller := subsets rest
    smaller ++ smaller.map (fun w => a :: w)

def freeAtoms [DecidableEq Atom] (m : Model Atom) : List Atom :=
  m.openAtoms.filter (fun a => !(has m.positive a) && !(has m.negative a))

private def completions [DecidableEq Atom] (m : Model Atom) : List (World Atom) :=
  (subsets (freeAtoms m)).map (fun extra => m.positive ++ extra)

private def closeAll [DecidableEq Atom] (m : Model Atom) :
    List (World Atom) → Option (List (World Atom))
  | [] => some []
  | w :: rest => do
    let fixed ← close m m.derivedAtoms.length w
    let others ← closeAll m rest
    pure (fixed :: others)

inductive Outcome (Atom : Type) where
  | invalid : Diagnostic → Outcome Atom
  | unknown : String → Outcome Atom
  | inconsistent : Outcome Atom
  | entailed : World Atom → Outcome Atom
  | refuted : World Atom → Outcome Atom
  | contingent : World Atom → World Atom → Outcome Atom
  deriving Repr

inductive Status where
  | invalid | unknown | inconsistent | entailed | refuted | contingent
  deriving Repr, DecidableEq

def Outcome.status : Outcome Atom → Status
  | .invalid _ => .invalid
  | .unknown _ => .unknown
  | .inconsistent => .inconsistent
  | .entailed _ => .entailed
  | .refuted _ => .refuted
  | .contingent _ _ => .contingent

structure Judgment (Atom : Type) where
  context : List (Premise Atom)
  outcome : Outcome Atom
  deriving Repr

def classify [DecidableEq Atom] (claim : Formula Atom)
    (worlds : List (World Atom)) : Outcome Atom :=
  match worlds.find? (fun w => Formula.eval w claim), worlds.find? (fun w => !(Formula.eval w claim)) with
  | none, none => .inconsistent
  | some w, none => .entailed w
  | none, some w => .refuted w
  | some yes, some counter => .contingent yes counter

def reason [DecidableEq Atom] (m : Model Atom) (claim : Formula Atom)
    (context : List (Premise Atom) := []) (maxFreeAtoms : Nat := 12) : Judgment Atom :=
  let outcome : Outcome Atom := match validate m context claim with
    | some d => .invalid d
    | none =>
      if (freeAtoms m).length > maxFreeAtoms then .unknown "open-world-budget"
      else match closeAll m (completions m) with
        | none => .unknown "fixed-point-budget"
        | some worlds =>
          let premises := m.axioms ++ context.map (fun p => p.proposition)
          classify claim (worlds.filter (fun w => premises.all (fun p => Formula.eval w p)))
  { context, outcome }

def assertModel [DecidableEq Atom] (m : Model Atom) (claim : Formula Atom) : Judgment Atom :=
  reason m claim []

def canDischarge [DecidableEq Atom] (m : Model Atom) (p : Premise Atom) : Bool :=
  decide (p.kind = .deferredProof) && decide ((reason m p.proposition []).outcome.status = .entailed)

theorem empty_worlds_inconsistent [DecidableEq Atom] (p : Formula Atom) :
    classify p [] = .inconsistent := by rfl

theorem assertion_has_no_optional_context [DecidableEq Atom]
    (m : Model Atom) (p : Formula Atom) : (assertModel m p).context = [] := by rfl

theorem reason_preserves_context [DecidableEq Atom] (m : Model Atom)
    (p : Formula Atom) (ctx : List (Premise Atom)) (budget : Nat) :
    (reason m p ctx budget).context = ctx := by rfl

end Ax
