import Ax.Core

namespace Ax.Conformance

inductive Person where
  | alice | bob | charlie
  deriving Repr, DecidableEq

inductive Atom where
  | parent : Person → Person → Atom
  | ancestor : Person → Person → Atom
  | authenticated : Person → Atom
  deriving Repr, DecidableEq

open Person

private def people : List Person := [alice, bob, charlie]
private def pairs (f : Person → Person → Atom) : List Atom :=
  people.flatMap (fun a => people.map (fun b => f a b))

def family : Model Atom := {
  closedAtoms := pairs Atom.parent
  openAtoms := []
  derivedAtoms := pairs Atom.ancestor
  positive := [.parent alice bob, .parent bob charlie]
  rules := people.flatMap (fun a => people.flatMap (fun b =>
    { head := .ancestor a b, body := [.parent a b] } ::
      people.map (fun q => { head := .ancestor a b,
        body := [.parent a q, .ancestor q b] })))
}

private def claim (a : Atom) : Formula Atom := .atom a
private def status (m : Model Atom) (p : Formula Atom)
    (ctx : List (Premise Atom) := []) : Status := (reason m p ctx).outcome.status

private def acyclic : Formula Atom :=
  people.foldr (fun p rest => .conj (.neg (claim (.ancestor p p))) rest) (.truth true)

#guard decide (status family (claim (.ancestor alice charlie)) = .entailed)
#guard decide (status family (claim (.ancestor charlie alice)) = .refuted)
#guard decide ((assertModel family acyclic).outcome.status = .entailed)

def cyclic : Model Atom := { family with
  positive := family.positive ++ [.parent charlie alice] }
#guard decide ((assertModel cyclic acyclic).outcome.status = .refuted)

def unsupportedCycle : Model Atom := {
  closedAtoms := [], openAtoms := [], derivedAtoms := [.ancestor alice alice]
  rules := [{ head := .ancestor alice alice, body := [.ancestor alice alice] }]
}
#guard decide (status unsupportedCycle (claim (.ancestor alice alice)) = .refuted)

def payments : Model Atom := {
  closedAtoms := [], openAtoms := people.map Atom.authenticated, derivedAtoms := []
  positive := [.authenticated alice]
  negative := [.authenticated charlie]
}

def deferred : Premise Atom := {
  name := "bob_authenticated", kind := .deferredProof,
  proposition := claim (.authenticated bob)
}

#guard decide (status payments (claim (.authenticated alice)) = .entailed)
#guard decide (status payments (claim (.authenticated bob)) = .contingent)
#guard decide (status payments (claim (.authenticated charlie)) = .refuted)
#guard decide (status payments deferred.proposition [deferred] = .entailed)
#guard !(canDischarge payments deferred)
#guard decide ((assertModel payments deferred.proposition).outcome.status = .contingent)
#guard decide ((reason payments deferred.proposition [] 0).outcome.status = .unknown)

def contradiction : Premise Atom := {
  name := "alice_unauthenticated", kind := .assumption,
  proposition := .neg (claim (.authenticated alice))
}
#guard decide (status payments (.truth true) [contradiction] = .inconsistent)
#guard decide (status { payments with negative := [.authenticated alice] }
  (.truth true) = .invalid)
#guard decide (status { payments with rules := [{head := .authenticated alice, body := []}] }
  (.truth true) = .invalid)
#guard decide (status family (claim (.authenticated alice)) = .invalid)

def demo : List (String × Judgment Atom) := [
  ("Alice is Charlie's ancestor", reason family (claim (.ancestor alice charlie))),
  ("Ancestry is acyclic", assertModel family acyclic),
  ("Cyclic ancestry is acyclic", assertModel cyclic acyclic),
  ("Bob is authenticated", reason payments deferred.proposition),
  ("Bob is authenticated under explicit Defer", reason payments deferred.proposition [deferred]),
  ("Contradictory context", reason payments (.truth true) [contradiction])]

end Ax.Conformance
