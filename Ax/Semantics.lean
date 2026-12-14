import Std

namespace Axiom

universe u

abbrev World (Atom : Type u) := Atom → Prop
abbrev Sentence (Atom : Type u) := World Atom → Prop
abbrev Worlds (Atom : Type u) := World Atom → Prop

variable {Atom : Type u}

def Subset (x y : World Atom) : Prop :=
  ∀ a, x a → y a

def Empty : World Atom := fun _ => False

def Union (x y : World Atom) : World Atom := fun a => x a ∨ y a

def Disjoint (x y : World Atom) : Prop :=
  ∀ a, ¬ (x a ∧ y a)

inductive Policy where
  | closed
  | openWorld
  deriving DecidableEq

structure Primitive (Atom : Type u) where
  domain : World Atom
  positive : World Atom
  negative : World Atom
  policy : Atom → Policy

def Primitive.Valid (p : Primitive Atom) : Prop :=
  Subset p.positive p.domain ∧
  Subset p.negative p.domain ∧
  Disjoint p.positive p.negative

def Primitive.Completion (p : Primitive Atom) (w : World Atom) : Prop :=
  p.Valid ∧ Subset w p.domain ∧ Subset p.positive w ∧
  Disjoint w p.negative ∧
  (∀ a, p.domain a → p.policy a = .closed → (w a ↔ p.positive a))

def MonotoneOn (domain : World Atom) (f : World Atom → World Atom) : Prop :=
  ∀ x y, Subset x domain → Subset y domain → Subset x y →
    Subset (f x) (f y)

def LeastFixedPoint (domain : World Atom)
    (f : World Atom → World Atom) (x : World Atom) : Prop :=
  Subset x domain ∧
  (∀ a, x a ↔ f x a) ∧
  (∀ y, Subset y domain → (∀ a, y a ↔ f y a) → Subset x y)

structure Stage (Atom : Type u) where
  domain : World Atom
  step : World Atom → World Atom → World Atom

def Stage.Valid (s : Stage Atom) (earlier : World Atom) : Prop :=
  Disjoint s.domain earlier ∧
  (∀ w x, Subset w earlier → Subset x s.domain → Subset (s.step w x) s.domain) ∧
  (∀ w, Subset w earlier → MonotoneOn s.domain (s.step w))

inductive Extend : List (Stage Atom) → World Atom → World Atom → Prop where
  | nil (w : World Atom) : Extend [] w w
  | cons (s : Stage Atom) (ss : List (Stage Atom))
      (prior x out : World Atom) :
      LeastFixedPoint s.domain (s.step prior) x →
      Extend ss (Union prior x) out → Extend (s :: ss) prior out

def ValidStages : World Atom → List (Stage Atom) → Prop
  | _, [] => True
  | earlier, s :: ss => s.Valid earlier ∧ ValidStages (Union earlier s.domain) ss

inductive PremiseKind where
  | assumption
  | hypothesis
  | deferredProof
  deriving DecidableEq

structure Premise (Atom : Type u) where
  kind : PremiseKind
  proposition : Sentence Atom

structure Model (Atom : Type u) where
  primitive : Primitive Atom
  stages : List (Stage Atom)
  axioms : List (Sentence Atom)

def Model.Valid (m : Model Atom) : Prop :=
  m.primitive.Valid ∧ ValidStages m.primitive.domain m.stages

def Model.WorldOf (m : Model Atom) (w : World Atom) : Prop :=
  m.Valid ∧ ∃ p : World Atom, m.primitive.Completion p ∧ Extend m.stages p w

def Admissible (m : Model Atom) (context : List (Premise Atom)) : Worlds Atom :=
  fun w => m.WorldOf w ∧
    (∀ p ∈ m.axioms, p w) ∧
    (∀ p ∈ context, p.proposition w)

def Consistent (ws : Worlds Atom) : Prop := ∃ w, ws w

def Entailed (ws : Worlds Atom) (p : Sentence Atom) : Prop :=
  Consistent ws ∧ ∀ w, ws w → p w

def Refuted (ws : Worlds Atom) (p : Sentence Atom) : Prop :=
  Consistent ws ∧ ∀ w, ws w → ¬ p w

def Contingent (ws : Worlds Atom) (p : Sentence Atom) : Prop :=
  (∃ w, ws w ∧ p w) ∧ (∃ w, ws w ∧ ¬ p w)

def Countermodel (ws : Worlds Atom) (p : Sentence Atom) (w : World Atom) : Prop :=
  ws w ∧ ¬ p w

def Assert (m : Model Atom) (p : Sentence Atom) : Prop :=
  Entailed (Admissible m []) p

def Prove (m : Model Atom) (context : List (Premise Atom)) (p : Sentence Atom) : Prop :=
  Entailed (Admissible m context) p

def Discharged (m : Model Atom) (p : Premise Atom) : Prop :=
  p.kind = .deferredProof ∧ Prove m [] p.proposition

def Certain {Entity : Type u} (ws : Worlds Atom)
    (p : Entity → Sentence Atom) (e : Entity) : Prop := Entailed ws (p e)

def Possible {Entity : Type u} (ws : Worlds Atom)
    (p : Entity → Sentence Atom) (e : Entity) : Prop := ∃ w, ws w ∧ p e w

theorem no_vacuous_proof (ws : Worlds Atom) (p : Sentence Atom)
    (h : ¬ Consistent ws) : ¬ Entailed ws p := by
  intro proof
  exact h proof.1

theorem countermodel_excludes_entailment (ws : Worlds Atom) (p : Sentence Atom)
    (w : World Atom) (h : Countermodel ws p w) : ¬ Entailed ws p := by
  intro proof
  exact h.2 (proof.2 w h.1)

theorem certain_implies_possible {Entity : Type u} (ws : Worlds Atom)
    (p : Entity → Sentence Atom) (e : Entity) : Certain ws p e → Possible ws p e := by
  intro h
  obtain ⟨w, hw⟩ := h.1
  exact ⟨w, hw, h.2 w hw⟩

end Axiom
