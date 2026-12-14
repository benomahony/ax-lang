import Ax.Core

namespace Ax.Verification

/-- The returned element really belongs to the searched list and satisfies the predicate. -/
private theorem find_some_witness {α : Type} (p : α → Bool)
    (xs : List α) (x : α) (h : xs.find? p = some x) :
    x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons a rest ih =>
    cases ha : p a with
    | false =>
      have hr : rest.find? p = some x := by
        simpa [List.find?, ha] using h
      obtain ⟨hm, hp⟩ := ih hr
      exact ⟨by simp [hm], hp⟩
    | true =>
      have hx : a = x := by
        simpa [List.find?, ha] using h
      subst x
      exact ⟨by simp, ha⟩

/-- An unsuccessful search establishes that every element fails the predicate. -/
private theorem find_none_all_false {α : Type} (p : α → Bool)
    (xs : List α) (h : xs.find? p = none) :
    ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases ha : p a with
    | false =>
      have hr : rest.find? p = none := by
        simpa [List.find?, ha] using h
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · subst x
        exact ha
      · exact ih hr x hx
    | true => simp [List.find?, ha] at h

/-- Specification of classification over an explicitly enumerated world set.
    It makes no claim that the enumerator has produced all admissible worlds. -/
def ClassificationCorrect [DecidableEq Atom] (claim : Formula Atom)
    (worlds : List (World Atom)) : Outcome Atom → Prop
  | .invalid _ => False
  | .unknown _ => False
  | .inconsistent => worlds = []
  | .entailed witness =>
    witness ∈ worlds ∧ ∀ w ∈ worlds, claim.eval w = true
  | .refuted witness =>
    witness ∈ worlds ∧ ∀ w ∈ worlds, claim.eval w = false
  | .contingent yes counter =>
    yes ∈ worlds ∧ claim.eval yes = true ∧
    counter ∈ worlds ∧ claim.eval counter = false

/-- Every classification is correct relative to its input worlds. Entailment
    and refutation require a witness, and contingency requires both kinds. -/
theorem classify_correct [DecidableEq Atom] (claim : Formula Atom)
    (worlds : List (World Atom)) :
    ClassificationCorrect claim worlds (classify claim worlds) := by
  cases hyes : worlds.find? (fun w => claim.eval w) with
  | none =>
    cases hno : worlds.find? (fun w => !(claim.eval w)) with
    | none =>
      simp only [classify, hyes, hno, ClassificationCorrect]
      cases worlds with
      | nil => rfl
      | cons w ws =>
        have hf := find_none_all_false (fun w => claim.eval w) (w :: ws)
          hyes w (by simp)
        have hn := find_none_all_false (fun w => !(claim.eval w)) (w :: ws)
          hno w (by simp)
        simp [hf] at hn
    | some counter =>
      simp only [classify, hyes, hno, ClassificationCorrect]
      exact ⟨(find_some_witness _ _ _ hno).1, find_none_all_false _ _ hyes⟩
  | some yes =>
    cases hno : worlds.find? (fun w => !(claim.eval w)) with
    | none =>
      simp only [classify, hyes, hno, ClassificationCorrect]
      refine ⟨(find_some_witness _ _ _ hyes).1, ?_⟩
      intro w hw
      have hn := find_none_all_false _ _ hno w hw
      cases he : claim.eval w <;> simp [he] at hn ⊢
    | some counter =>
      simp only [classify, hyes, hno, ClassificationCorrect]
      obtain ⟨hy, hty⟩ := find_some_witness _ _ _ hyes
      obtain ⟨hc, hnc⟩ := find_some_witness _ _ _ hno
      refine ⟨hy, hty, hc, ?_⟩
      cases he : claim.eval counter <;> simp [he] at hnc ⊢

/-- No classification can claim entailment over an empty list of worlds. -/
theorem classify_entailed_nonempty [DecidableEq Atom] (claim : Formula Atom)
    (worlds : List (World Atom)) (w : World Atom)
    (h : classify claim worlds = .entailed w) : worlds ≠ [] := by
  have hc := classify_correct claim worlds
  rw [h] at hc
  intro hempty
  have hw : w ∈ worlds := hc.1
  simp [hempty] at hw

/-- Any returned countermodel witnesses a genuine violation of the claim. -/
theorem classify_countermodel_valid [DecidableEq Atom] (claim : Formula Atom)
    (worlds : List (World Atom)) (yes counter : World Atom)
    (h : classify claim worlds = .contingent yes counter) :
    counter ∈ worlds ∧ claim.eval counter = false := by
  have hc := classify_correct claim worlds
  rw [h] at hc
  exact hc.2.2

end Ax.Verification
