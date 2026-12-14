import Std

namespace Ax.Models.Delivery

/-- A deliberately small deterministic reference model. Counts represent
    equally sized work items per discrete tick, not measured team data. -/
structure Capacity where
  build : Nat
  validate : Nat
  release : Nat
  deriving Repr, DecidableEq

structure State where
  buildQueue : Nat := 0
  validationQueue : Nat := 0
  releaseQueue : Nat := 0
  delivered : Nat := 0
  deriving Repr, DecidableEq

def State.wip (s : State) : Nat :=
  s.buildQueue + s.validationQueue + s.releaseQueue

def State.total (s : State) : Nat :=
  s.wip + s.delivered

/-- Work moves at most one stage per tick. New arrivals may enter build
    immediately; stage completions join the following stage's queue. -/
def step (c : Capacity) (arrivals : Nat) (s : State) : State :=
  let built := min (s.buildQueue + arrivals) c.build
  let validated := min s.validationQueue c.validate
  let released := min s.releaseQueue c.release
  { buildQueue := s.buildQueue + arrivals - built
    validationQueue := s.validationQueue - validated + built
    releaseQueue := s.releaseQueue - released + validated
    delivered := s.delivered + released }

theorem step_conserves_work (c : Capacity) (arrivals : Nat) (s : State) :
    (step c arrivals s).total = s.total + arrivals := by
  have hb := Nat.min_le_left (s.buildQueue + arrivals) c.build
  have hv := Nat.min_le_left s.validationQueue c.validate
  have hr := Nat.min_le_left s.releaseQueue c.release
  simp only [step, State.total, State.wip]
  omega

theorem step_release_bound (c : Capacity) (arrivals : Nat) (s : State) :
    (step c arrivals s).delivered - s.delivered ≤ c.release := by
  simp only [step, Nat.add_sub_cancel_left]
  exact Nat.min_le_right _ _

def run (c : Capacity) (arrivals : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => run c arrivals n (step c arrivals s)

theorem run_conserves_work (c : Capacity) (arrivals ticks : Nat) (s : State) :
    (run c arrivals ticks s).total = s.total + ticks * arrivals := by
  induction ticks generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [run, ih, step_conserves_work, Nat.succ_mul]
    omega

def baseline : State := run ⟨3, 2, 4⟩ 6 20 {}
def fasterBuild : State := run ⟨6, 2, 4⟩ 6 20 {}
def fasterValidation : State := run ⟨6, 4, 4⟩ 6 20 {}

#guard baseline == ⟨60, 22, 2, 36⟩
#guard fasterBuild == ⟨0, 82, 2, 36⟩
#guard fasterValidation == ⟨0, 44, 4, 72⟩
#guard baseline.delivered == fasterBuild.delivered
#guard baseline.wip == fasterBuild.wip
#guard fasterBuild.validationQueue > baseline.validationQueue
#guard fasterValidation.delivered == 2 * baseline.delivered
#guard baseline.total == 120
#guard fasterBuild.total == 120
#guard fasterValidation.total == 120
#guard run ⟨0, 0, 0⟩ 6 20 {} == ⟨120, 0, 0, 0⟩
#guard run ⟨3, 2, 4⟩ 0 20 {} == ({} : State)

end Ax.Models.Delivery
