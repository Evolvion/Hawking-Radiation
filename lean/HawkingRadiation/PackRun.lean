import HawkingRadiation.PackCharged

/-! # Finite checked trajectories with independently replayable checkpoints -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

variable {α β : Type} {step : α → β → Option β} {a b c : β} {xs ys : List α}

/-- Advance in list order. A failed test in any step aborts the whole run. -/
def run (step : α → β → Option β) (a : β) : List α → Option β
  | [] => some a
  | q :: qs => (step q a).bind (fun b => run step b qs)

theorem run_cons {q : α} (h : run step a (q::xs) = some c) :
    ∃ b, step q a = some b ∧ run step b xs = some c := by
  rw [run] at h
  exact Option.bind_eq_some_iff.mp h

theorem run_append (h : run step a xs = some b) (g : run step b ys = some c) :
    run step a (xs++ys) = some c := by
  induction xs generalizing a with
  | nil =>
    simp only [run,Option.some.injEq] at h
    simpa only [h,List.nil_append]
  | cons q qs ih =>
    obtain ⟨d,hq,h'⟩ := run_cons h
    rw [List.cons_append,run,hq,Option.bind_some]
    exact ih h'

end HawkingRadiation.Pack
