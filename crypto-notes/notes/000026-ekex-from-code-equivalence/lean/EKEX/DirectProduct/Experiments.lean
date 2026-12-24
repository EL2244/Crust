import EKEX.DirectProduct.Runs
import EKEX.Run.Uniform

/-! # Batches in which some runs have been replaced

We fix which runs are hidden, and the plans of all the others. Some hidden runs are then replaced by ideal ones, and some by
fixed views. -/

noncomputable section
namespace EKEX
open Finset Function

abbrev Protocol.String (P : Protocol) : Type := Fin P.runs → Bool

/-- What is fixed in a batch: the set of hidden runs, and for each other run a plan for either value of Alice's coin. -/
structure Pattern {P : Protocol} (R : RunModel P) where
  hidden : Finset (Fin P.runs)
  plan : Fin P.runs → Bool → R.Plan
  fits : ∀ i a, R.Fits (plan i a) a

/-- Resampling one of many uniform bits. -/
theorem ex_unif_update {W : ℕ} (o : Fin W) (φ : (Fin W → Bool) → ℝ) :
    (unif (Fin W → Bool)).ex φ = (unif (Fin W → Bool)).ex fun t => (unif Bool).ex fun b => φ (update t o b) := by
  rw [unif_pi]
  exact Law.ex_pi_update _ o φ

theorem RunModel.hidden_fits {P : Protocol} (R : RunModel P) (a : Bool) : ∀ x ∈ (R.hidden a).support, R.Fits x a :=
  fun x hx => R.plan_fits a x (Law.support_cond_subset _ _ hx)

namespace Pattern
variable {P : Protocol} {R : RunModel P} (π : Pattern R) (ideal F : Finset (Fin P.runs)) (views : Fin P.runs → R.View)

/-- The plan of run `i` when Alice has the coin `a` in it. -/
def draw (i : Fin P.runs) (a : Bool) : Law R.Plan :=
  if i ∈ ideal then R.ideal else if i ∈ π.hidden then R.hidden a else .pure (π.plan i a)

def entry (a : P.String) (i : Fin P.runs) : Law (R.Plan ⊕ R.View) :=
  if i ∈ F then .pure (.inr (views i)) else (π.draw ideal i (a i)).map .inl

/-- The messages when Alice has the coins `a`, the runs in `F` have fixed views, and those in `ideal` are ideal. -/
def messages (a : P.String) : Law P.Messages := (Law.pi (π.entry ideal F views a)).bind R.assemble

/-- Bob's string. -/
def key (a : P.String) : P.String := fun i => if i ∈ π.hidden then a i else R.keyBit i (π.plan i (a i))

open Classical in
/-- The mean of a function of the messages and Bob's string, counted as 0 unless Alice's coins are almost balanced. -/
def value (p : P.Messages × P.String → ℝ) (a : P.String) : ℝ :=
  if R.Balanced a then (π.messages ideal F views a).ex fun m => p (m, π.key a) else 0

variable {ideal F views}

/-- The messages do not depend on the coins of ideal runs, nor on anything but the view of a fixed run. -/
theorem messages_congr {ideal' : Finset (Fin P.runs)} {a a' : P.String} (same : ∀ i ∉ F, i ∈ ideal ↔ i ∈ ideal')
    (coins : ∀ i ∉ F, i ∉ ideal → a i = a' i) : π.messages ideal F views a = π.messages ideal' F views a' := by
  refine congrArg (fun μ => (Law.pi μ).bind R.assemble) (funext fun i => ?_)
  by_cases fixed : i ∈ F
  · simp [entry, fixed]
  by_cases h : i ∈ ideal
  · simp [entry, draw, h, ← same i fixed]
  · simp [entry, draw, ← same i fixed, coins i fixed h]

/-- If there is room, one run can be drawn first. -/
theorem messages_eq_bind {o : Fin P.runs} {a : P.String} (free : o ∉ F) (room : R.Room F a o) :
    π.messages ideal F views a =
      ((π.draw ideal o (a o)).bind R.alone).bind fun v => π.messages ideal (insert o F) (update views o v) a := by
  have fits (i) : ∀ x ∈ (π.draw ideal i (a i)).support, R.Fits x (a i) := by
    unfold draw
    split_ifs
    · exact R.ideal_fits _
    · exact R.hidden_fits _
    · simpa using π.fits i _
  refine Law.ext' fun φ => ?_
  have fixed (v : R.View) := Run.ex_pi_off (μ := π.entry ideal F views a) (ν := π.entry ideal (insert o F) (update views o v) a) o
    (fun j ne => by simp [entry, ne]) fun d => (R.assemble d).ex φ
  have view (v : R.View) : π.entry ideal (insert o F) (update views o v) a o = .pure (.inr v) := by simp [entry]
  simp only [messages, Law.ex_bind, fixed, view, Law.ex_pure]
  rw [Run.ex_pi_off o (fun _ _ => rfl), show π.entry ideal F views a o = _ from ite_eq_right free, Law.ex_map]
  refine Law.ex_congr_support _ fun x hx => ?_
  rw [Law.ex_comm (R.alone x)]
  refine Law.ex_congr_support _ fun d hd => ?_
  rw [R.assemble_update d F a o (fun j _ out => ?_) room x _ (fits o x hx), Law.ex_bind]
  have mem := Law.mem_support_pi.mp hd j
  rw [entry, ite_eq_right out] at mem
  obtain ⟨y, hy, eq⟩ := Law.mem_support_map.mp mem
  exact ⟨y, eq.symm, fits j y hy⟩

end Pattern
end EKEX
