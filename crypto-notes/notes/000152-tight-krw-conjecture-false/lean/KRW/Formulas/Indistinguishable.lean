import KRW.Formulas.Strings
import Shared.Probability.Uniform

/-! # Indistinguishability against cheap formulas, and the usual rules for hybrid arguments -/

noncomputable section

namespace KRW.Measure

open Complexity

variable {α β Ω : Type} [Bits α] [Bits β] {M : Measure} {d d' η η' : ℝ} {μ ν ξ : Law α}

/-- No formula of cost `d` tells `μ` from `ν` with an advantage above `η`. -/
def Indist (M : Measure) (d η : ℝ) (μ ν : Law α) : Prop := ∀ p, M.Decides d p → μ.pr p - ν.pr p ≤ η

namespace Indist

theorem symm (h : M.Indist d η μ ν) : M.Indist d η ν μ := fun p hp => by linarith [h _ hp.not, μ.pr_not p, ν.pr_not p]

theorem trans (h : M.Indist d η μ ν) (h' : M.Indist d η' ν ξ) : M.Indist d (η + η') μ ξ := fun p hp => by
  linarith [h p hp, h' p hp]

theorem mono (h : M.Indist d η μ ν) (hd : d' ≤ d) (hη : η ≤ η') : M.Indist d' η' μ ν := fun p hp => (h p (hp.mono hd)).trans hη

/-- A cheap map of the sample does not help. -/
theorem map {φ : α → β} (h : M.Indist d η μ ν) (hφ : M.Computes d' φ) : M.Indist (d - d') η (μ.map φ) (ν.map φ) :=
  fun _ hp => h _ ((hp.comp hφ).mono (by linarith))

/-- A random choice that both sides make alike may be fixed. -/
theorem bind (ρ : Law Ω) {μ ν : Ω → Law α} (h : ∀ r ∈ ρ.support, M.Indist d η (μ r) (ν r)) :
    M.Indist d η (ρ.bind μ) (ρ.bind ν) := fun p hp => by
  rw [Law.pr_bind, Law.pr_bind, ← Law.ex_sub]
  exact ρ.ex_le_const_support fun r hr => h r hr p hp

/-- Nor does a randomized map that is cheap for each fixed value of its coins (Definition 9.6). -/
theorem randomMap (h : M.Indist d η μ ν) (ρ : Law Ω) {φ : Ω → α → β} (hφ : ∀ r, M.Computes d' (φ r)) :
    M.Indist (d - d') η (μ.bind fun x => ρ.map (φ · x)) (ν.bind fun x => ρ.map (φ · x)) := by
  have swap (μ : Law α) : (μ.bind fun x => ρ.map (φ · x)) = ρ.bind fun r => μ.map (φ r) := Law.bind_comm μ ρ _
  rw [swap, swap]
  exact bind ρ fun r _ => h.map (hφ r)

theorem prod {μ' ν' : Law β} (h : M.Indist d η μ ν) (h' : M.Indist d η' μ' ν') :
    M.Indist d (η + η') (μ.prod μ') (ν.prod ν') :=
  ((h.randomMap μ' (φ := fun y x => (x, y)) fun _ => .proj).trans
    (bind ν fun x _ => h'.map (φ := fun y => (x, y)) .proj)).mono (by simp) le_rfl

/-- The hybrid argument. -/
theorem hybrid {μ : ℕ → Law α} {n : ℕ} (h : ∀ j < n, M.Indist d η (μ (j + 1)) (μ j)) : M.Indist d (n * η) (μ n) (μ 0) := by
  induction n with
  | zero => simp [Indist]
  | succ n ih => exact ((h n n.lt_succ_self).trans (ih fun j hj => h j (by omega))).mono le_rfl (by push_cast; linarith)

end Indist

/-- For each value of `value` there is a law on the valid inputs with that value, and formulas of cost `d` cannot tell the two
apart with an advantage above `η`. -/
def HardOnAverage (M : Measure) (d η : ℝ) (valid value : α → Prop) : Prop :=
  ∃ μ : Bool → Law α, (∀ b, ∀ x ∈ (μ b).support, valid x ∧ (value x ↔ b = true)) ∧ M.Indist d η (μ true) (μ false)

theorem HardOnAverage.mono {valid value : α → Prop} (h : M.HardOnAverage d η valid value) (hd : d' ≤ d) (hη : η ≤ η') :
    M.HardOnAverage d' η' valid value := Exists.imp (fun _ h => ⟨h.1, h.2.mono hd hη⟩) h

/-- What is hard on average is hard in the worst case. -/
theorem HardOnAverage.lt_ofPartial [Readable α] {valid value : α → Prop} (h : M.HardOnAverage d η valid value) (hη : η < 1) :
    d < M.ofPartial (asPartial valid value) := by
  obtain ⟨μ, support, indist⟩ := h
  by_contra! le
  obtain ⟨p, cheap, hp⟩ := ofPartial_le_iff.1 le
  have right (b : Bool) (x : α) (hx : x ∈ (μ b).support) : p (write x) ↔ b = true :=
    hp _ b (mem_asPartial.2 (by simpa only [read_write] using support b x hx))
  have := indist _ (cheap.comp_proj fun x : α => write x)
  rw [Law.pr_eq_one_iff.2 fun x hx => (right true x hx).2 rfl,
    Law.pr_eq_zero_iff.2 fun x hx => (right false x hx).not.2 Bool.false_ne_true] at this
  linarith

end KRW.Measure
