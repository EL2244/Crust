import List123.Identity.Steps

/-!
# A safe route for one flat (Section 5.4)

We travel from the exponents `0` to the exponents `w`, one step at a time. For any one set `X` of forms there is a route on
which `u(X)` never steps up from `0` to `1`, so that we never divide by `λ(X)`.
-/

open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Fintype E] [DecidableEq E] [Arrangement K σ E]
  {𝒟 : Submonoid (ParamOp E σ K)} {B₀ X : Finset E} {u w : E → ℤ}

/-- `𝒟` allows every derivative and every factor `λ(Y) + k` of a nonempty flat `Y`, except perhaps `λ(X)`. -/
structure AllowsAllBut (X : Finset E) (𝒟 : Submonoid (ParamOp E σ K)) : Prop where
  ξ_mem : ∀ v ≠ 0, const (ξ v) ∈ 𝒟
  factor_mem : ∀ Y k, Y.Nonempty → (∃ B, flat B = Y) → (Y = X → k ≠ 0) → factor Y k ∈ 𝒟

/-- Whenever `w(X) > 0`, a member of the basis `B₀` that is outside `X` can be exchanged for a form in `X`. This is all that
the proof needs from Hall's condition. -/
def CanExchange (B₀ : Finset E) (w : E → ℤ) : Prop :=
  ∀ X : Finset E, 0 < ∑ e ∈ X, w e → ∃ i ∈ B₀, i ∉ X ∧ ∃ j ∈ X, f j ⬝ᵥ dual B₀ i ≠ 0

/-- Any `w ≥ u` is reached from `u` by adding unit vectors. -/
theorem induction_on_steps {motive : ∀ w, u ≤ w → Prop} (start : motive u le_rfl)
    (step : ∀ w a h h', motive w h → motive (w + ε a) h') (w : E → ℤ) (h : u ≤ w) : motive w h := by
  obtain ⟨d, rfl⟩ : ∃ d : E →₀ ℕ, w = fun e => u e + d e :=
    ⟨Finsupp.equivFunOnFinite.symm fun e => (w e - u e).toNat,
      funext fun e => by have : u e ≤ w e := h e; simp; omega⟩
  induction d using exponent_induction with
  | zero => simpa using start
  | succ d a ih =>
    have : (fun e => u e + (d + Finsupp.single a 1 : E →₀ ℕ) e) = (fun e => u e + d e) + ε a :=
      funext fun e => by simp [Pi.single_apply, Finsupp.single_apply, eq_comm, add_assoc]
    simpa only [this] using step _ a _ (this ▸ h) (ih fun e => by simp)

/-- It is always safe to go down. -/
theorem AllowsAllBut.go_down (h𝒟 : AllowsAllBut X 𝒟) (h : u ≤ w) : generated w ≤ saturation 𝒟 (generated u) := by
  induction w, h using induction_on_steps with
  | start => exact le_saturation
  | step w a _ _ ih => exact (lower w a h𝒟.ξ_mem).trans (saturation_le ih)

/-- It is safe to go up if `u(X)` ends at `0` or below, or starts above `0`. -/
theorem AllowsAllBut.go_up (h𝒟 : AllowsAllBut X 𝒟) (h : u ≤ w) (safe : ∑ e ∈ X, w e ≤ 0 ∨ 0 < ∑ e ∈ X, u e) :
    generated u ≤ saturation 𝒟 (generated w) := by
  induction w, h using induction_on_steps with
  | start => exact le_saturation
  | step w a h _ ih =>
    have : ∑ e ∈ X, u e ≤ ∑ e ∈ X, w e := sum_le_sum fun e _ => h e
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single'] at safe
    refine (ih (by omega)).trans (saturation_le (raise w a fun B ha => h𝒟.factor_mem _ _ ⟨a, ha⟩ ⟨B, rfl⟩ ?_))
    rintro rfl
    rw [ite_eq_left ha] at safe
    omega

/-- **Lemma 5.4.** The factor `λ(X)` can be avoided on the way from `g₀ = 1 / f_B₀` to `M_w`. -/
theorem safe_route (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) (h𝒟 : AllowsAllBut X 𝒟) :
    const (frac 0 B₀) ∈ saturation 𝒟 (generated w) := by
  obtain hX | hX := le_or_gt (∑ e ∈ X, w e) 0
  -- If `w(X) ≤ 0`, go down first.
  · exact saturation_le (h𝒟.go_up inf_le_right (.inl hX)) (h𝒟.go_down inf_le_left (hB₀.frac_mem 0))
  -- Otherwise an exchange lets us start from `u(X) = 1`, and we go up first.
  obtain ⟨i, hi, hiX, j, hjX, hij⟩ := hw X hX
  have exchanged : frac 0 B₀ = frac (ε j - ε i) (insert j (B₀.erase i)) := mul_left_cancel₀ (form_ne_zero i) <| by
    rw [← frac_erase 0 hi, frac_eq_insert 0 (mt (hB₀.independent.vanishes_dual hi j) hij), ← frac_add_ε, ← frac_add_ε,
      zero_add, sub_add_cancel]
  rw [exchanged]
  exact saturation_le (h𝒟.go_down le_sup_right) <|
    h𝒟.go_up le_sup_left (.inr (by simp [hiX, hjX])) ((hB₀.exchange hi hij).frac_mem _)

end List123
