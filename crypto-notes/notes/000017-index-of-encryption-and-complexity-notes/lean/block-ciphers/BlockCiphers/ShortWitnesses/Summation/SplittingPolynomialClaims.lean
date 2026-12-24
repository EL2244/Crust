import Mathlib
import Foundations.Bits.Degree
import Foundations.Bits.Field
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Math.MvPolyFun
import Foundations.Notions.Kdm
import Foundations.Prob.Hiding
import Foundations.Prob.Plant
import Foundations.Extra

/-! Over a field of order 2^h and for i < h, a polynomial function of degree below 2^(i+1) splits into two summands
of degree below 2^i, each a linear combination of its values (`exists_isSplit`). A claim on one bit of its value
splits into claims on the summands (`IsSplit.claim_iff`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

section Halves

variable {K σ : Type} [Field K]

/-- The point θ u + b in the case of the first summand and θ b + u in the case of the second. -/
def mix (s : F2) (θ : K) (b u : σ → K) : σ → K := if s = 1 then θ • b + u else θ • u + b

/-- The vector w + s y, that is, w + y if s = 1 and w otherwise. -/
def base (s : F2) (w y : σ → K) : σ → K := if s = 1 then w + y else w

theorem base_base [CharP K 2] (s : F2) (w y : σ → K) : base s (base s w y) y = w := by
  unfold base
  split_ifs
  · funext i; simp [add_assoc, CharTwo.add_self_eq_zero]
  · rfl

variable [Fintype K] (κ : F2 → K → K)

/-- The summand of Φ indexed by s, taken at the vector b. -/
def half (s : F2) (Φ : (σ → K) → K) (b u : σ → K) : K := ∑ θ, κ s θ * Φ (mix s θ b u)

/-- With these coefficients, each polynomial of degree below 2 d splits into summands of degree below d. -/
def IsSplit (d : ℕ) : Prop :=
  ∀ (σ : Type) (Φ : (σ → K) → K), DegLT Φ (2 * d) → (∀ s b, DegLT (half κ s Φ b) d) ∧
    ∀ y w, Φ y = half κ 0 Φ w (y + w) + half κ 1 Φ (w + y) (y + (w + y))

/-- The side, that is, the summand whose claim holds whenever the claim on Φ y holds. -/
def side (φ : K →+ F2) (Φ : (σ → K) → K) (y w : σ → K) (r : F2) : F2 := r + φ (half κ 0 Φ w (y + w))

variable {κ}

/-- The defect of the claim r + s e on the summand indexed by s, in terms of the side and of the defect
of the claim e on Φ y. -/
theorem IsSplit.defect {d : ℕ} (hκ : IsSplit κ d) (φ : K →+ F2) {Φ : (σ → K) → K} (hΦ : DegLT Φ (2 * d))
    (y w : σ → K) (r e s : F2) :
    r + s * e + φ (half κ s Φ (base s w y) (y + base s w y)) = side κ φ Φ y w r + s * (e + φ (Φ y)) := by
  rw [(hκ σ Φ hΦ).2 y w, map_add, side]
  rcases F2.eq_zero_or_one s with rfl | rfl
  · simp only [base, zero_ne_one, ite_false, zero_mul, add_zero]
  · simp only [base, ite_true]
    generalize φ _ = a; generalize φ _ = b; decide +revert

theorem IsSplit.claim_iff {d : ℕ} (hκ : IsSplit κ d) (φ : K →+ F2) {Φ : (σ → K) → K} (hΦ : DegLT Φ (2 * d))
    (y w : σ → K) (r e s : F2) :
    r + s * (e + 1) = φ (half κ s Φ (base s w y) (y + base s w y)) ↔ side κ φ Φ y w r = s * (1 + e + φ (Φ y)) := by
  rw [← CharTwo.add_eq_zero, hκ.defect φ hΦ, CharTwo.add_eq_zero, add_comm e]

theorem exists_isSplit {h : ℕ} (K : BinField h) {i : ℕ} (hi : i < h) : ∃ κ : F2 → K → K, IsSplit κ (2 ^ i) := by
  obtain ⟨κ₀, κ₁, hκ⟩ := exists_weights_split (K := K) (d := 2 ^ i)
    (by rw [K.card, ← pow_succ']; exact Nat.pow_le_pow_right two_pos hi)
  refine ⟨fun s => if s = 1 then κ₁ else κ₀, fun σ Φ hΦ => ?_⟩
  obtain ⟨deg, sum⟩ := hκ σ Φ hΦ
  have cancel (y w : σ → K) : y + (w + y) = w := by
    funext i; simp [add_left_comm (y i), CharTwo.add_self_eq_zero]
  refine ⟨fun s b => ?_, fun y w => ?_⟩
  · rcases F2.eq_zero_or_one s with rfl | rfl
    exacts [(deg b).1, (deg b).2]
  · have := sum w (y + w)
    rw [cancel] at this
    rw [cancel, this, add_comm w y]
    rfl

end Halves

section Affine

variable {h : ℕ} {K : BinField h} {σ α : Type} [Finite σ] [Bits α] {f g : α → σ → K}

@[fun_prop] theorem isAffine_mix (s : F2) (θ : K) (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine fun x => mix s θ (f x) (g x) := by
  have smul : IsAffine fun v : σ → K => θ • v := .of_additive (smul_add θ)
  unfold mix
  split_ifs
  exacts [(smul.comp hf).add hg, (smul.comp hg).add hf]

@[fun_prop] theorem isAffine_base (s : F2) (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine fun x => base s (f x) (g x) := by
  unfold base
  split_ifs
  exacts [hf.add hg, hf]

/-- A circuit for a linear combination of values with fixed coefficients. -/
theorem hasCirc_comb (c : K → K) : HasCirc (fun v : K → K => ∑ θ, c θ * v θ) (h * (2 ^ h * h + 1)) := by
  have : IsAffine fun v : K → K => ∑ θ, c θ * v θ := .of_additive fun v w => by simp [mul_add, sum_add_distrib]
  simpa [K.len_eq, K.card] using this.hasCirc

end Affine

end Pke.Kdm
