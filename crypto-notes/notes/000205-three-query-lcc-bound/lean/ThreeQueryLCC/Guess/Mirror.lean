import ThreeQueryLCC.Guess.Scales

/-!
# Paths that mirror each other

A path from `0` to `Ω = ∑ k, u k` switches its pieces on one after another. The integral of `B (Ω - p) (dp)` then adds
up the terms `B (u k) (u l)` in which `l` comes first. A second path that takes the pieces in the opposite order
collects the other terms, and the two together give all of `B Ω Ω`. This file proves that for soft steps. It is the
balance between `β` and `1 / β` of Section 3.4.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Finset Real

variable {V I J K : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] [Fintype J] [Fintype K] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

theorem hasIntegral_steps {r : I → ℝ} {r' : J → ℝ} (hr : ∀ i, 0 < r i) (hr' : ∀ j, 0 < r' j) (v : I → V) (w : J → V) :
    HasIntegral (fun s => B (∑ i, v i - ∑ i, step (r i * s) • v i) (∑ j, step (r' j * s) • w j))
      (∑ j, ∑ i, B (v i) (w j) * overlap (r' j / r i)) := by
  refine (HasIntegral.sum fun j => .sum fun i => (hasIntegral_overlap (hr i) (hr' j)).const_mul (B (v i) (w j))).congr
    (fun s _ => ?_) rfl
  rw [← sum_sub_distrib]
  simp only [map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp; ring

/-- The path `p` switches on the piece `u k` at the scale `1 / β k`, as far as `B` can tell. That is, it is a sum of
mutually `B`-orthogonal paths, each of which does so up to a factor `α c` of its own. -/
def HasProfile (p : ℝ → V) (β : K → ℝ) (u : K → V) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (α : C → ℝ) (v : C → K → V), (∀ c, 0 < α c) ∧
    (∀ s, p s = ∑ c, ∑ k, step (α c * β k * s) • v c k) ∧ (∀ k, ∑ c, v c k = u k) ∧
    ∀ c c' k l, c ≠ c' → B (v c k) (v c' l) = 0

variable {B} {p q : ℝ → V} {β : K → ℝ} {u u' : K → V} {Ω : V}

/-- Since the integral is invariant under rescaling, it does not see the factors `α c`. -/
theorem HasProfile.hasIntegral (h : HasProfile B p β u) (hβ : ∀ k, 0 < β k) (hu : ∑ k, u k = Ω) {t t' : ℝ} (ht : 0 < t)
    (ht' : 0 < t') : HasIntegral (fun s => B (Ω - p (t * s)) (p (t' * s)))
      (∑ l, ∑ k, B (u k) (u l) * overlap (t' / t * (β l / β k))) := by
  obtain ⟨C, _, α, v, hα, hp, hv, orth⟩ := h
  have pos {t : ℝ} (ht : 0 < t) (i : C × K) : 0 < α i.1 * β i.2 * t := mul_pos (mul_pos (hα _) (hβ _)) ht
  refine (hasIntegral_steps B (pos ht) (pos ht') (fun i => v i.1 i.2) fun i => v i.1 i.2).congr (fun s _ => ?_) ?_
  · rw [Fintype.sum_prod_type_right]
    simp only [hv, hu, hp, Fintype.sum_prod_type, mul_assoc]
  simp only [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun l _ => sum_comm.trans (sum_congr rfl fun k _ => ?_)
  simp only [← hv, map_sum, LinearMap.sum_apply, sum_mul]
  refine sum_congr rfl fun c' _ => sum_congr rfl fun c _ => ?_
  obtain rfl | hc := eq_or_ne c c'
  · have := hα c
    congr 2
    field_simp
  · simp only [orth c c' k l hc, zero_mul]

/-- Two paths with opposite profiles together account for all of `B Ω Ω`. -/
theorem HasProfile.mirror (hp : HasProfile B p β u) (hq : HasProfile B q (fun k => (β k)⁻¹) u') (hβ : ∀ k, 0 < β k)
    (hu : ∑ k, u k = Ω) (hu' : ∑ k, u' k = Ω) (same : ∀ k l, B (u' k) (u' l) = B (u k) (u l)) :
    HasIntegral (fun s => B (Ω - p s) (p (2 * s) - p s) + B (Ω - q (2 * s)) (q (2 * s) - q s)) (B Ω Ω * log 2) := by
  have hβ' (k) := inv_pos.2 (hβ k)
  refine (((hp.hasIntegral hβ hu one_pos two_pos).sub (hp.hasIntegral hβ hu one_pos one_pos)).add
    ((hq.hasIntegral hβ' hu' two_pos two_pos).sub (hq.hasIntegral hβ' hu' two_pos one_pos))).congr
    (fun s _ => by simp only [one_mul, map_sub (B _)]) ?_
  have cancel {ρ : ℝ} (hρ : 0 < ρ) : overlap (2 * ρ) - overlap ρ + (overlap ρ⁻¹ - overlap (2 * ρ)⁻¹) = log 2 := by
    linarith [overlap_sub_overlap_inv hρ, overlap_sub_overlap_inv (mul_pos two_pos hρ), log_mul two_ne_zero hρ.ne']
  simp only [same, ← sum_sub_distrib, ← sum_add_distrib, ← mul_sub, ← mul_add, ← hu, map_sum, LinearMap.sum_apply,
    sum_mul]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [← cancel (div_pos (hβ l) (hβ k)), mul_inv, inv_div, inv_div_inv]
  simp

end ThreeQueryLCC.Guess
