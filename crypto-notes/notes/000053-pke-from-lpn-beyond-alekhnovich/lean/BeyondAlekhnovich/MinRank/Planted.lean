import BeyondAlekhnovich.MinRank.Independent
import BeyondAlekhnovich.MinRank.Syndromes
import BeyondAlekhnovich.MinRank.Scales
import PlainMinRank.Definitions.Primitives
import Shared.LinearAlgebra.GrowthTactic

/-!
# Object (ii): planted low-rank systems

The planted matrix has `(1, s)` in its first row, and the noise `E` below that.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity Cryptography Filter Shared
open PlainMinRank (Circuits.classical)

theorem Plantable.as_matrices {K p M q S : ℕ} [NeZero M] {r ε : ℝ}
    (h : Plantable q (SecretAndNoise (κ := Fin K) (R := Fin p) r) S ε)
    (hK : K < M) (hp : p < M) : ∃ P : Law (Fin q → Mat M), Pseudorandom P S ε ∧
      ∀ H ∈ P.support, ∃ W : Mat M, (∀ i, PlainMinRank.innerProduct (H i) W = 0) ∧ W 0 0 = 1 ∧ W.rank ≤ 1 + r := by
  let top (k : Option (Fin K)) : Fin M := k.elim 0 fun k => ⟨k + 1, by omega⟩
  let inner (x : Fin p) : Fin M := ⟨x + 1, by omega⟩
  let place : Option (Fin K) ⊕ Fin p × Fin p → Fin M × Fin M := Sum.elim (fun k => (0, top k)) fun z => (inner z.1, inner z.2)
  have inj : place.Injective := by
    rintro ((_ | k) | ⟨x, y⟩) ((_ | k') | ⟨x', y'⟩) <;> simp [place, top, inner, Fin.ext_iff, Prod.ext_iff]
  obtain ⟨P, looks, solved⟩ := h.extend inj
  let reshape : (Fin M × Fin M → Str q) ≃ (Fin q → Mat M) :=
    ⟨fun H i => .of fun x y => H (x, y) i, fun H z i => H i z.1 z.2, fun _ => rfl, fun _ => rfl⟩
  refine ⟨P.map reshape, ?_, fun H' hH' => ?_⟩
  · rw [Pseudorandom, ← law_bijective reshape.bijective]
    exact Indist.map_proj looks (by fun_prop : IsProj fun (H : Fin M × Fin M → Str q) i x y => H (x, y) i)
  obtain ⟨H, hH, rfl⟩ := Law.mem_support_map.1 hH'
  obtain ⟨W, ⟨w, ⟨one, low⟩, hW⟩, zero⟩ := solved H hH
  refine ⟨.of fun x y => W (x, y), fun i => Eq.trans ?_ (congrFun zero i), ?_, ?_⟩
  · show ∑ x, ∑ y, H (x, y) i * W (x, y) = _
    simp [combine, Fintype.sum_prod_type, mul_comm]
  · refine (congrFun hW (place (.inl none))).trans ?_
    simp only [inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one]
  have spread {α : Type} [Fintype α] {E : α → Fin p → F2} (h : RankLE E r) :
      RankLE (fun b a => ∑ y, if inner y = b then E a y else 0) r := by
    obtain ⟨ι, _, A, B, le, h⟩ := h.factorization
    refine .of_factors (fun b t => ∑ y, if inner y = b then B t y else 0) (fun t a => A a t) le fun b a => ?_
    simp only [h, Finset.sum_mul]
    exact Eq.trans (Finset.sum_congr rfl fun y _ => by split_ifs <;> simp [mul_comm]) Finset.sum_comm
  have first : RankLE (fun a b => (if 0 = a then 1 else 0) * ∑ k, if top k = b then w (.inl k) else 0 : Fin M → Fin M → F2) 1 :=
    .of_rank_le (Matrix.rank_vecMulVec_le _ _) Nat.cast_one.le
  refine (first.add (spread (spread low))).congr (M' := fun x y => W (x, y)) fun a b => ?_
  simp only [hW, place, Pi.add_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun x _ => ?_)
  · by_cases h : 0 = a <;> simp only [h, true_and, false_and, ite_true, ite_false, one_mul, zero_mul, Finset.sum_const_zero]
  · by_cases h : inner x = a <;> simp only [h, true_and, false_and, ite_true, ite_false, Finset.sum_const_zero]

/-- The sizes: with `γ = 1 / 4m` and matrices `E` of side `2 ^ (ℓ * m)`, just below `2 ^ l`, there are at most half as
many equations as `E` has entries, and the rank is small enough. -/
theorem planted_sizes {m ℓ l : ℕ} (hm : 0 < m) (large : 12 * m * (m + 2) ≤ l) (above : l < ℓ * m + m + 2) :
    let γ : ℝ := 1 / (4 * m)
    (l : ℝ) * (2 - γ) + 1 ≤ 2 * (ℓ * m) ∧ (l : ℝ) - ℓ ≤ (2 - γ - 1 - 2 * γ) * l := by
  intro γ
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have large : (12 * m * (m + 2) : ℝ) ≤ l := by exact_mod_cast large
  have above : (l : ℝ) < ℓ * m + m + 2 := by exact_mod_cast above
  have lower : 3 * (m + 2) ≤ γ * l := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have upper : γ * l ≤ ℓ / 3 := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    nlinarith
  constructor <;> linarith

theorem planted_systems (hard : Assumption) :
    ∃ μ γ : ℝ, 1 < μ ∧ μ < 2 ∧ 0 < γ ∧ OnLogScale (Circuits.classical.HasPlantedSystem μ γ) := by
  obtain ⟨a, hides⟩ := independent_noise hard 1
  obtain ⟨m, ⟨noise, looks, thin⟩, ham⟩ := ((hides 0).and (eventually_gt_atTop a)).exists
  have hm : 0 < m := Nat.zero_lt_of_lt ham
  have pos : (0 : ℝ) < 1 / (4 * m) := by positivity
  have small : (1 : ℝ) / (4 * m) < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast (by omega : 1 < 4 * m))
  refine ⟨2 - 1 / (4 * m), 1 / (4 * m), by linarith, by linarith, pos, fun c => ?_⟩
  have scales := OnLogScale.of_polynomially (Q := fun n S ε =>
    Pseudorandom (noisy (unif (Fin (n ^ a) → _)) (noise n)) S ε ∧ ∀ E ∈ (noise n).support, Thin (1 / (n : ℝ) ^ 1) E)
    looks (monotonic_indist _ _) (thin.mono fun _ thin _ _ h => ⟨h, thin⟩)
  filter_upwards [scales.comparable (m + 2) (c + 13), eventually_ge_atTop (12 * m * (m + 2)), eventually_ge_atTop (2 * m + 4),
    (by growth : ∀ᶠ l : ℕ in atTop, (c + 13) * l ≤ 2 ^ l)] with l h large large' linear S ε hS hε
  obtain ⟨ℓ, below, above⟩ : ∃ ℓ, ℓ * m + 2 ≤ l ∧ l < ℓ * m + m + 2 :=
    ⟨(l - 2) / m, by have := Nat.div_add_mod' (l - 2) m; have := Nat.mod_lt (l - 2) hm; omega⟩
  obtain ⟨looks, thin⟩ := h _ _ le_rfl le_rfl ℓ (by linarith [Nat.zero_le ℓ])
  obtain ⟨equations, rank⟩ := planted_sizes hm large above
  obtain ⟨e, he⟩ : ∃ e, e + 1 = 2 * (ℓ * m) := ⟨2 * (ℓ * m) - 1, by omega⟩
  have secret : ℓ * a ≤ ℓ * m := Nat.mul_le_mul_left ℓ ham.le
  have le {x y : ℕ} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h
  have lt {x y : ℕ} (h : ℓ * x < y) : (2 ^ ℓ) ^ x < 2 ^ y := (pow_mul ..).ge.trans_lt (Nat.pow_lt_pow_right one_lt_two h)
  have entries : (2 ^ ℓ) ^ m * (2 ^ ℓ) ^ m = 2 ^ (e + 1) := by rw [← pow_mul, ← pow_add, he, two_mul]
  have few : PlainMinRank.power (2 ^ l) (2 - 1 / (4 * m)) ≤ 2 ^ e := Nat.ceil_le.2 <| by
    have : (e + 1 : ℝ) = 2 * (ℓ * m) := by exact_mod_cast he
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← Real.rpow_natCast _ e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have size : S + 12 * (2 ^ (2 * l)) ^ 4 ≤ 2 ^ ((c + 13) * l) := by
    have h₁ := le (show c * l ≤ c * l + 2 * l * 4 by omega)
    have h₂ := le (show 2 * l * 4 ≤ c * l + 2 * l * 4 by omega)
    have h₃ := le (show c * l + 2 * l * 4 + 4 ≤ (c + 13) * l by rw [add_mul]; omega)
    rw [pow_add _ _ 4] at h₃
    rw [← pow_mul]
    omega
  obtain ⟨P, looks, solved⟩ := (plantable_of_thin_noise (⟨0, by simp⟩ : Fin ((2 ^ ℓ) ^ 0)) looks thin
    ((Fintype.card_fin _).trans_lt (lt (by omega))) (by rw [Fintype.card_fin, entries]; exact le (by omega))
    (few.trans (le (by omega))) size).as_matrices (M := 2 ^ (l - 1)) (lt (by omega)) (lt (by omega))
  refine ⟨P, Indist.mono looks le_rfl (le_trans ?_ hε), fun H hH => ?_⟩
  · have singular : (2 : ℝ) ^ PlainMinRank.power (2 ^ l) (2 - 1 / (4 * m)) / 2 ^ 2 ^ (e + 1) ≤ 1 / 2 ^ ((c + 13) * l) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by have := le (show l ≤ e by omega); omega)
    have half := one_div_pow_le_one_div_pow_of_le (one_le_two (α := ℝ)) (show c * l + 1 ≤ (c + 13) * l by rw [add_mul]; omega)
    rw [pow_succ, ← div_div] at half
    rw [Fintype.card_fin, entries]
    linarith
  · obtain ⟨W, zero, one, low⟩ := solved H hH
    refine ⟨W, zero, one, low.trans ?_⟩
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right ℓ hm)
    have exponent : (ℓ + f + 2 : ℝ) ≤ l := by exact_mod_cast hf ▸ below
    have : (1 : ℝ) ≤ 2 ^ f := one_le_pow₀ one_le_two
    refine le_trans ?_ ((Real.rpow_natCast 2 (f + 2)).ge.trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)))
    rw [Fintype.card_fin, pow_one, one_div_mul_eq_div]
    simp only [← pow_mul, hf, pow_add, Nat.cast_mul]
    rw [mul_div_cancel_left₀ _ (by positivity)]
    push_cast
    linarith

end BeyondAlekhnovich.MinRank
