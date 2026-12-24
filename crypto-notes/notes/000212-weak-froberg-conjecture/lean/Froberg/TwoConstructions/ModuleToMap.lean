import Froberg.TwoConstructions.ModuleToMap.TheMap
import Froberg.TwoConstructions.ModuleToMap.Degeneration
import Froberg.TwoConstructions.ModuleToMap.OneLine
import Froberg.TwoConstructions.ModuleToMap.GeneralMatrices
/-!
# From a module to a map (Proposition 9.2)

The derivative of a free module maps to that module tensored with F[t]/(t^(N+D)). In degree D its image fills D of the
powers of t. The other N are divided into blocks, of length Nₗ for the power of Yₗ, and the l-th block leaves at most
Nₗ βₗ(1 + dₗ/Nₗ). When the lengths are fractions, all degrees in t are multiplied by a common denominator g.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]

theorem distinct_nonzero_points (F : Type u) [Field F] [Infinite F] (n : ℕ) :
    ∃ p : Fin n → F, Function.Injective p ∧ ∀ j, p j ≠ 0 := by
  let e := Infinite.natEmbedding F
  refine ⟨fun j => e (j.1 + 1) - e 0, fun a b h => Fin.ext ?_,
    fun j h => Nat.succ_ne_zero _ (e.injective (sub_eq_zero.1 h))⟩
  exact Nat.succ.inj (e.injective (sub_left_inj.1 h))

/-- **Inequality (10.1).** The construction for the integer block lengths cₗ = g Nₗ. -/
theorem exists_map_of_lengths [Infinite F] {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (S : Finset Λ) (d c : Λ → ℕ)
    (D g : ℕ) (hg : 1 ≤ g) (hD : 1 ≤ D) (hd : ∀ l ∈ S, d l ≤ D) (hc : ∀ l ∈ S, 1 ≤ c l) (i : Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : AdmissibleMap F n Λ i, ((∑ l ∈ S, (c l : ℝ)) + g * D) * dim (P.X 0) = g * n * P.A.rank ∧
      ((∑ l ∈ S, (c l : ℝ)) + g * D) * P.cokerDim S d D ≤
        (∑ l ∈ S, c l * beta F n (S.erase l) d D (d l) (1 + g * d l / c l) + δ) * P.A.rank := by
  obtain ⟨p, hp, hp0⟩ := distinct_nonzero_points F n
  -- One tuple Yₗ(t) makes the source free.
  obtain ⟨L₀, generates⟩ := exists_generatesSource (g := g) i p hp
  have hC : (0 : ℝ) ≤ ∑ l ∈ S, (c l : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨η, hη, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ (∑ l ∈ S, (c l : ℝ) + S.card + 1) * η = δ := by
    have pos := add_pos_of_nonneg_of_pos (add_nonneg hC S.card.cast_nonneg) one_pos
    exact ⟨_, div_pos hδ pos, mul_div_cancel₀ _ pos.ne'⟩
  -- The bound for the l-th line, with a share of the error.
  let B : Λ → ℝ := fun l => c l * (beta F n (S.erase l) d D (d l) (1 + g * d l / c l) + η) + η
  have hB : ∑ l ∈ S, B l ≤
      ∑ l ∈ S, c l * beta F n (S.erase l) d D (d l) (1 + g * d l / c l) + δ := by
    simp only [B, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Step 4 gives a tuple for each line. A general tuple is good for all the lines at once,
  obtain ⟨L₁, lines⟩ := solutionDim_together L₀
    (S ×ˢ (Finset.Icc (g * D) (g * D + ∑ l ∈ S, c l) ×ˢ (Finset.univ : Finset (Λ → Bool)))) D S d
    (fun t => t.2.1) (fun t => c t.1) (fun t => onlyVaries F g t.1 t.2.2) (fun t => B t.1) (by
      rintro ⟨l, o, π⟩ ht
      have hl : l ∈ S := (Finset.mem_product.1 ht).1
      have ho : g * D ≤ o := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_product.1 ht).2).1).1
      obtain ⟨Z, σ, _, hZ⟩ := exists_defectLE_beta F n (S.erase l) d D (d l) (μ := 1 + g * d l / c l)
        (by positivity) hη
      obtain ⟨L, hL⟩ := one_line Z S d D g (c l) o hl (hc l hl) hd ho hZ hη
      exact ⟨L, hL π⟩)
  -- and so, by Step 3, for the whole system.
  obtain ⟨t, ht⟩ := degeneration (L₁.G D) L₁.Y S d c (fun l => B l * dim (L₁.G 0)) (g * D)
    fun l hl π o ho ho' => lines (l, o, π) (Finset.mem_product.2 ⟨hl,
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨ho, ho'⟩, Finset.mem_univ _⟩⟩)
  rw [← Finset.sum_mul] at ht
  obtain ⟨L₂, whole⟩ := absorb_weights L₁ (ht.trans (mul_le_mul_of_nonneg_right hB (dim_nonneg _)))
  -- A general combination with the first tuple has both properties, and gives the map.
  obtain ⟨J, hJ, hJ'⟩ := L₀.mix L₂
  obtain ⟨s, few, isFree⟩ := ((hJ _ _ _ _ _ _ _ (Or.inr whole)).and (hJ' i p generates)).exists
  obtain ⟨P, rankA, rankX, leaves⟩ := (J s).exists_map hg i p hp0 isFree D (∑ l ∈ S, c l) hD S d
  rw [Nat.cast_sum] at rankA
  refine ⟨P, ?_, ?_⟩
  · rw [rankA, rankX]
    exact mul_left_comm _ _ _
  · rw [rankA]
    exact (mul_le_mul_of_nonneg_left (leaves.trans few)
      (add_nonneg hC (mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg D)))).trans
      (le_of_eq (mul_left_comm _ _ _))

theorem exists_common_denominator {Λ : Type} (S : Finset Λ) (N : Λ → ℚ) (hN : ∀ l ∈ S, 0 < N l) :
    ∃ (g : ℕ) (c : Λ → ℕ), 0 < g ∧ ∀ l ∈ S, (c l : ℝ) = g * N l := by
  refine ⟨∏ l ∈ S, (N l).den, fun l => (∏ l ∈ S, (N l).den) / (N l).den * (N l).num.toNat,
    Finset.prod_pos fun l _ => (N l).den_pos, fun l hl => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => (N l).den) hl
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 (hN l hl)).le
  have : ((N l).den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (N l).den_pos.ne'
  beta_reduce
  rw [hk, Nat.mul_div_cancel_left _ (N l).den_pos, Rat.cast_def, ha, Int.toNat_natCast]
  push_cast
  field_simp

/-- **Proposition 9.2.** For positive rational lengths Nₗ with the sum N, some admissible map of ratio n / (N + D) has
(N + D) κ(ψ) ≤ ∑ₗ Nₗ βₗ(1 + dₗ/Nₗ), up to any error. -/
theorem module_to_map [Infinite F] {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (S : Finset Λ) (d : Λ → ℕ)
    (N : Λ → ℚ) (D : ℕ) (hD : 1 ≤ D) (hd : ∀ l ∈ S, d l ≤ D) (hN : ∀ l ∈ S, 0 < N l) (i : Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : AdmissibleMap F n Λ i, P.ratio = n / (∑ l ∈ S, (N l : ℝ) + D) ∧
      (∑ l ∈ S, (N l : ℝ) + D) * P.kappa S d D ≤
        ∑ l ∈ S, N l * beta F n (S.erase l) d D (d l) (1 + d l / N l) + δ := by
  obtain ⟨g, c, hg, hc⟩ := exists_common_denominator S N hN
  have g_pos : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have N_pos (l) (hl : l ∈ S) : (0 : ℝ) < N l := by exact_mod_cast hN l hl
  have length_pos : 0 < ∑ l ∈ S, (N l : ℝ) + D :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l hl => (N_pos l hl).le) (Nat.cast_pos.2 hD)
  obtain ⟨P, ratio, bound⟩ := exists_map_of_lengths (F := F) (n := n) S d c D g hg hD hd
    (fun l hl => Nat.cast_pos.1 ((mul_pos g_pos (N_pos l hl)).trans_eq (hc l hl).symm)) i (mul_pos g_pos hδ)
  have blocks : ∑ l ∈ S, c l * beta F n (S.erase l) d D (d l) (1 + g * d l / c l) =
      g * ∑ l ∈ S, N l * beta F n (S.erase l) d D (d l) (1 + d l / N l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => by rw [hc l hl, mul_div_mul_left _ _ g_pos.ne', mul_assoc]
  rw [blocks] at bound
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum] at ratio bound
  refine ⟨P, (div_eq_div_iff P.A.rank_pos.ne' length_pos.ne').2 (mul_left_cancel₀ g_pos.ne' (by linarith)), ?_⟩
  rw [AdmissibleMap.kappa, ← mul_div_assoc, div_le_iff₀ P.A.rank_pos]
  exact le_of_mul_le_mul_left (a := (g : ℝ)) (by linarith) g_pos

end Froberg.Dual
