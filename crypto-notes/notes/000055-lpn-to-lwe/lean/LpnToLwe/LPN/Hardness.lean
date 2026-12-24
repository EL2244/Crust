import LpnToLwe.Definitions
import LpnToLwe.Basic.Instances
import Shared.LinearAlgebra.Limits

/-!
# The LPN assumption in several dimensions at once

A problem that is hard for the parameter `k ≥ n ^ Ω(1)` is hard for the parameter `n`. This is also where the affine
maps of all later reductions are charged to the attacker.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Matrix

variable {S T k m m' : ℕ} {ε η φ δ : ℝ}

theorem HardLPN.fewer (h : HardLPN S ε k m η) (le : m' ≤ m) : HardLPN S ε k m' η :=
  fun rows _ few => h rows (few.trans le)

theorem HardLPN.le (h : HardLPN S ε k m η) (le : ε ≤ δ) : HardLPN S δ k m η :=
  fun rows _ few X _ g hg => (h rows few X g hg).le le

theorem HardLPN.nonneg (h : HardLPN S ε k m η) : 0 ≤ ε := (h Empty (by simp) ℤ 0 (zero_mem _)).nonneg

theorem HardLPN.of_decisionHard (h : ∀ m' ≤ m, (lpn k m' η).DecisionHard T ε) (hT : S + m * (k + 1) * (S + 4) ≤ T) :
    HardLPN S ε k m η := by
  intro rows _ few
  let e := Fintype.equivFin rows
  let rename {X : Type} : (Fin (Fintype.card rows) → X) ≃ (rows → X) := e.symm.arrowCongr (.refl X)
  let both : Matrix (Fin _) (Fin k) F2 × Str _ ≃ Matrix rows (Fin k) F2 × (rows → F2) := rename.prodCongr rename
  have proj : IsProj both := by
    rintro (⟨i, c⟩ | ⟨i, c⟩)
    exacts [.inl ⟨.inl ⟨e i, c⟩, rfl⟩, .inl ⟨.inr ⟨e i, c⟩, rfl⟩]
  refine .of_indist (T := T) ?_ (le_trans ?_ hT)
  · convert Indist.map_proj (h _ few) proj using 1
    · rw [bernoulliBits, Law.iid, ← Law.pi_map_comp (fun _ => bernoulliBit η) e.injective]
      ext ψ
      refine .trans (Law.ex_congr (unif (Str k)) fun s => .trans (Law.ex_congr (bernoulliBits (Fin _) η) fun err => ?_)
        (Law.ex_comm _ (unif _) fun err A => ψ (both (A, A *ᵥ s + err)))) (Law.ex_comm _ _ _)
      exact (ex_unif_equiv (rename (X := Str k)) fun A => ψ (A, of A *ᵥ s + rename err)).symm
    · exact ((congrArg (Law.map · both) unif_prod_unif).trans (law_bijective both.bijective)).symm
  · simp only [len_prod, len_matrix, len_fun, len_F2, Fintype.card_fin, mul_one, ← Nat.mul_add_one]
    gcongr

/-- Polynomial hardness, for every dimension `k ≥ n ^ δ`. -/
theorem LPNHard.eventually (h : LPNHard φ) (hδ : 0 < δ) (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ^ δ ≤ k →
    HardLPN (n ^ c) (1 / (n : ℝ) ^ c) k (n ^ c) ((k : ℝ) ^ (-φ)) := by
  obtain ⟨a, ha⟩ := exists_nat_ge (c / δ)
  obtain ⟨k₀, hard⟩ := eventually_atTop.1 (Eventually.and (h (2 * a + 2)) (eventually_ge_atTop 6))
  filter_upwards [((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (k₀ : ℝ),
    eventually_ge_atTop 1] with n large hn k hk
  obtain ⟨hard, six⟩ := hard k (by exact_mod_cast le_trans large hk)
  have le : n ^ c ≤ k ^ a := by
    suffices (n : ℝ) ^ c ≤ ((n : ℝ) ^ δ) ^ a by exact_mod_cast this.trans (pow_le_pow_left₀ (by positivity) hk a)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ((div_le_iff₀' hδ).1 ha)
  have pos : 0 < n ^ c := Nat.pow_pos hn
  have size : n ^ c + n ^ c * (k + 1) * (n ^ c + 4) ≤ k ^ (2 * a + 2) :=
    calc _ ≤ k ^ a * k ^ a + k ^ a * (k + 1) * (5 * k ^ a) :=
          add_le_add (le.trans (Nat.le_mul_self _)) (Nat.mul_le_mul (by gcongr) (by omega))
      _ = k ^ (2 * a) * (5 * k + 6) := by ring
      _ ≤ _ := by rw [pow_add]; gcongr; nlinarith
  have small : n ^ c ≤ k ^ (2 * a + 2) := (Nat.le_add_right _ _).trans size
  exact .of_decisionHard (fun m hm => Indist.mono (hard m (hm.trans small)) le_rfl
    (one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast small))) size

end LpnToLwe
