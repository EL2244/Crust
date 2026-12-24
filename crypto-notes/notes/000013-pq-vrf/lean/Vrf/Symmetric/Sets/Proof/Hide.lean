import Vrf.Symmetric.Sets.Proof.Ahead
import Vrf.Vole.AesHide.Main
/-! # Theorem C for several sets -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange

theorem setsHide : SetsHide := fun F κ v ρ ν ok hν G RG E B q n fits => by
  have := ok.finite; have := Fintype.ofFinite (Pt F)
  rcases isEmpty_or_nonempty F.I with _ | ⟨⟨a⟩⟩
  case' inl => have ρ0 : 0 ≤ (n * card F.I : ℕ) * ρ := by simp
  case' inr => have ρ0 : 0 ≤ (n * card F.I : ℕ) * ρ := mul_nonneg (Nat.cast_nonneg _) (le_trans ENNReal.toReal_nonneg (ok.stuck a))
  all_goals
    refine gap ok B (by unfold setsErr; positivity) fun e => ?_
    have g : Fine (start (F := F) e) [] := ⟨by constructor <;> simp [start, State.core, State.ms], by simp [start, State.Stuck], nofun, nofun⟩
    have := ahead_le ok (ν := ν) (n := n * card F.I) (N := q + n * (card F.I * (3 * v))) (loss (2 * ν)) (fun u D => ?_) (fun u D h => if_pos h)
      (fun u D g cr a b => last_le ok hν g cr a b) B fits (u := start e) (D := []) (.inr ⟨g, (zero_add _).le, by simp⟩)
    swap
    · unfold loss; split; exact zero_le; refine tsub_le_self.trans ?_; split; exact le_rfl; exact mean_ind_le_one _ _
    rw [upon_nil, upon_nil, mean_const] at this
    refine this.trans ?_
    have hv : (n * card F.I = 0) ∨ 1 ≤ v := by
      rcases isEmpty_or_nonempty F.I with _ | ⟨⟨a⟩⟩
      exacts [.inl (by simp), .inr ((by unfold nvHide; omega : 1 ≤ nvHide _).trans (ok.calls a))]
    rw [setsErr, show (q : ℝ) + 3 * (n * card F.I : ℕ) * v = (q + n * (card F.I * (3 * v)) : ℕ) by push_cast; ring]
    have hn : n * card F.I ≤ q + n * (card F.I * (3 * v)) := hv.elim (fun h => h ▸ Nat.zero_le _) fun h =>
      le_add_left (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))
    generalize q + n * (card F.I * (3 * v)) = N at *
    generalize n * card F.I = k at *
    have a1 := frac (k * 148 ^ 2) 129; have a2 := frac (3 * ν * k * κ) 128; have a3 := frac (12 * k * N) 256; have a4 := frac (ν * N) 128
    push_cast at a1 a2 a3 a4
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) ρ0,
      ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, show (148 : ℝ) ^ 2 = 21904 by norm_num, ENNReal.ofReal_pow (by positivity),
      ← a1, ← a2, ← a3, ← a4, potential]
    have hn' : (k : ℝ≥0∞) ≤ N := Nat.cast_le.2 hn
    refine (add_le_add_left (crowdAhead_nil k) _).trans ?_
    generalize ENNReal.ofReal (_ / _) = c
    calc _ = c + k * ENNReal.ofReal ρ + k * 21904 / 2 ^ 129 + 3 * ν * k * κ / 2 ^ 128 + (ν * N / 2 ^ 128) ^ 2 +
          (10 * k * N + 2 * k * k) / 2 ^ 256 := by
          simp only [start, State.ms, List.flatMap_nil, List.map_nil, List.sum_nil, lastErr, stepErr, div_eq_mul_inv]; ring
      _ ≤ _ := by
        gcongr
        exact (add_le_add_right (mul_le_mul_right hn' _) _).trans_eq (by ring)
end Vrf.Symmetric.Sets
