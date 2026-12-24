import TweakableRounds.OneBlock.Networks
import TweakableRounds.SecretKeys.Programs

/-! # Cascaded LRW1 as a network

Each inner permutation is written as a product of three. The middle factor is an S-box, and the outer ones go into the layers.
-/

noncomputable section
namespace TweakableRounds
open Cryptography Equiv Function

variable {r n : ℕ}

/-- The key of a layer is a pair of permutations. -/
abbrev PermPair (n : ℕ) : Type := Perm (Str n) × Perm (Str n)

/-- The layer that adds the tweak between two permutations. -/
def tweakLayer (P : PermPair n) : Layer (Str n) (Str n) 1 := fun t => blockwise (P.2 * Equiv.addRight t * P.1)

/-- The values of a uniform permutation at two points have a given difference with probability at most 1/(N - 1). -/
private theorem pr_difference_le (big : (0 : ℝ) < 2 ^ n - 1) {x x' : Str n} (ne : x ≠ x') (t t' : Str n) :
    ((unif (Perm (Str n))).pr fun P => P x + t = P x' + t') ≤ 1 / (2 ^ n - 1) := by
  rw [le_div_iff₀' big, Law.pr_eq_sum_fiber _ _ fun P : Perm (Str n) => P x, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (law fun P : Perm (Str n) => P x).sum_pr.le
  by_cases same : t = t'
  · rw [Law.pr_eq_zero _ fun P => by simp [same, ne], mul_zero]
    exact Law.pr_nonneg _ _
  · have next := pr_perm_next (S := {()}) (x := fun _ => x) (y := fun _ => b) (by simp) (a := x') (b := b + t - t')
      (fun _ _ => ne) (by simpa [eq_sub_iff_add_eq] using Ne.symm same)
    simp only [Finset.mem_singleton, forall_const, eq_sub_iff_add_eq] at next
    rw [pr_law, ← next]
    exact le_of_eq (congrArg₂ _ (by simp [Nat.cast_sub Nat.one_le_two_pow]) (Law.pr_congr _ fun P =>
      ⟨fun ⟨e, h⟩ => ⟨e ▸ h.symm, e⟩, fun ⟨h, e⟩ => ⟨e, e ▸ h.symm⟩⟩))

/-- A tweak added between two uniform permutations is a universal layer. -/
theorem superUniversal_tweakLayer (big : (0 : ℝ) < 2 ^ n - 1) :
    SuperUniversal (1 / (2 ^ n - 1)) (law (tweakLayer (n := n))) := by
  have forward : Universal (1 / (2 ^ n - 1)) (law (tweakLayer (n := n))) := by
    refine universal_one_block (fun t x t' x' ne => ?_) fun t x c => ?_
    · refine (Law.pr_mono _ fun (P : PermPair n) e => P.2.injective e).trans
        ((pr_unif_fst fun P : Perm (Str n) => P x + t = P x' + t').trans_le ?_)
      by_cases same : x = x'
      · exact (Law.pr_eq_zero _ fun P => by simpa [same] using ne).trans_le (one_div_pos.2 big).le
      · exact pr_difference_le big same t t'
    · rw [pr_unif_prod]
      refine Law.ex_le_const _ fun P => (pr_eq_of_unif (law_perm_apply (P x + t)) c).trans_le ?_
      exact one_div_le_one_div_of_le big (by simp)
  -- The inverse layer has the same form.
  have inverse (P : PermPair n) : (fun t => (tweakLayer P t).symm) = tweakLayer (P.2⁻¹, P.1⁻¹) := funext fun t => by
    conv_rhs => rw [tweakLayer, ← addRight_symm_str]
    rfl
  refine ⟨forward, ?_⟩
  rw [law_map, law_congr inverse]
  rwa [← law_equiv ((prodComm _ _).trans ((Equiv.inv _).prodCongr (Equiv.inv _))) tweakLayer] at forward

/-- The `r + 2` permutations that remain when each S-box is multiplied with its two neighbours. -/
def merge (P : Fin (r + 1) → PermPair n) (S : Fin r → Perm (Str n)) : Fin (r + 2) → Perm (Str n) :=
  Fin.cons (P 0).1 (Fin.snoc (fun i => (P i.succ).1 * S i * (P i.castSucc).2) (P (Fin.last r)).2)

theorem network_tweakLayer (P : Fin (r + 1) → PermPair n) (S : Fin r → Perm (Str n)) (t : Str n) :
    network (fun i => tweakLayer (P i)) S t = blockwise (cascadedLRW1 (merge P S) t) := by
  rw [network_regroup (fun i => (P i).2 * Equiv.addRight t) (fun i => (P i).1) fun _ => rfl, cascadedLRW1,
    inOrder.eq_1 (r := r + 1), List.ofFn_succ_last]
  simp only [merge, Fin.cons_succ]
  simp [inOrder, mul_assoc]

/-- They are independent and uniform. -/
theorem ex_merge (φ : (Fin (r + 2) → Perm (Str n)) → ℝ) :
    (((unif (PermPair n)).iid (Fin (r + 1))).ex fun P => ((unif _).iid (Fin r)).ex fun S => φ (merge P S)) = (unif _).ex φ := by
  let ends (first last : Perm (Str n)) : ℝ := (unif (Fin r → Perm (Str n))).ex fun S => φ (Fin.cons first (Fin.snoc S last))
  have absorb (P : Fin (r + 1) → PermPair n) :
      (((unif _).iid (Fin r)).ex fun S => φ (merge P S)) = ends (P 0).1 (P (Fin.last r)).2 := by
    rw [← unif_fun]
    exact ex_unif_equiv (piCongrRight fun i : Fin r => (Equiv.mulLeft (P i.succ).1).trans (Equiv.mulRight (P i.castSucc).2))
      fun S => φ (Fin.cons (P 0).1 (Fin.snoc S (P (Fin.last r)).2))
  rw [Law.ex_congr _ absorb, ← unif_prod_unif, Law.iid, Law.pi_prod, Law.ex_map, Law.ex_prod]
  simp only [Law.ex_pi_apply (fun _ : Fin (r + 1) => unif (Perm (Str n))) _ (ends _)]
  rw [Law.ex_pi_apply (fun _ => unif (Perm (Str n))) _ fun first => (unif _).ex (ends first), unif_fun (Fin (r + 2)), Law.iid,
    Law.pi_finCons, Law.pi_finSnoc]
  refine Law.ex_congr _ fun first => (Law.ex_comm ..).trans ?_
  rw [unif_fun]
  rfl

end TweakableRounds
