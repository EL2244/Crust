import AESIndependence.Blocks.Generation
import AESIndependence.Blocks.Numbers
import AESIndependence.Blocks.RandomEven
import AESIndependence.Blocks.RandomLinear
import AESIndependence.Blocks.TwoShears
import AESIndependence.Angles.Families

/-!
# From the affine group to the alternating group

Lemma 8.9: a vector that the affine maps fix, and that the even permutations average to zero, is far from being fixed by
the even permutations of any one block of four or more bits. Those permutations turn the affine shears that read the
block into cubic ones (Step 1), and the cubic shears are at a wide angle to the affine group (Step 2).
-/

noncomputable section
namespace AESIndependence
open Equiv Relation
open Fintype (card)

variable {V X Y Z K : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Field K]

omit [Module (ZMod 2) V] [Fintype V] [DecidableEq V] in
theorem Block.map_linearGroup_le (w : Block V Y) : (linearGroup Y).map w.act ≤ linearGroup V := by
  rintro _ ⟨g, linear, rfl⟩ u v
  simp only [act_apply, map_add, map_sub, mem_linearGroup.1 linear]
  abel

section
variable [Fintype K] [Fintype X] [Fintype Z] {y : Block V K} {w : Block V (X × Z)}

/-- With the state in three blocks `x`, `y` and `z`, the groups of Step 2 contain the cycle `x ⇐ y ← z ← x`. -/
theorem cycle_generates (h : y.IsCompl w) (hK : 16 ≤ card K) (hX : 4 ≤ card X) (hZ : 4 ≤ card Z) {H : Subgroup (Perm V)}
    (first : cubicShears (w.comp .fst) y ≤ H) (second : affineShears y (w.comp .snd) ≤ H)
    (third : (linearGroup (X × Z)).map w.act ≤ H) : alternatingGroup V ≤ H := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have halves : (Block.snd : Block (X × Z) Z).Disjoint .fst := ⟨fun _ => rfl, fun _ => rfl⟩
  have third : linearShears (w.comp .snd) (w.comp .fst) ≤ H := fun g ⟨f, ⟨A, hf⟩, _, e⟩ =>
    third ⟨shear .snd _ (halves.ignores A),
      linearShears_le_linearGroup .snd .fst
        (shear_mem (𝓕 := linearFunctions Z .fst) ⟨A, fun _ => rfl⟩ (halves.ignores A)),
      Equiv.ext fun v => by rw [Block.act_apply, shear_apply, add_sub_cancel_left, e, hf]; rfl⟩
  let e : Fin 3 → V →+ V := ![(w.comp .fst).part, y.part, (w.comp .snd).part]
  have partition : IsPartition e := by
    refine ⟨fun v => ?_, by simp [e, Fin.forall_fin_succ, h.left, h.right, Prod.mk_zero_zero], ?_⟩
    · rw [Fin.sum_univ_three, add_comm (e 0 v), add_assoc]
      exact (congrArg _ ((map_add w.incl _ _).symm.trans (by simp))).trans (h.sum v)
    · exact fun | 0 | 1 | 2 => Block.exists_part_ne_zero _
  have next : ∀ i, Feeds H (e i) (e (i + 1))
    | 0 => feeds_of_le (h.toDisjoint.comp _).symm
      ((linearShears_le_affineShears _ _).trans ((affineShears_le_cubicShears _ _).trans first))
    | 1 => feeds_of_le (h.toDisjoint.comp _) ((linearShears_le_affineShears _ _).trans second)
    | 2 => feeds_of_le ⟨by simp, by simp⟩ third
  have linear : linearGroup V ≤ H := linearGroup_le partition fun i j => by
    obtain rfl | rfl | rfl : j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by revert i j; decide
    exacts [.single (next _), .tail (.single (next _)) (next _), .tail (.tail (.single (next _)) (next _)) (next _)]
  exact alternatingGroup_le (hK.trans (Fintype.card_le_of_injective _ y.incl_injective)) (by omega)
    (affineGroup_le linear (mt y.incl_eq_zero.1 one_ne_zero) (second (addKey_mem_affineShears _ 1)))
    (h.toDisjoint.comp _).symm first

/-- **Lemma 8.9(a), step 2.** -/
theorem cosLE_cubicShears_affineGroup (h : y.IsCompl w) (hK : 16 ≤ card K) (hX : 4 ≤ card X) (hZ : 4 ≤ card Z) :
    CosLE (alternatingGroup V) (cubicShears (w.comp .fst) y) (affineGroup V) √(zeta (card K) (card X) (card Z)) := by
  have lX : (1 : ℝ) < card X := Nat.one_lt_cast.2 (by omega)
  have lZ : (1 : ℝ) < card Z := Nat.one_lt_cast.2 (by omega)
  have both : (card X - 1 : ℝ) < card X * card Z - 1 := by nlinarith
  have three := CosLE.sup
    (cosLE_cubic_affine (h.toDisjoint.comp .fst).symm ⟨by simp, by simp⟩ (h.toDisjoint.comp .snd))
    (spreads_target h.toDisjoint).cosLE (spreads_source h.toDisjoint).cosLE
    ((Real.sqrt_lt' one_pos).2 (by rwa [one_pow, div_lt_one (by linarith)]))
  rw [zeta_eq (Nat.cast_pos.2 Fintype.card_pos) lX lZ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (x := 3 / card K) (by positivity)) (Real.sq_sqrt (div_nonneg (by linarith) (by linarith)))
    (Real.sq_sqrt (div_nonneg (by linarith) (by linarith)))] at three
  have affine : affineShears y (w.comp .snd) ⊔ (linearGroup (X × Z)).map w.act ≤ affineGroup V :=
    sup_le (affineShears_le_affineGroup _ _) (w.map_linearGroup_le.trans linearGroup_le_affineGroup)
  have even := affineGroup_le_alternatingGroup (V := V)
    (by have := Fintype.card_le_of_injective _ y.incl_injective; omega)
  have even' : cubicShears (w.comp .fst) y ≤ alternatingGroup V := shears_le_alternatingGroup hX _ _
  rw [le_antisymm (sup_le even' (affine.trans even)) (cycle_generates h hK hX hZ le_sup_left
    (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right))] at three
  exact three.enlarge le_rfl affine even' even

/-- **Lemma 8.9(a)**, when the block is a field and the rest of the state is cut in two. -/
theorem cosLE_field_affineGroup [DecidableEq K] (h : y.IsCompl w) (hK : 16 ≤ card K) (hX : 4 ≤ card X)
    (hZ : 4 ≤ card Z) : CosLE (alternatingGroup V) ((alternatingGroup K).map y.act) (affineGroup V)
      √(etaSq (card K) (card X) (card Z)) := by
  have size : (16 : ℝ) ≤ card K := by exact_mod_cast hK
  have disjoint := (h.toDisjoint.comp .fst).symm
  have step₁ := (spreads_affineShears_even hK disjoint).cosLE
  have step₂ := (cosLE_cubicShears_affineGroup h hK hX hZ).symm
  refine .symm <| .of_sq_norm_avg_le step₂.left_le (map_alternatingGroup_le _) (Real.sqrt_nonneg _)
    fun ρ f fixed zero => ?_
  have first := step₁.sq_norm_avg_le ρ (fixed.mono (affineShears_le_affineGroup _ _))
  have second := (ρ.sq_norm_avg_anti (cubicShears_le hK disjoint step₁.left_le step₁.right_le) f).trans
    (step₂.sq_norm_avg_le ρ fixed)
  rw [Real.sq_sqrt (div_nonneg zero_le_one (by linarith))] at first
  rw [Real.sq_sqrt (zeta_nonneg (by linarith)), zero, norm_zero] at second
  rw [Real.sq_sqrt (etaSq_nonneg size), etaSq, div_eq_mul_one_div]
  linarith [mul_le_mul_of_nonneg_left second
    (sub_nonneg.2 (div_le_self zero_le_one (by linarith : (1 : ℝ) ≤ card K - 3)))]

end

/-- **Lemma 8.9(a).** The even permutations of a block of at least four bits, beside `l + l'` other bits, are at a wide
angle to the affine group of the state. -/
theorem cosLE_block_affineGroup [Fintype Y] [DecidableEq Y] (y : Block V Y) {l l' : ℕ} (hY : 16 ≤ card Y)
    (hl : 2 ≤ l) (hl' : 2 ≤ l') (size : card V = card Y * 2 ^ (l + l')) :
    CosLE (alternatingGroup V) ((alternatingGroup Y).map y.act) (affineGroup V) √(etaSq (card Y) (2 ^ l) (2 ^ l')) := by
  classical
  let _ := y.module; let _ := y.compl.module
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have bits (n : ℕ) : card (Fin n → ZMod 2) = 2 ^ n := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨K, _, _, ⟨field⟩⟩ := Binary.exists_field Y
  obtain ⟨rest⟩ := Binary.nonempty_equiv (V := y.proj.ker) (W := (Fin l → ZMod 2) × (Fin l' → ZMod 2)) <| by
    rw [Fintype.card_prod, bits, bits, ← pow_add]
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (y.isCompl_compl.card_eq.symm.trans size)
  have same := Fintype.card_congr field.toEquiv
  have cosine := cosLE_field_affineGroup ((y.isCompl_compl.congr rest).symm.congr field).symm (same ▸ hY)
    (bits l ▸ Nat.pow_le_pow_right two_pos hl) (bits l' ▸ Nat.pow_le_pow_right two_pos hl')
  rw [← same, bits, bits, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at cosine
  refine cosine.enlarge ?_ le_rfl (map_alternatingGroup_le _) cosine.right_le
  rintro _ ⟨g, even, rfl⟩
  exact ⟨_, map_alternatingGroup_le (Block.ofEquiv field).act ⟨g, even, rfl⟩, (y.comp_act _ g).symm⟩

end AESIndependence
