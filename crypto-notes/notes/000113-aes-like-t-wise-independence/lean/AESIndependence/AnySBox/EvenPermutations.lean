import AESIndependence.AnySBox.LinearMaps
import AESIndependence.Blocks
import AESIndependence.Rounds.Layers

/-!
# From the linear maps of the column to its even permutations

This is the second rung of the climb inside a column. A vector that the even permutations of the words fix is fixed by
the translations, and so by Lemma 8.9 it has little weight among the vectors that the linear group of the column fixes.
-/

noncomputable section
namespace AESIndependence
open Equiv AnySBox

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {a : ℕ} {M : (Fin a → F) ≃+ (Fin a → F)}

/-- The cosine between the even permutations of the words before the matrix and those after it is at most `μ`. -/
def MatrixCosLE (M : (Fin a → F) ≃+ (Fin a → F)) (μ : ℝ) : Prop :=
  CosLE (alternatingGroup (Fin a → F)) (each (Fin a) (alternatingGroup F))
    (after (M.toEquiv : Perm (Fin a → F)) (each (Fin a) (alternatingGroup F))) μ

namespace AnySBox

theorem translations_le_words [Module (ZMod 2) F] (hq : 4 ≤ Fintype.card F) :
    translations (Fin a → F) ≤ each (Fin a) (alternatingGroup F) :=
  each_translations.ge.trans (each_mono (translations_le_alternatingGroup hq))

theorem words_le_column : each (Fin a) (alternatingGroup F) ≤ alternatingGroup (Fin a → F) := by
  rw [each_eq_iSup]
  exact iSup_le fun i => map_alternatingGroup_le _

theorem after_alternatingGroup (g : Perm (Fin a → F)) :
    after g (alternatingGroup (Fin a → F)) = alternatingGroup (Fin a → F) :=
  Subgroup.ext fun x => (normalizes_alternating g x).symm

variable [CharP F 2] {Q l : ℕ}

/-- Inequality (11.4), for words with at least `Q` values, when the other words of a column have at least `2 l` bits. -/
theorem cos_words_linearGroup (hQ : 16 ≤ Q) (hq : Q ≤ Fintype.card F) (hl : 2 ≤ l)
    (others : 2 ^ (l + l) ≤ Fintype.card F ^ (a - 1)) :
    CosLE (alternatingGroup (Fin a → F)) (each (Fin a) (alternatingGroup F)) (linearGroup (Fin a → F))
      √(etaSq Q (2 ^ l) (2 ^ l)) := by
  let _ := ZMod.algebra F 2
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card F = 2 ^ b := ⟨_, Binary.card_eq⟩
  rw [hb, ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at others
  obtain _ | a := a
  · simp at others; omega
  obtain ⟨l', hl', bits⟩ : ∃ l', l ≤ l' ∧ l + l' = b * a := ⟨b * a - l, by simp at others; omega⟩
  have affine := cosLE_block_affineGroup (.word F (0 : Fin (a + 1))) (hQ.trans hq) hl (hl.trans hl')
    (by rw [Fintype.card_fun, Fintype.card_fin, bits, pow_mul, ← hb, pow_succ'])
  replace affine := affine.mono <| Real.sqrt_le_sqrt <| etaSq_anti (q := Q) (l := 2 ^ l) (l' := 2 ^ l)
    (by exact_mod_cast hQ) (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hl))
    (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hl)) (Nat.cast_le.2 hq) le_rfl
    (pow_le_pow_right₀ one_le_two hl')
  refine .of_sq_norm_avg_le words_le_column (linearGroup_le_affineGroup.trans affine.right_le) affine.nonneg
    fun ρ f hf h0 => ?_
  have small := affine.sq_norm_avg_le ρ (f := f) (by
    rw [Block.word_act]
    rintro _ ⟨g, hg, rfl⟩
    exact hf _ (onPart_mem_each hg _))
  rw [affineGroup, ρ.avg_sup linearGroup_normalizes, ρ.avg_comm linearGroup_normalizes,
    (hf.mono (translations_le_words (by omega))).avg_eq, h0, norm_zero] at small
  linarith

/-- **Lemma 11.4.** A cosine `c` in the linear group gives the cosine `c + (1 - c) η²` in the alternating group. Here a
word has at least `Q` values, and `k` other words hold two blocks of `l` bits. -/
theorem LinearCosLE.climb {c μ η q L : ℝ} {k : ℕ} (h : LinearCosLE M c) (hq : Q ≤ Fintype.card F) (ha : k + 1 ≤ a)
    (hη : etaSq q L L ≤ η) (sizes : q = Q ∧ L = 2 ^ l ∧ 16 ≤ Q ∧ 2 ≤ l ∧ 2 ^ (l + l) ≤ Q ^ k := by norm_num)
    (c1 : c ≤ 1 := by norm_num) (hμ : c + (1 - c) * η ≤ μ := by norm_num) : MatrixCosLE M μ := by
  obtain ⟨rfl, rfl, hQ, hl, others⟩ := sizes
  let _ := ZMod.algebra F 2
  have before := cos_words_linearGroup (a := a) hQ hq hl
    (others.trans ((Nat.pow_le_pow_left hq k).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))))
  have behind : CosLE (after _ _) (after _ _) (after _ _) _ := before.comap (MulAut.conj (M.toEquiv : Perm (Fin a → F)))
  rw [after_alternatingGroup, after_linearGroup] at behind
  have even : wordwise (Fin a) F ≤ each (Fin a) (alternatingGroup F) :=
    each_mono (linearGroup_le_affineGroup.trans (affineGroup_le_alternatingGroup (by omega)))
  refine (CosLE.climb h c1 even (fun _ h => mem_after.2 (even h)) before behind).mono ?_
  rw [Real.sq_sqrt (etaSq_nonneg (by exact_mod_cast hQ))]
  linarith [mul_le_mul_of_nonneg_left hη (sub_nonneg.2 c1)]

end AnySBox

/-- The even permutations of the words before and after the matrix generate those of the column, even for words of three
bits. The paper `t-wise-independence-linear-rounds` uses this. -/
theorem words_generate_column [CharP F 2] (ha : 2 ≤ a) (hq : 8 ≤ Fintype.card F) (hM : InvertibleBlocks M) :
    each (Fin a) (alternatingGroup F) ⊔ after (M.toEquiv : Perm (Fin a → F)) (each (Fin a) (alternatingGroup F)) =
      alternatingGroup (Fin a → F) := by
  let _ := ZMod.algebra F 2
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.2 ha
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin a)
  refine le_antisymm (sup_le words_le_column fun _ h => (after_alternatingGroup M.toEquiv).le (words_le_column h)) ?_
  set H := each (Fin a) (alternatingGroup F) ⊔ after (M.toEquiv : Perm (Fin a → F)) (each (Fin a) (alternatingGroup F))
  -- They generate the linear maps, by Lemma 11.3 for a subspace of one bit.
  have even : wordwise (Fin a) F ≤ each (Fin a) (alternatingGroup F) :=
    each_mono (linearGroup_le_affineGroup.trans (affineGroup_le_alternatingGroup hq))
  have eight : (8 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  obtain ⟨B, inside, covers⟩ := exists_covers (n := 2) (ω₁ := 1 / 3) (ω₂ := 4 / 7) (ω₃ := 1 / 7) hM (pow_one 2).symm
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have adds (I : Set (Fin a)) : adding (across F I) ≤ H :=
    ((covers I).le_sup (by norm_num)).trans (sup_le_sup even (inside.trans fun _ h => mem_after.2 (even h)))
  have linear : linearGroup (Fin a → F) ≤ H := (linearGroup_le_across i).trans (sup_le (adds _) (adds _))
  -- An even permutation of word `j` that is not affine bends the addition of one of its bits to word `i`.
  obtain ⟨σ, hσ, v, w, bent⟩ : ∃ σ ∈ alternatingGroup F, ∃ v w, σ (v + w) + σ 0 ≠ σ v + σ w := by
    have fresh (s : List F) (h : s.length < 8) : ∃ z, z ∉ s := by
      simpa using Finset.exists_mem_notMem_of_card_lt_card (t := .univ) (s.toFinset_card_le.trans_lt (h.trans_le hq))
    obtain ⟨w, hw⟩ := fresh [0, -1] (by simp)
    obtain ⟨z, hz⟩ := fresh [0, 1, w, 1 + w] (by simp)
    obtain ⟨σ, hσ, agrees⟩ := alternatingGroup.exists_eqOn (swap (1 + w) z) (s := [0, 1, w, 1 + w].toFinset)
      ((Nat.add_le_add_right (List.toFinset_card_le _) 2).trans (by simp; omega))
    refine ⟨σ, hσ, 1, w, ?_⟩
    rw [agrees _ (by simp), agrees _ (by simp), agrees _ (by simp), agrees _ (by simp)]
    simp only [swap_apply_def]
    grind
  obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (sub_ne_zero.2 bent)
  obtain ⟨τ, hτ, value⟩ := flips_linearGroup (u := (Pi.single i 1 : Fin a → F))
    (φ := α.comp ((Block.word F j).proj.toZModLinearMap 2)) (by simp [hij.symm])
  have mem : onPart j σ ∈ H := Subgroup.mem_sup_left (onPart_mem_each hσ j)
  refine alternatingGroup_le_of_not_affine (u := Pi.single i 1) (f := fun x => α (σ (x j))) ?_
    (sup_le ((translations_le_words (by omega)).trans le_sup_left) linear) (fun h => by simpa using congrFun h i)
    ⟨(onPart j σ)⁻¹ * (τ * onPart j σ), mul_mem (inv_mem mem) (mul_mem (linear hτ) mem), fun x => ?_⟩
    ⟨fun _ => v, fun _ => w, fun (h : α (σ (v + w)) + α (σ 0) = α (σ v) + α (σ w)) => by simp [h] at hα⟩
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact le_trans (by norm_num) ((Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right Fintype.card_pos ha))
  · rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
    funext k
    by_cases hk : k = j <;> simp [value, onPart_apply, hk, hij.symm]

end AESIndependence
