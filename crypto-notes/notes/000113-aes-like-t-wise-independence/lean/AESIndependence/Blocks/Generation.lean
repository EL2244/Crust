import AESIndependence.Blocks.Even
import AESIndependence.Blocks.GeneratingAlternating

/-!
# Generating a state of words

Lemma 8.8 when the blocks are the words of a state. The paper passes through the special linear group of the field of
the words. All that it needs from that group are the elementary transvections, and the permutations of the words.
-/

noncomputable section
namespace AESIndependence
open Equiv Relation

variable {W K ι : Type} [AddCommGroup W] [Field K] [DecidableEq ι]

/-- **Lemma 8.8(a)**, for words. -/
theorem linearGroup_le_of_words [Fintype ι] [Module (ZMod 2) W] [Fintype W] [Nontrivial W] {H : Subgroup (Perm (ι → W))}
    (connected : ∀ i j, TransGen (fun i j => i ≠ j ∧ linearShears (.word W i) (.word W j) ≤ H) i j) :
    linearGroup (ι → W) ≤ H := by
  refine linearGroup_le (e := fun i => (Block.word W i).part)
    ⟨fun v => by ext; simp [Pi.single_apply], fun i j h v => by simp [h], fun i => Block.exists_part_ne_zero _⟩
    fun i j => ?_
  exact TransGen.mono (fun _ _ h => feeds_of_le (Block.word_disjoint h.1) h.2) i j (connected i j)

/-- `H` contains the maps that add a multiple of word `j` to word `i`. -/
def AddsMultiples (H : Subgroup (Perm (ι → K))) (i j : ι) : Prop :=
  ∀ c : K, ∃ g ∈ H, ∀ v, g v = v + Pi.single i (c * v j)

variable {H : Subgroup (Perm (ι → K))}

/-- **Lemma 8.8(a)**, over a field. Commutators along a path give an elementary transvection between its ends. -/
theorem AddsMultiples.of_path {i j : ι} (path : TransGen (fun i j => i ≠ j ∧ AddsMultiples H i j) i j) (hij : i ≠ j) :
    AddsMultiples H i j := by
  induction path with
  | single h => exact h.2
  | @tail k j _ last ih =>
    obtain rfl | hik := eq_or_ne i k
    · exact last.2
    intro c
    obtain ⟨⟨g, hg, e⟩, g', hg', e'⟩ := ih hik c, last.2 1
    refine ⟨g * g' * (g' * g)⁻¹, mul_mem (mul_mem hg hg') (inv_mem (mul_mem hg' hg)),
      (g' * g).surjective.forall.2 fun v => ?_⟩
    rw [← Perm.mul_apply, inv_mul_cancel_right]
    simp only [Perm.mul_apply, e, e', Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm,
      Pi.single_eq_of_ne last.1.symm, add_zero, one_mul, mul_add, Pi.single_add]
    abel

variable [Fintype ι] [CharP K 2]

/-- Three additions exchange two words. -/
theorem exists_word_permutation (all : ∀ i j, i ≠ j → AddsMultiples H i j) (σ : Perm ι) :
    ∃ g ∈ H, ∀ v k, g v k = v (σ k) := by
  induction σ using Perm.swap_induction_on with
  | one => exact ⟨1, one_mem _, fun _ _ => rfl⟩
  | swap_mul σ i j hij ih =>
    obtain ⟨⟨g, hg, e⟩, ⟨g', hg', e'⟩, rest, mem, moves⟩ := all i j hij 1, all j i hij.symm 1, ih
    refine ⟨rest * (g * g' * g), mul_mem mem (mul_mem (mul_mem hg hg') hg), fun v k => ?_⟩
    have two (a : K) : a + a = 0 := CharTwo.add_self_eq_zero a
    simp only [Perm.mul_apply, moves, e, e', one_mul, Pi.add_apply, Pi.single_apply, swap_apply_def, ite_eq_right hij,
      ite_eq_right hij.symm, ite_true, add_zero]
    split_ifs with first second
    · exact absurd (first.symm.trans second) hij
    · linear_combination two (v i) + two (v j) + congrArg v first
    · linear_combination two (v j) + congrArg v ‹σ k = j›
    · ring

variable [Fintype K]

/-- With the elementary transvections, one affine transvection group between words gives all the others. -/
theorem affineGroup_le_of_addsMultiples (all : ∀ i j, i ≠ j → AddsMultiples H i j) {i j : ι} (hij : i ≠ j)
    (one : affineShears (.word K i) (.word K j) ≤ H) : affineGroup (ι → K) ≤ H := by
  let _ := ZMod.algebra K 2
  have arc {k l : ι} (hkl : k ≠ l) : k ≠ l ∧ linearShears (.word K k) (.word K l) ≤ H := by
    refine ⟨hkl, fun g ⟨f, ⟨A, hf⟩, _, e⟩ => ?_⟩
    obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Perm ι, σ i = k ∧ σ j = l :=
      ⟨swap (swap i k j) l * swap i k, by simp only [Perm.mul_apply, swap_apply_def]; grind, by simp⟩
    obtain ⟨move, mem, moves⟩ := exists_word_permutation all σ
    have slide : shear _ _ ((Block.word_disjoint hij).ignores A) * move = move * g := by
      ext v p
      simp [moves, e, hf, Pi.single_apply]
    exact (H.mul_mem_cancel_left mem).1 (slide ▸ mul_mem (one (shear_mem (by exact ⟨A, 0, by simp⟩) _)) mem)
  refine affineGroup_le (linearGroup_le_of_words fun k l => ?_) (mt (Block.incl_eq_zero _).1 one_ne_zero)
    (one (addKey_mem_affineShears _ 1))
  obtain rfl | hkl := eq_or_ne k l
  · have : Nontrivial ι := ⟨i, j, hij⟩
    obtain ⟨l, hl⟩ := exists_ne k
    exact .tail (.single (arc hl.symm)) (arc hl)
  · exact .single (arc hkl)

theorem alternatingGroup_le_of_addsMultiples [DecidableEq K] (four : 4 ≤ Fintype.card K)
    (all : ∀ i j, i ≠ j → AddsMultiples H i j) {i j : ι} (hij : i ≠ j) (one : cubicShears (.word K i) (.word K j) ≤ H) :
    alternatingGroup (ι → K) ≤ H := by
  let _ := ZMod.algebra K 2
  have : Nontrivial ι := ⟨i, j, hij⟩
  refine alternatingGroup_le ?_ four
    (affineGroup_le_of_addsMultiples all hij ((affineShears_le_cubicShears _ _).trans one))
    (Block.word_disjoint hij) one
  rw [Fintype.card_fun]
  exact (Nat.pow_le_pow_left four 2).trans (Nat.pow_le_pow_right (by omega) Fintype.one_lt_card)

end AESIndependence
