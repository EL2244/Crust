import Forrelation.Background.Subcubes

/-!
# Second differences of the mean are Fourier coefficients

So a bound on the level-two sums of the restrictions of `F` is a case of `LevelTwoWithin`, with the mean itself as `Ψ` and
with no error. This lets Section 6 treat Theorem 1.4 and Proposition 5.2 together.
-/

namespace Forrelation
open Finset Function
open Complexity (Restriction)

variable {ι : Type} [Fintype ι]

/-- Renaming the variables does not change the Fourier sums. -/
theorem levelL1_rename {κ : Type} [Fintype κ] (e : ι ≃ κ) (F : (ι → Bool) → ℝ) (k : ℕ) :
    Cube.levelL1 (fun x : κ → Bool => F (x ∘ e)) k = Cube.levelL1 F k := by
  symm
  refine sum_nbij' (map e.toEmbedding) (map e.symm.toEmbedding) (by simp) (by simp) (by simp [Finset.ext_iff])
    (by simp [Finset.ext_iff]) fun S _ => congrArg _ ?_
  refine (ex_unif_equiv (e.symm.arrowCongr (.refl Bool)) _).symm.trans (Law.ex_congr _ fun x => ?_)
  rw [Cube.chi, Cube.chi, prod_map]
  rfl

variable [DecidableEq ι]

theorem difference_coeff (F : (ι → Bool) → ℝ) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    (difference i fun ρ => Cube.coeff (F ∘ ρ.fill) S) = fun ρ : Restriction ι => Cube.coeff (F ∘ ρ.fill) (insert i S) := by
  funext ρ
  have character (x : ι → Bool) (a) : Cube.chi S (update x i a) = Cube.chi S x :=
    Cube.chi_congr fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) ..
  have fill (x a) : ρ.fill (update x i a) = if ρ i = none then Restriction.fill (update ρ i (some a)) x else ρ.fill x := by
    funext j
    by_cases e : j = i <;> cases h : ρ i <;> simp [Restriction.fill, e, h]
  symm
  rw [Cube.coeff, unif_pi, Law.ex_pi_update _ i, ← unif_pi]
  simp only [difference, Cube.coeff, comp, ex_unif_bool, Cube.chi_insert hi, character, fill, update_self, bitSign_true,
    bitSign_false, ← Law.ex_sub, ← Law.ex_div_const]
  split_ifs
  · exact Law.ex_congr _ fun x => by ring
  · simp

/-- Each set of two elements arises from two ordered pairs. -/
theorem sum_ordered_pairs (g : Finset ι → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else g {i, j}) = 2 * ∑ S ∈ univ.powersetCard 2, g S := by
  have term (i j : ι) : (if i = j then 0 else g {i, j}) = ∑ S ∈ univ.powersetCard 2, if {i, j} = S then g S else 0 := by
    by_cases e : i = j <;> simp [e]
  simp only [term, ← Fintype.sum_prod_type', mul_sum]
  refine sum_comm.trans (sum_congr rfl fun S hS => ?_)
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
  have fibre : univ.filter (fun p : ι × ι => ({p.1, p.2} : Finset ι) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨i, j⟩
    simp [← coe_inj, Set.pair_eq_pair_iff]
  rw [← sum_filter, fibre, sum_pair (by simp [ne]), two_mul]

theorem levelTwoWithin_of_levelL1 {F : (ι → Bool) → ℝ} {L : ℝ} (h : ∀ ρ : Restriction ι, Cube.levelL1 (F ∘ ρ.fill) 2 ≤ L) :
    LevelTwoWithin 0 L F := by
  refine ⟨meanOn F, fun ρ => ⟨by simp, ?_⟩⟩
  have mean : meanOn F = fun ρ => Cube.coeff (F ∘ ρ.fill) ∅ := funext fun ρ => (Cube.coeff_empty _).symm
  have second (i j : ι) :
      |difference i (difference j (meanOn F)) ρ| = if i = j then 0 else |Cube.coeff (F ∘ ρ.fill) {i, j}| := by
    split_ifs with e
    · simp [e]
    · rw [mean, difference_coeff F (by simp), difference_coeff F (by simpa using e)]
      rfl
  simp only [second]
  linarith [sum_ordered_pairs fun S => |Cube.coeff (F ∘ ρ.fill) S|, show ∑ S ∈ univ.powersetCard 2, _ ≤ L from h ρ]

end Forrelation
