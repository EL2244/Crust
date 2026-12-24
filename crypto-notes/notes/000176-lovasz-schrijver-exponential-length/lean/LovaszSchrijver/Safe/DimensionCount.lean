import LovaszSchrijver.Safe.Selectors
import Shared.Probability.Fourier.Degree
import Shared.LinearAlgebra.Orthonormal

/-!
# Terms that can cancel: count dimensions (Lemma 5.4)

Fix a set `W` of functions of `σ` before the selector `κ`. The claim is that the whole span of the products of `W` with
unsafe terms is nearly level. We state it in the dual form: there is a correction `φ`, close to 1, under which every such
product is *exactly* level. No coefficient can magnify an error that is exactly zero.

Let `χ` be the parity of all the selected bits. An unsafe term times the pseudo-density has only characters of high
degree, so after multiplication by `χ` all its characters miss many edges. There are far fewer such characters than there
are selectors, so their products with `W` span a space to which a typical `χ` is nearly orthogonal. If `Π` is the
projection onto that space, then `φ = 1 - χ · Πχ`.
-/

noncomputable section

namespace LSLowerBound
open Finset Cube Matrix

/-- A space of dimension `#F` is worth only `#F` guesses: the squared lengths of the projections of all the characters
onto it add up to at most `#F`. -/
theorem exists_projections {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset ((ι → Bool) → ℝ)) :
    ∃ proj : Finset ι → (ι → Bool) → ℝ,
      (∀ S, ∀ f ∈ F, ((unif (ι → Bool)).ex fun σ => (chi S σ - proj S σ) * f σ) = 0) ∧
      ∑ S, ((unif (ι → Bool)).ex fun σ => proj S σ ^ 2) ≤ #F := by
  let V := Submodule.span ℝ (Set.range fun f : F => coeff f.1)
  obtain ⟨B, isometry, range⟩ := exists_isometry_range_eq V (Fintype.card_fin _)
  refine ⟨fun S σ => ∑ T, (B * Bᴴ) S T * chi T σ, fun S f hf => ?_, ?_⟩
  · obtain ⟨c, hc⟩ : coeff f ∈ LinearMap.range B.mulVecLin := range.ge (Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩)
    have fixed : (B * Bᴴ) *ᵥ coeff f = coeff f := by
      rw [← hc, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, isometry, Matrix.mul_one]
    rw [← plancherel]
    simp only [Cube.coeff_sub, coeff_sum_mul_chi, coeff_chi, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
    exact sub_eq_zero.2 (congrFun fixed S).symm
  · calc _ = trace (B * Bᴴ * (B * Bᴴ)ᴴ) := by
          simp only [← parseval, coeff_sum_mul_chi]
          generalize B * Bᴴ = Q
          simp [trace, Matrix.mul_apply, sq]
      _ = Module.finrank ℝ V := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, isometry,
            Matrix.one_mul, trace_mul_comm, isometry, trace_one, Fintype.card_fin]
      _ ≤ #F := Nat.cast_le.2 ((finrank_range_le_card _).trans_eq (Fintype.card_coe F))

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] {D l r : ℕ} {N : ℝ}

/-- The coordinates that a partial selector picks. -/
def picked (p : E → Option K) : Finset (E × K) := {i | p i.1 = some i.2}

omit [DecidableEq E] in
@[simp] theorem mem_picked {p : E → Option K} {i : E × K} : i ∈ picked p ↔ p i.1 = some i.2 := by simp [picked]

/-- The selected coordinates. -/
abbrev selected (κ : E → K) : Finset (E × K) := picked fun e => some (κ e)

/-- The partial selectors that miss at least `r` edges. -/
def missing (E K : Type) [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] (r : ℕ) : Finset (E → Option K) :=
  {p | r ≤ #{e | p e = none}}

/-- They are much fewer than the selectors. -/
theorem card_missing_le [Nonempty K] :
    #(missing E K r) * Fintype.card K ^ r ≤ 2 ^ Fintype.card E * Fintype.card K ^ Fintype.card E :=
  calc _ = ∑ _p ∈ missing E K r, Fintype.card K ^ r := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ missing E K r, ∏ e, if p e = none then Fintype.card K else 1 := sum_le_sum fun p hp => by
        rw [← prod_filter, prod_const]
        exact Nat.pow_le_pow_right Fintype.card_pos (mem_filter.1 hp).2
    _ ≤ ∑ p : E → Option K, ∏ e, if p e = none then Fintype.card K else 1 := sum_le_sum_of_subset (subset_univ _)
    _ = ∏ _e : E, ∑ o : Option K, if o = none then Fintype.card K else 1 := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by simp [Fintype.sum_option, ← mul_pow, two_mul]

/-- Multiply an unsafe term by the pseudo-density and by the parity of all the selected bits. Then each of its characters
misses many edges, apart from a few coordinates of the term itself. -/
theorem characters_miss_edges (P : PseudoDensity E D N) (κ : E → K) (s : E → Bool) (hD : l + r ≤ D) {U A : Finset (E × K)}
    {g : (E × K → Bool) → ℝ} (hU : #U ≤ l) (dep : DependsOn g U) (zero : ∀ σ, (P.select κ s).Safe U σ → g σ = 0)
    (occurs : coeff (fun σ => chi (selected κ) σ * (P.ν (decode κ s σ) * g σ)) A ≠ 0) :
    ∃ p ∈ missing E K r, ∃ B ∈ narrow (E × K) l, picked p ∪ B = A := by
  rw [coeff_chi_mul] at occurs
  have inside : symmDiff (selected κ) A ⊆ selected κ ∪ U := by
    have : DependsOn (fun σ => P.ν (decode κ s σ)) (selected κ) := fun σ τ same =>
      congrArg P.ν (funext fun e => by rw [decode, decode, same _ (mem_picked.2 rfl)])
    by_contra h
    exact occurs (coeff_eq_zero_of_dependsOn (dependsOn_union this dep (· * ·)) h)
  replace inside (i) (hi : i ∈ A) (ne : κ i.1 ≠ i.2) : i ∈ U := by simpa [symmDiff_def, hi, ne] using @inside i
  let p : E → Option K := fun e => if (e, κ e) ∈ A then some (κ e) else none
  refine ⟨p, mem_filter.2 ⟨mem_univ _, ?_⟩, A ∩ U, mem_narrow.2 ((card_le_card inter_subset_right).trans hU), ?_⟩
  · -- Otherwise the coefficient is the pseudo-expectation of a local function that vanishes on the safe assignments.
    by_contra! few
    have small : U ∪ symmDiff (selected κ) A ⊆ U ∪ image (fun e => (e, κ e)) {e | p e = none} := by
      rintro ⟨e, c⟩
      have := inside (e, c)
      simp [symmDiff_def, p]
      grind
    have := (P.select κ s).pE_eq_zero
      ((card_le_card small).trans ((card_union_le _ _).trans ((Nat.add_le_add hU (card_image_le.trans few.le)).trans hD)))
      (dependsOn_union dep (fun _ _ => chi_congr) (· * ·)) fun σ safe => by
        rw [zero σ ((P.select κ s).safe_mono subset_union_left safe), zero_mul]
    exact occurs ((Law.ex_congr _ fun σ => mul_assoc ..).trans this)
  · ext ⟨e, c⟩
    have := inside (e, c)
    simp [p]
    grind

/-- **The dimension count.** For every selector there is a correction `φ κ` under which all of `W` keeps the unsafe terms
level, and for a random selector the correction is close to 1. -/
theorem exists_correction [Nonempty K] (P : PseudoDensity E D N) (W : Finset ((E × K → Bool) → ℝ)) (hD : l + r ≤ D) :
    ∃ φ : (E → K) → (E × K → Bool) → ℝ, (∀ κ s, ∀ f ∈ W, (P.select κ s).Level l fun σ => φ κ σ * f σ) ∧
      ((unif (E → K)).ex fun κ => (unif (E × K → Bool)).ex fun σ => (φ κ σ - 1) ^ 2) ≤
        2 ^ Fintype.card E * #(narrow (E × K) l) * #W / Fintype.card K ^ r := by
  classical
  let characters := image₂ (fun p B => picked p ∪ B) (missing E K r) (narrow (E × K) l)
  obtain ⟨proj, orthogonal, short⟩ := exists_projections (image₂ (fun A f σ => f σ * chi A σ) characters W)
  refine ⟨fun κ σ => 1 - chi (selected κ) σ * proj (selected κ) σ, fun κ s f hf U g hU dep zero => ?_, ?_⟩
  · trans (unif (E × K → Bool)).ex fun σ =>
      chi (selected κ) σ * (P.ν (decode κ s σ) * g σ) * ((chi (selected κ) σ - proj (selected κ) σ) * f σ)
    · exact Law.ex_congr _ fun σ => by
        simp only [PseudoDensity.select]
        linear_combination -(P.ν (decode κ s σ) * g σ * f σ) * chi_mul_self (selected κ) σ
    rw [← plancherel]
    refine sum_eq_zero fun A _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun occurs => ?_)
    have hA : A ∈ characters := mem_image₂.2 (characters_miss_edges P κ s hD hU dep zero occurs)
    exact (Law.ex_congr _ fun σ => mul_assoc ..).trans (orthogonal (selected κ) _ (mem_image₂_of_mem hA hf))
  · have distinct : Function.Injective (selected : (E → K) → _) := fun κ κ' same => funext fun e => by
      simpa using congrArg ((e, κ' e) ∈ ·) same
    have total : ∑ κ : E → K, ((unif (E × K → Bool)).ex fun σ => proj (selected κ) σ ^ 2) ≤
        #(missing E K r) * #(narrow (E × K) l) * #W := by
      rw [← sum_image (f := fun S => (unif (E × K → Bool)).ex fun σ => proj S σ ^ 2) distinct.injOn]
      refine (sum_le_univ_sum_of_nonneg fun S => Law.ex_nonneg _ _ fun σ => sq_nonneg _).trans (short.trans ?_)
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
      exact (card_image₂_le ..).trans (Nat.mul_le_mul_right _ (card_image₂_le ..))
    have few : (#(missing E K r) * Fintype.card K ^ r : ℝ) ≤ 2 ^ Fintype.card E * Fintype.card K ^ Fintype.card E := by
      exact_mod_cast card_missing_le (E := E) (K := K) (r := r)
    have : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
    simp only [sub_sub_cancel_left, neg_sq, mul_pow, chi_sq, one_mul]
    rw [ex_unif (E → K), Fintype.card_fun, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (#(missing E K r) * #(narrow (E × K) l) * #W * Fintype.card K ^ r : ℝ) := by gcongr
      _ = (#(missing E K r) * Fintype.card K ^ r) * (#(narrow (E × K) l) * #W) := by ring
      _ ≤ (2 ^ Fintype.card E * Fintype.card K ^ Fintype.card E) * (#(narrow (E × K) l) * #W) := by gcongr ?_ * _
      _ = _ := by ring

end LSLowerBound
