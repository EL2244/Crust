import SearchToDecision.Cancellation.Bound
import SearchToDecision.Counting.Terms
import SearchToDecision.Counting.Lists

/-!
# The form bounds the moments with an unrepeated column

Let one column of one index in a list vary. As a function of that column, the signed term of the index is an average of the
random variables that define the form, with the other components of the index playing the part of further steps. By
Cauchy–Schwarz, the joint moments of the lists so obtained have a small sum of squares. If the column occurs nowhere else in the
list, then a random monomial map makes it vary in just this way. This is part (c) of the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype ρ] [Fintype ι]

/-- The auxiliary variables as a tuple of steps. -/
def steps (D : Matrix ρ E F) (V : Matrix E ι F) (i : E) : Step F ρ ι := (D.col i, V.row i)

theorem mean_steps (φ : (E → Step F ρ ι) → ℝ) : 𝔼 D, 𝔼 V, φ (steps D V) = 𝔼 w, φ w := by
  rw [← mean_surjective (fun x : Matrix ρ E F × Matrix E ι F => steps x.1 x.2) (fun _ _ => rfl)
    (fun w => ⟨(.of fun r i => (w i).1 r, .of fun i => (w i).2), rfl⟩) φ, ex_unif_pair]

variable [DecidableEq ι]

theorem indexTerm_eq_steps (u : Matrix ρ ι F → ℝ) (ν : Index F E ι) (Y D V) : indexTerm u ν Y D V =
    𝔼 Ξ : Matrix E ρ F, u (Y + ∑ i, rankOne (steps D (V + Ξ * Y) i - columnStep Y (ν i).1 (ν i).2)) := by
  refine Law.ex_congr _ fun Ξ => congrArg (fun R => u (Y + R)) (Matrix.ext fun r c => ?_)
  rw [Matrix.sum_apply, Matrix.mul_apply, sub_add_eq_add_sub]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (congrArg (D r i - ·) (ν.mul_select_apply Y r i)) ?_
  exact congrArg ((V + Ξ * Y) i c - ·) (Pi.single_apply (ν i).1 ((ν i).2 : F)⁻¹ c).symm

variable [DecidableEq E]

variable (F ρ ι) in
/-- The distribution of the sum of the steps in the components other than `i`. -/
def otherSteps (i : E) : Law (Matrix ρ ι F) := law fun w : E → Step F ρ ι => ∑ j ∈ Finset.univ.erase i, rankOne (w j)

omit [DecidableEq ι] in
theorem mean_otherSteps (i : E) (φ : Matrix ρ ι F × Step F ρ ι → ℝ) :
    𝔼 w : E → Step F ρ ι, φ (∑ j ∈ Finset.univ.erase i, rankOne (w j), w i) = ((otherSteps F ρ ι i).prod (unif _)).ex φ := by
  rw [Law.ex_prod, otherSteps, ex_law, unif_pi, Law.ex_pi_update _ i]
  refine Law.ex_congr _ fun w => Law.ex_congr _ fun s => ?_
  rw [Function.update_self, Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]

theorem isotropic_otherSteps [DecidableEq ρ] (i : E) : Isotropic (otherSteps F ρ ι i) := fun S g hS f => by
  obtain ⟨S', inverse⟩ := hS.exists_left_inv
  rw [otherSteps, ex_law, ex_law]
  refine Eq.trans (Law.ex_congr _ fun w => congrArg f ?_) (mean_of_leftInverse
    (fun (w : E → Step F ρ ι) j => (S *ᵥ (w j).1, (w j).2 ᵥ* g.matrix)) (fun w j => (S' *ᵥ (w j).1, (w j).2 ᵥ* g⁻¹.matrix))
    (by simp [inverse]) fun w => f (∑ j ∈ Finset.univ.erase i, rankOne (w j)))
  simp only [Matrix.mul_sum, Matrix.sum_mul, rankOne, mul_vecMulVec, vecMulVec_mul]

variable (α : Fˣ) (u : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F)

/-- A combination of signed terms that differ in one column has a second moment that is at most the value of the form. -/
theorem mean_sq_sum_signedTerm_le (ν : Index F E ι) (i : E) (l : Fˣ) (C : Finset ι) (x : ι → ℝ) :
    𝔼 D, 𝔼 V, (∑ c ∈ C, x c * signedTerm α u (Function.update ν i (c, l)) Y D V) ^ 2 ≤
      ∑ c ∈ C, ∑ c' ∈ C, x c * x c' * entry α (otherSteps F ρ ι i) u l c c' Y := by
  let shift (S : E → Bool) (j : E) : Step F ρ ι := if j = i then 0 else columnStep Y (ν j).1 (ν.rescale α S j).2
  let sample (w : E → Step F ρ ι) := (∑ j ∈ Finset.univ.erase i, rankOne (w j), w i)
  let total (ω) := ∑ c ∈ C, x c * columnDiff α u Y ω c l
  -- The two signs of the component `i` make `columnDiff`, and the other components only shift its sample.
  have term (c D V) : signedTerm α u (Function.update ν i (c, l)) Y D V = 𝔼 S : E → Bool, subsetSign (Function.update S i false) *
      𝔼 Ξ : Matrix E ρ F, columnDiff α u Y (sample (steps D (V + Ξ * Y) - shift S)) c l := by
    rw [signedTerm, unif_pi, Law.ex_pi_update _ i]
    refine Law.ex_congr _ fun S => ?_
    have sign : subsetSign (Function.update S i true) = -subsetSign (Function.update S i false) := by
      simp only [subsetSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      rw [ite_eq_left trivial, ite_eq_right Bool.false_ne_true, neg_one_mul, one_mul]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have value (b : Bool) : indexTerm u (Index.rescale (Function.update ν i (c, l)) α (Function.update S i b)) Y D V =
        𝔼 Ξ : Matrix E ρ F, u (Y + (sample (steps D (V + Ξ * Y) - shift S)).1 +
          rankOne ((sample (steps D (V + Ξ * Y) - shift S)).2 - columnStep Y c (if b then α * l else l))) := by
      rw [indexTerm_eq_steps]
      refine Law.ex_congr _ fun Ξ => congrArg u ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← add_assoc]
      refine congrArg₂ (Y + · + rankOne ·) (Finset.sum_congr rfl fun j hj => ?_) ?_
      · simp [shift, Index.rescale, Finset.ne_of_mem_erase hj]
      · simp [sample, shift, Index.rescale]
    rw [ex_unif_bool, sign, value, value, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
    simp only [columnDiff, Law.ex_div_const, Law.ex_sub]
    ring
  have jensen (D V) : (∑ c ∈ C, x c * signedTerm α u (Function.update ν i (c, l)) Y D V) ^ 2 ≤
      𝔼 S : E → Bool, 𝔼 Ξ : Matrix E ρ F, total (sample (steps D (V + Ξ * Y) - shift S)) ^ 2 := by
    simp only [term, ← Law.ex_const_mul, ← Law.ex_sum, mul_left_comm (x _), ← Finset.mul_sum]
    refine (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun S => (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun Ξ => ?_))
    rw [mul_pow, ← sq_abs, abs_subsetSign, one_pow, one_mul]
  -- The shifts do not change the distribution of the sample.
  refine (Law.ex_mono _ fun D => Law.ex_mono _ (jensen D)).trans ?_
  simp only [Law.ex_comm _ (unif (E → Bool))]
  refine Law.ex_le_const _ fun S => ?_
  simp only [Law.ex_comm _ (unif (Matrix E ρ F))]
  refine Law.ex_le_const _ fun Ξ => le_of_eq ?_
  calc _ = 𝔼 D, 𝔼 V, total (sample (steps D V - shift S)) ^ 2 :=
        Law.ex_congr _ fun D => mean_add_right (Ξ * Y) fun V => total (sample (steps D V - shift S)) ^ 2
    _ = 𝔼 w, total (sample w) ^ 2 :=
        (mean_steps fun w => total (sample (w - shift S)) ^ 2).trans (mean_sub_right _ fun w => total (sample w) ^ 2)
    _ = _ := (mean_otherSteps i fun ω => total ω ^ 2).trans (ex_sq_sum_columnDiff ..)

variable {n : ℕ}

/-- The list `π` with the column and the scalar `x` in the component `i` of the index `j`. -/
def replace (π : Fin n → Index F E ι) (j : Fin n) (i : E) (x : ι × Fˣ) : Fin n → Index F E ι :=
  Function.update π j (Function.update (π j) i x)

variable {u}

theorem sq_sum_jointMoment_le (bounded : ∀ (ν : Index F E ι) D V, |signedTerm α u ν Y D V| ≤ 1)
    (π : Fin n → Index F E ι) (j : Fin n) (i : E) (l : Fˣ) (C : Finset ι) :
    (∑ c ∈ C, jointMoment (signedTerm α u) (replace π j i (c, l)) Y ^ 2) ^ 2 ≤ formNorm α (otherSteps F ρ ι i) u l C Y := by
  let x (c) := jointMoment (signedTerm α u) (replace π j i (c, l)) Y
  let others (D V) := ∏ j' ∈ Finset.univ.erase j, signedTerm α u (π j') Y D V
  have split (c) : x c = 𝔼 D, 𝔼 V, signedTerm α u (Function.update (π j) i (c, l)) Y D V * others D V := by
    refine Law.ex_congr _ fun D => Law.ex_congr _ fun V => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), replace, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j' hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have first : (∑ c ∈ C, x c ^ 2) ^ 2 ≤ ∑ c ∈ C, ∑ c' ∈ C, x c * x c' * entry α (otherSteps F ρ ι i) u l c c' Y := by
    have pairing : ∑ c ∈ C, x c ^ 2 =
        𝔼 D, 𝔼 V, (∑ c ∈ C, x c * signedTerm α u (Function.update (π j) i (c, l)) Y D V) * others D V := by
      simp only [Finset.sum_mul, Law.ex_sum, mul_assoc, Law.ex_const_mul, ← split, sq]
    grw [pairing, Law.ex_sq_le, ← mean_sq_sum_signedTerm_le α u Y (π j) i l C x]
    refine Law.ex_mono _ fun D => sq_ex_mul_bounded_le _ _ fun V => (Finset.abs_prod _ _).trans_le ?_
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => bounded ..
  have second := Finset.sum_mul_sq_le_sq_mul_sq (C ×ˢ C) (fun p => x p.1 * x p.2)
    fun p => entry α (otherSteps F ρ ι i) u l p.1 p.2 Y
  simp only [Finset.sum_product, mul_pow] at second
  rw [← Finset.sum_mul_sum, ← sq] at second
  rcases le_or_gt ((∑ c ∈ C, x c ^ 2) ^ 2) 0 with zero | pos
  · exact zero.trans (formNorm_nonneg ..)
  · exact le_of_mul_le_mul_left (by grw [formNorm, ← second, ← first, ← sq]) pos

/-- On the equivalence class of a code at which the form is small, a moment with an unrepeated column is small on average. -/
theorem sym_sq_jointMoment_le [Complexity.Bits F] [DecidableEq ρ] {M : Machine F} {B : Finset ι} {s K : ℝ}
    (family : M.Family (signedTerm α u : Index F E ι → _) B s) (hK : 0 ≤ K)
    (small : ∀ (i : E) l, formNorm α (otherSteps F ρ ι i) u l Bᶜ Y ≤ K ^ 2) {π : Fin n → Index F E ι} (valid : ∀ j, (π j).Valid B)
    (unrepeated : HasUnrepeated π) :
    (B ∪ listColumns π)ᶜ.card * sym B (fun Z => jointMoment (signedTerm α u) π Z ^ 2) Y ≤ card F * K := by
  classical
  obtain ⟨j, i, alone⟩ := unrepeated
  let f (π : Fin n → Index F E ι) := jointMoment (signedTerm α u) π Y ^ 2
  let image (g : MonomialMap F ι) (c : ι) : ι × Fˣ := (g.perm c, g.scalar c * (π j i).2)
  -- Exchanging the unrepeated column with an unused one does not change the mean.
  have exchange (c) (hc : c ∈ (B ∪ listColumns π)ᶜ) : sym B (fun Z => jointMoment (signedTerm α u) π Z ^ 2) Y =
      𝔼 g : MonomialMap.fixing F B, f (replace (g.1 • π) j i (image g c)) := by
    simp only [Finset.mem_compl, Finset.mem_union, mem_listColumns, not_or, not_exists] at hc
    have fixes : (⟨Equiv.swap (π j i).1 c, fun _ => 1⟩ : MonomialMap F ι) ∈ MonomialMap.fixing F B := fun b hb =>
      ⟨Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hb ((valid j).unmarked i)) (ne_of_mem_of_not_mem hb hc.1), rfl⟩
    rw [sym, ← mean_mul_right (⟨_, fixes⟩ : MonomialMap.fixing F B)]
    refine Law.ex_congr _ fun g => ?_
    rw [family.jointMoment_monomial (Subtype.prop _)]
    refine congrArg f (funext fun j' => funext fun i' => ?_)
    have stays (ne : (π j' i').1 ≠ (π j i).1) : Equiv.swap (π j i).1 c (π j' i').1 = (π j' i').1 :=
      Equiv.swap_apply_of_ne_of_ne ne (ne_of_mem_of_not_mem ((π j').mem_columns i') (hc.2 j'))
    rcases ne_or_eq j' j with jj | rfl
    · simp [replace, jj, stays (ne_of_mem_of_not_mem ((π j').mem_columns i') (alone j' jj))]
    rcases ne_or_eq i' i with ii | rfl
    · simp [replace, ii, stays ((valid j').distinct.ne ii)]
    · simp [replace, image]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl exchange, ← Law.ex_sum]
  refine Law.ex_le_const _ fun g => ?_
  generalize g.1 • π = π'
  calc ∑ c ∈ (B ∪ listColumns π)ᶜ, f (replace π' j i (image g c))
      = ∑ x ∈ (B ∪ listColumns π)ᶜ.image (image g), f (replace π' j i x) :=
        (Finset.sum_image (f := fun x => f (replace π' j i x))
          fun _ _ _ _ same => g.1.perm.injective (congrArg Prod.fst same)).symm
    _ ≤ ∑ x ∈ Bᶜ ×ˢ Finset.univ, f (replace π' j i x) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun c hc => ?_) fun _ _ _ => sq_nonneg _
        refine Finset.mem_product.2 ⟨Finset.mem_compl.2 fun (h : g.1.perm c ∈ B) => ?_, Finset.mem_univ _⟩
        rw [g.1.perm.injective (g.2 _ h).1] at h
        exact Finset.mem_compl.1 hc (Finset.mem_union_left _ h)
    _ ≤ ∑ _l : Fˣ, K := (Finset.sum_product_right ..).trans_le (Finset.sum_le_sum fun l _ =>
        le_of_pow_le_pow_left₀ two_ne_zero hK ((sq_sum_jointMoment_le α Y (family.abs_le · Y) π' j i l Bᶜ).trans (small i l)))
    _ ≤ _ := by grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_units_lt F]

end SearchToDecision.Cancellation
