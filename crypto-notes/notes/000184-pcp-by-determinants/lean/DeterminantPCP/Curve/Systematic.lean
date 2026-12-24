import DeterminantPCP.Curve.SquareCode
import DeterminantPCP.Curve.Words
import Shared.Algebra.Fields.Basic
import Shared.Complexity.PolyTime.Search.Field
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# From the values to the vectors

The last step of the algorithm of Proposition A.1. Given the values of the reciprocals at all points, we write down the words
that span the code, and Gaussian elimination brings it into systematic form.
-/

noncomputable section

namespace DeterminantPCP.Curve

open Complexity PowerSeries Finset

instance ComputedExtension.algebraConst {F α : Type} [Field F] [Coded F] {e : α → Tree} {m : α → ℕ}
    (E : ComputedExtension e (fun _ => F) m) (a : α) : Algebra F (E.L a) := E.algebra a

section Columns

variable {E k J P : Type} [Field E] [Field k] [Fintype J] (ι : E →+* k) {W : J → P → E} {I : Finset P}

omit [Fintype J] in
/-- If the columns at `I` span all columns, then a word is determined by its symbols at `I`, also over a larger field. -/
theorem eq_zero_of_columns (spanning : ∀ p, (fun j => W j p) ∈ Submodule.span E ((fun p j => W j p) '' I)) {c : P → k}
    (mem : c ∈ Submodule.span k (Set.range fun j p => ι (W j p))) (zero : ∀ p ∈ I, c p = 0) : c = 0 := by
  funext p
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' E).1 (spanning p)
  suffices c p = ∑ i ∈ I, ι (a i) * c i by rw [this]; exact sum_eq_zero fun i hi => by rw [zero i hi, mul_zero]
  clear zero
  induction mem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    simpa [Finset.sum_apply] using congrArg ι (congrFun ha j).symm
  | zero => simp
  | add _ _ _ _ h h' => simp [h, h', mul_add, sum_add_distrib]
  | smul b _ _ h => simp [h, mul_sum, mul_left_comm]

/-- If the columns at `I` are independent, then some word has any given symbols there. -/
theorem exists_word_of_columns (independent : LinearIndepOn E (fun p j => W j p) I) (target : P → E) :
    ∃ w ∈ Submodule.span E (Set.range W), ∀ p, p ∈ I → w p = target p := by
  let A : Matrix I J E := .of fun p j => W j p
  have onto : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((LinearIndependent.rank_matrix (M := A) independent).trans (by simp))
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.1 onto fun p => target p
  refine ⟨_, (Submodule.mem_span_range_iff_exists_fun E).2 ⟨c, rfl⟩, fun p hp => ?_⟩
  simpa [A, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using congrFun hc ⟨p, hp⟩

end Columns

/-- The small field is embedded in a computed extension in polynomial time. -/
theorem ptime_algebraMap {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {m : α → ℕ}
    (E : ComputedExtension e K m) (hK : PField e K) (hm : PTime e m) :
    PTime (Complexity.ext e K) fun q => algebraMap (K q.1) (E.L q.1) q.2 := by
  have ⟨_, _, _, _⟩ := hK
  have one : PTime e fun a => E.coordinates a 1 := (E.ptime_iff (φ := id)).1 E.pfield.mul.one
  refine E.ptime_iff.2 <| PTime.congr (f := fun (q : Σ a, K a) i => q.2 * E.coordinates q.1 1 i) (by polytime) fun q => ?_
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  rfl

variable {k : Type} [Field k] {ℓ n : ℕ}

/-- The values of `1` and of the reciprocals of the given series. -/
def values {R : Type} (series : R → k⟦X⟧) (z : Option R) (σ : Point k ℓ n) : k :=
  z.elim 1 fun z => constantCoeff (Ring.inverse (σ • series z))

/-- **The code is spanned by the words of `1`, `1 / v` and `1 / (v w)`.** -/
theorem code_eq_span {R : Type} {series : R → k⟦X⟧} (onto : ∀ v, v ∈ torsion k ℓ n ↔ ∃ z, series z = v) :
    code k ℓ n = .span k (Set.range fun j : Option R × Option R => values series j.1 * values series j.2) := by
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
  · rintro _ ⟨f, hf, rfl⟩
    let U := Submodule.span k (Set.range (values (ℓ := ℓ) (n := n) series))
    have power {m f} (hf : IsForm (ℓ - 1) m f) : word k ℓ n f ∈ U ^ m := by
      induction hf with
      | @const m c _ =>
        convert (U ^ m).smul_mem (constantCoeff c) (Submodule.pow_mem_pow U (Submodule.subset_span ⟨none, rfl⟩) m)
        funext σ
        simp [word_apply, values]
      | add _ _ h h' => exact (map_add (word k ℓ n) _ _).symm ▸ add_mem h h'
      | @var_mul m f v _ h =>
        obtain ⟨z, hz⟩ := (onto v).1 v.2
        rw [pow_succ']
        convert Submodule.mul_mem_mul (M := U) (Submodule.subset_span ⟨some z, rfl⟩) h
        funext σ
        simp [word_apply, values, hz, σ.smul_eq v.2, reciprocal]
    have square := power hf
    rw [pow_two, Submodule.span_mul_span] at square
    refine Submodule.span_mono ?_ square
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨(a, b), rfl⟩
  · have form (z : Option R) : ∃ f, IsForm (ℓ - 1) 1 f ∧ word k ℓ n f = values series z := by
      cases z with
      | none => exact ⟨_, .const .one, funext fun σ => by simp [word_apply, values]⟩
      | some z =>
        obtain ⟨f, hf, value⟩ := exists_form_inverse ((onto _).2 ⟨z, rfl⟩)
        exact ⟨f, hf, funext fun σ => congrArg constantCoeff (value σ)⟩
    obtain ⟨⟨f, hf, eq⟩, g, hg, eq'⟩ := form j.1, form j.2
    exact ⟨_, hf.mul hg, by rw [← eq, ← eq']; exact funext fun σ => by simp [word_apply]⟩

variable [CharP k 2] [IsAlgClosed k] [Admissible ℓ]

/-- The columns of a systematic matrix whose rows are words of the code are vectors as in Lemma 6.2. -/
theorem isSquareCode_of_rows {F P : Type} [Field F] [Algebra F k] [Fintype P] [Nonempty P] {s : ℕ} (point : P ≃ Point k ℓ n)
    {u : P → Fin s → F} (rows : ∀ i, (fun σ => algebraMap F k (u (point.symm σ) i)) ∈ code k ℓ n)
    (basis : ∀ i, ∃ p, u p = Pi.single i 1) : IsSquareCode u (4 / (ℓ - 1)) := by
  classical
  have := ell_bounds ℓ
  choose f hf hu using rows
  refine ⟨basis, fun Q ⟨p₀, nonzero⟩ => ?_⟩
  obtain ⟨Λ, hΛ⟩ := (exists_quadraticForm_iff Q).1 ⟨Q, rfl⟩
  let g (y : torsion k ℓ n → k⟦X⟧) := ∑ i, ∑ i', algebraMap F k (Λ i i') • (f i y * f i' y)
  have weight : IsForm (ℓ - 1) 4 g := .sum _ fun i => .sum _ fun i' => (IsForm.mul (hf i) (hf i')).smul _
  have value (σ : Point k ℓ n) :
      constantCoeff (g (reciprocal k ℓ n ∘ σ.val)) = algebraMap F k (Q (u (point.symm σ))) := by
    simp only [g, hΛ, smul_eq_C_mul, map_sum, map_mul, constantCoeff_C, ← word_apply, hu]
  have few := (areBranches k ℓ n).zeros_le weight
    (fun zero => nonzero <| (algebraMap F k).injective <| by
      rw [← point.symm_apply_apply p₀, ← value, (conjugate_eq_zero _ ⟨4, weight⟩).2 zero, map_zero, map_zero])
    (fun σ => if Q (u (point.symm σ)) = 0 then 1 else 0) fun σ => by
      split_ifs with zero
      · rw [pow_one, X_dvd_iff, value, zero, map_zero]
      · simp
  rw [← card_filter] at few
  rw [← pr_unif_comp (law_bijective point.symm.bijective), pr_unif, ← Nat.cast_pred (by omega),
    div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 (by omega)), mul_comm]
  exact_mod_cast few

/-- **Gaussian elimination finds the vectors**, once the points are listed and the values are tabulated in a finite field. -/
theorem ptime_code_of_values {F : Type} [Field F] [Fintype F] [Coded F] [Algebra F k] (hF : Fintype.card F = ℓ ^ 2)
    {α : Type} {e : α → Tree} {n s : α → ℕ} {E : α → Type} [∀ a, Coded (E a)] [∀ a, Field (E a)]
    [∀ a, Algebra F (E a)] (field : PField e E) (embed : PTime (Complexity.ext e fun _ => F) fun q => algebraMap F (E q.1) q.2)
    (ι : ∀ a, E a →ₐ[F] k) {P R : α → Type} [∀ a, Coded (P a)] [∀ a, Fintype (P a)] [∀ a, Nonempty (P a)]
    [∀ a, Coded (R a)] [∀ a, Fintype (R a)] (hP : Listed e P) (hR : Listed e R) (point : ∀ a, P a ≃ Point k ℓ (n a))
    (series : ∀ a, R a → k⟦X⟧) (onto : ∀ a v, v ∈ torsion k ℓ (n a) ↔ ∃ z, series a z = v)
    (value : ∀ a, R a → P a → E a) (hvalue : PTime e value)
    (is_value : ∀ a z p, ι a (value a z p) = constantCoeff (Ring.inverse (point a p • series a z)))
    (hs : PTime e s) (room : ∀ a, s a ≤ Module.finrank k (code k ℓ (n a))) :
    ∃ u : ∀ a, P a → Fin (s a) → F, PTime e u ∧ ∀ a, IsSquareCode (u a) (4 / (ℓ - 1)) := by
  classical
  have := ell_bounds ℓ
  have ⟨_, _, _, _⟩ := field
  -- The words that span the code.
  obtain ⟨G, hG, is_G⟩ : ∃ G : ∀ a, Option (R a) → P a → E a, PTime e G ∧
      ∀ a z p, ι a (G a z p) = values (series a) z (point a p) :=
    ⟨fun a z p => z.elim 1 fun z => value a z p, by polytime, fun a z p => by cases z <;> simp [values, is_value]⟩
  obtain ⟨W, hW, is_W⟩ : ∃ W : ∀ a, Option (R a) × Option (R a) → P a → E a, PTime e W ∧
      ∀ a j p, ι a (W a j p) = values (series a) j.1 (point a p) * values (series a) j.2 (point a p) :=
    ⟨fun a j p => G a j.1 p * G a j.2 p, by polytime, fun a j p => by simp [is_G]⟩
  have mem_code (a) (c : Point k ℓ (n a) → k) :
      c ∈ code k ℓ (n a) ↔ c ∘ point a ∈ Submodule.span k (Set.range fun j p => (ι a).toRingHom (W a j p)) := by
    simp only [code_eq_span (onto a), Submodule.mem_span_range_iff_exists_fun, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      is_W, funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Function.comp_apply]
    exact exists_congr fun _ => (point a).surjective.forall
  -- An information set.
  obtain ⟨I, hI, information⟩ := PTime.exists_independent_spanning (v := fun a p j => W a j p) field (by polytime)
  have determines (a) (c) (hc : c ∈ code k ℓ (n a)) (zero : ∀ p ∈ I a, c (point a p) = 0) : c = 0 :=
    (point a).surjective.injective_comp_right <| eq_zero_of_columns (ι a).toRingHom
      (fun p => (information a).2.ge (Submodule.subset_span ⟨p, rfl⟩)) ((mem_code a c).1 hc) zero
  have size (a) : s a ≤ #(I a) := by
    let read : code k ℓ (n a) →ₗ[k] I a → k := ⟨⟨fun c p => c.val (point a p), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    simpa using (room a).trans (read.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero read).2 fun c h =>
      Subtype.ext (determines a c c.2 fun p hp => congrFun h ⟨p, hp⟩)))
  obtain ⟨keep, hkeep⟩ := (Listed.fin hs).exists_embedding (Listed.coeFinset hI) fun a => by simpa using size a
  -- The rows of the systematic form.
  obtain ⟨row, hrow, is_row⟩ := PTime.exists_interpolation (e := Complexity.ext e fun a => Fin (s a)) (v := fun q => W q.1)
    (p := fun q p => p ∈ I q.1) («t» := fun q p => if p = (keep q.1 q.2).val then 1 else 0)
    (field.pull _ ptree_ext) hW.weaken (by polytime) (by polytime)
  have unit (q) := (is_row q).2 (exists_word_of_columns (information q.1).1 _)
  have in_code (q : Σ a, Fin (s a)) : (fun σ => ι q.1 (row q ((point q.1).symm σ))) ∈ code k ℓ (n q.1) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (is_row q).1
    refine (mem_code _ _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => ι q.1 (c j), funext fun p => ?_⟩)
    simp [← hc, Finset.sum_apply]
  -- Their entries lie in the small field.
  have rational (q : Σ a, Fin (s a)) (p : P q.1) : ∃ x, algebraMap F (E q.1) x = row q p := by
    obtain ⟨f, hf, eq⟩ := in_code q
    obtain ⟨g, hg, power⟩ := exists_word_eq_pow (m := 2) hf
    have same := determines q.1 _ (sub_mem ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩) fun p hp => by
      rw [Pi.sub_apply, power, eq, sub_eq_zero]
      simp only [Equiv.symm_apply_apply, unit q p hp]
      split_ifs <;> simp [show ℓ ≠ 0 by omega]
    have fixed := power (point q.1 p)
    rw [sub_eq_zero.1 same, eq, ← hF] at fixed
    obtain ⟨x, hx⟩ := (FiniteField.pow_card_eq_self_iff (K := F)).1 fixed.symm
    exact ⟨x, (ι q.1).injective (by simpa using hx)⟩
  obtain ⟨x, hx, is_x⟩ := PDec.exists_ptime (e := Complexity.ext (Complexity.ext e fun a => Fin (s a)) fun q => P q.1) (.const F)
    (p := fun q x => algebraMap F (E q.1.1) x = row q.1 q.2) (by polytime) fun q => rational q.1 q.2
  refine ⟨fun a p i => x ⟨⟨a, i⟩, p⟩, by polytime, fun a => isSquareCode_of_rows (point a) (fun i => ?_) fun i => ?_⟩
  · simpa only [← is_x ⟨⟨a, i⟩, _⟩, AlgHom.commutes] using in_code ⟨a, i⟩
  · refine ⟨keep a i, funext fun i' => (algebraMap F (E a)).injective ?_⟩
    rw [is_x ⟨⟨a, i'⟩, _⟩, unit ⟨a, i'⟩ _ (keep a i).2]
    simp [Pi.single_apply, eq_comm (a := i)]

end DeterminantPCP.Curve
