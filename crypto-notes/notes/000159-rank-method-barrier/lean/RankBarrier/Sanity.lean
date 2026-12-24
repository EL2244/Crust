import RankBarrier.Introduction
import RankBarrier.Limits.Size
import Shared.Algebra.MvPolynomial.Derivative

/-!
# Tests of the definitions

The models compute only what they should, some polynomials are hard in them, and rank methods, as defined here, do prove
Nisan's lower bound. Further tests are `HasProgram.isHomogeneous`, `HasProgram.exists_det` and
`exists_polyMatrix_of_linear`.
-/

namespace RankBarrier

open MvPolynomial Complexity
open scoped Pointwise

variable {F σ : Type} [Field F] {f : MvPolynomial σ F}

/-! ## Sums, and variables that do not commute -/

/-- `sums k X` is a sumset, and not a dilate. -/
theorem mem_sums_iff {V : Type} [AddCommMonoid V] {k : ℕ} {X : Set V} {f : V} :
    f ∈ sums k X ↔ ∃ x : Fin k → V, (∀ i, x i = 0 ∨ x i ∈ X) ∧ ∑ i, x i = f := by
  simp [sums, Set.mem_nsmul_iff_sum]

/-- `NCPolynomial σ F` is the free algebra on the variables `ncX`. -/
theorem exists_algEquiv_freeAlgebra : ∃ e : NCPolynomial σ F ≃ₐ[F] FreeAlgebra F σ, ∀ i, e (ncX i) = FreeAlgebra.ι F i := by
  let words : Multiplicative (FreeAddMonoid σ) ≃* FreeMonoid σ := ⟨.refl _, fun _ _ => rfl⟩
  have letter (i : σ) : words (.ofAdd (.of i)) = .of i := rfl
  exact ⟨(AddMonoidAlgebra.toMultiplicativeAlgEquiv F F _).trans
    ((MonoidAlgebra.domCongr F F words).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm),
    fun i => by simp [ncX, letter, FreeAlgebra.equivMonoidAlgebraFreeMonoid]⟩

/-! ## The models -/

/-- The value of an operand of the gate `j`. -/
private noncomputable def operand (C : ArithCircuit F σ Unit) (j : Fin C.size) : σ ⊕ F ⊕ Fin j → MvPolynomial σ F :=
  Sum.elim X (Sum.elim MvPolynomial.C fun i => C.value X ⟨i, i.2.trans j.2⟩)

private theorem value_eq (C : ArithCircuit F σ Unit) (j : Fin C.size) :
    C.value X j = (C.op j).eval (operand C j (C.left j)) (operand C j (C.right j)) := by
  rw [ArithCircuit.value]
  rfl

/-- The size of a circuit is a real constraint: `s` gates give degree at most `2^s`. -/
theorem HasCircuit.totalDegree_le {s : ℕ} (h : HasCircuit s f) : totalDegree f ≤ 2 ^ s := by
  obtain ⟨C, size, rfl⟩ := h
  have gates (k : ℕ) : ∀ j : Fin C.size, j < k → totalDegree (C.value (X (R := F)) j) ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj
      have below : ∀ o, totalDegree (operand C j o) ≤ 2 ^ k
        | .inl _ | .inr (.inl _) => by simp [operand, Nat.one_le_two_pow]
        | .inr (.inr i) => ih _ (by simp; omega)
      have := below (C.left j)
      have := below (C.right j)
      rw [value_eq]
      cases C.op j
      exacts [(totalDegree_add _ _).trans (by omega), (totalDegree_sub _ _).trans (by omega),
        (totalDegree_mul _ _).trans (by omega)]
  unfold ArithCircuit.eval
  rcases C.out () with i | c | j
  exacts [by simp [Nat.one_le_two_pow], by simp, gates s j (j.2.trans_le (Nat.cast_le.1 size))]

/-- A syntactically multilinear circuit computes a multilinear polynomial. -/
theorem HasMultilinearCircuit.isMultilinear {s : ℝ} (h : HasMultilinearCircuit s f) : IsMultilinear f := by
  classical
  obtain ⟨C, -, rfl, disjoint⟩ := h
  intro x
  let Good (g : MvPolynomial σ F) (S : Set σ) := degreeOf x g ≤ 1 ∧ (x ∉ S → degreeOf x g = 0)
  have input (i : σ) : Good (X i) {i} := by by_cases e : x = i <;> simp [Good, degreeOf_X, e]
  have gates (j : Fin C.size) : Good (C.value X j) (variablesBelow C j (C.left j) ∪ variablesBelow C j (C.right j)) := by
    induction j using WellFoundedLT.induction with | _ j ih
    have below : ∀ o, Good (operand C j o) (variablesBelow C j o)
      | .inl i => by rw [variablesBelow]; exact input i
      | .inr (.inl _) => by simp [Good, operand]
      | .inr (.inr i) => by rw [variablesBelow]; exact ih _ i.2
    have left := below (C.left j)
    have right := below (C.right j)
    have apart (h) (hx : x ∈ _) := Set.disjoint_left.1 (disjoint j h) hx
    have := degreeOf_add_le x (operand C j (C.left j)) (operand C j (C.right j))
    have := degreeOf_sub_le x (operand C j (C.left j)) (operand C j (C.right j))
    have := degreeOf_mul_le x (operand C j (C.left j)) (operand C j (C.right j))
    rw [value_eq]
    simp only [Good, Set.mem_union] at left right ⊢
    cases op : C.op j <;> grind [ArithOp.eval]
  unfold ArithCircuit.eval
  rcases C.out () with i | c | j
  exacts [(input i).1, by simp, (gates j).1]

/-- A homogeneous formula computes a form. -/
theorem HasFormula.computes_form {d : ℕ} {s : ℝ} (h : HasFormula d s f) : IsHomogeneous f d := by
  obtain ⟨φ, -, degree, rfl⟩ := h
  induction degree with
  | var i => exact isHomogeneous_X F i
  | smul c _ ih => exact ih.smul c
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'

/-- A homogeneous formula is a homogeneous circuit, with two gates for each leaf. -/
theorem HasFormula.hasHomogeneousCircuit {d : ℕ} {s : ℝ} (h : HasFormula d s f) : HasHomogeneousCircuit (2 * s) f := by
  obtain ⟨φ, size, degree, rfl⟩ := h
  have gates (c : F) : ∃ t, t + 1 ≤ 2 * φ.leaves ∧ Derives F t (Set.range fun i => (1, X i)) {(d, c • φ.eval)} := by
    clear size
    induction degree generalizing c with
    | var i => exact ⟨0 + 1, le_rfl, (Derives.of_mem (by exact ⟨i, rfl⟩)).smul c⟩
    | smul c' _ ih => simpa only [Formula.eval, Formula.leaves, smul_smul] using ih (c * c')
    | add _ _ ih ih' =>
      obtain ⟨t, le, h⟩ := ih c
      obtain ⟨t', le', h'⟩ := ih' c
      exact ⟨t + t' + 1, by rw [Formula.leaves]; omega, by simpa only [Formula.eval, smul_add] using h.add h'⟩
    | mul _ _ ih ih' =>
      obtain ⟨t, le, h⟩ := ih c
      obtain ⟨t', le', h'⟩ := ih' 1
      exact ⟨t + t' + 1, by rw [Formula.leaves]; omega, by simpa only [Formula.eval, one_smul, smul_mul_assoc] using h.mul h' rfl⟩
  obtain ⟨t, le, h⟩ := gates 1
  have le : (t + 1 : ℝ) ≤ 2 * φ.leaves := by exact_mod_cast le
  exact (one_smul F φ.eval ▸ h).hasHomogeneousCircuit (by linarith)

/-- Depth four, written out. -/
theorem hasDepthFour_iff {k b s : ℕ} : HasDepthFour k b s f ↔ ∃ p : Fin s → MvPolynomial σ F,
    (∀ j, p j = 0 ∨ ∃ g : Fin k → MvPolynomial σ F, (∀ l, ∃ e ≤ b, IsHomogeneous (g l) e) ∧ ∏ l, g l = p j) ∧
      ∑ j, p j = f := by
  simp [HasDepthFour, mem_sums_iff, Set.mem_pow_iff_prod]

/-- More factors give a larger class, so the barrier at depth four holds for every number of factors from `2d/b` on. -/
theorem HasDepthFour.more_factors {k k' b : ℕ} {s : ℝ} (h : HasDepthFour k b s f) (le : k ≤ k') : HasDepthFour k' b s f :=
  sums_mono le_rfl (Set.pow_subset_pow_right (by exact ⟨0, b.zero_le, isHomogeneous_one σ F⟩) le) h

/-! ## Not everything is easy -/

theorem Excludes.exists_not_easy {ι : Type} {a : ℕ} {δ : ℝ} {W : Set (AddMonoidAlgebra F ι)}
    {Easy : AddMonoidAlgebra F ι → Prop} (h : Excludes a δ W Easy) (hδ : 0 ≤ δ) : ∃ f ∈ W, ¬ Easy f :=
  let ⟨N, target, mem, gap⟩ := h
  ⟨target, mem, fun easy => by nlinarith [gap target mem easy, Nat.cast_nonneg (α := ℝ) (N.rank target.coeff)]⟩

/-- **Each of the four spaces has a member that needs circuits of exponential size.** So the barriers for circuits are not
true for the reason that every target is easy. -/
theorem exists_hard [Infinite F] {d s : ℕ} (h : 16 * (2 * d + s + 2) ^ 3 < 2 ^ (d - 1)) :
    (∃ f ∈ forms d d F, ¬ HasCircuit s f) ∧ (∃ f ∈ ncForms 2 d F, ¬ HasNCCircuit s f) ∧
    (∃ f ∈ setMultilinearForms 2 d F, ¬ HasCircuit s f) ∧ ∃ f ∈ multilinearPolynomials d F, ¬ HasCircuit s f := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    have := Nat.one_le_pow 3 (2 * 0 + s + 2) (by omega)
    omega)
  have hard {ι κ σ : Type} [AddMonoid ι] [Fintype κ] [Fintype σ] (x : σ → AddMonoidAlgebra F ι)
      {W : Set (AddMonoidAlgebra F ι)} {index : κ → ι} (injective : index.Injective)
      (mem : ∀ f : AddMonoidAlgebra F ι, (∀ u, f.coeff u ≠ 0 → ∃ i, index i = u) → f ∈ W)
      (inputs : Fintype.card σ ≤ 2 * (d + 1)) (many : 2 ^ d ≤ Fintype.card κ) :
      ∃ f ∈ W, ¬ ∃ C : ArithCircuit F σ Unit, (C.size : ℝ) ≤ s ∧ C.eval x () = f := by
    refine (excludes_circuits x injective (fun c => mem _ fun u ne => ?_) (lt_of_le_of_lt (by gcongr) (h.trans_le many))
      (δ := 1 / 2) (Nat.le_add_left 1 _) (by norm_num) (by norm_num) (.inl (Nat.lt_succ_self _))).exists_not_easy (by norm_num)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa only [AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] using ne)
    exact ⟨i, by_contra fun other => hi (by simp [other])⟩
  have cube : 2 ^ d ≤ Fintype.card (Fin (d + 1) → Fin 2) := by simp [pow_succ]
  refine ⟨hard (X (R := F)) (index := ((↑) : monomialsOfDegree (Fin (d + 1)) (d + 1) → _)) Subtype.val_injective (fun f hf u ne => ?_)
      (by simp) ?_,
    (hard ncX (W := ncForms 2 (d + 1) F) (index := fun u : Fin (d + 1) → Fin 2 => .ofList (.ofFn u))
      (fun u u' e => List.ofFn_injective e) (fun f hf u ne => ?_) (by simp) cube).imp
      fun _ h => ⟨h.1, fun ⟨C, size, output, _⟩ => h.2 ⟨C, size, output⟩⟩,
    hard (X (R := F)) (index := fun u : Fin (d + 1) → Fin 2 => Finsupp.equivFunOnFinite.symm fun p => if u p.1 = p.2 then 1 else 0)
      (fun u u' e => ?_) (fun f hf u ne p => ?_) (by simp; omega) cube,
    hard (X (R := F)) (index := fun u : Fin (d + 1) → Fin 2 => Finsupp.equivFunOnFinite.symm fun p => (u p).1)
      (fun u u' e => ?_) (fun f hf p => degreeOf_le_iff.2 fun u ne => ?_) (by simp) cube⟩
  · obtain ⟨i, rfl⟩ := hf u ne
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using mem_monomialsOfDegree.1 i.2
  · rw [Fintype.card_coe, card_monomialsOfDegree, Fintype.card_fin, show d + 1 + (d + 1) - 1 = 2 * d + 1 by omega,
      Nat.choose_symm_half]
    exact (two_pow_le_choose_two_mul d).trans (Nat.choose_le_choose d (by omega))
  · obtain ⟨i, rfl⟩ := hf u ne
    simp [FreeAddMonoid.length]
  · exact _root_.funext fun p => by simpa [eq_comm] using DFunLike.congr_fun e (p, u p)
  · obtain ⟨i, rfl⟩ := hf u (mem_support_iff.1 ne)
    simp
  · exact _root_.funext fun p => Fin.ext (by simpa using DFunLike.congr_fun e p)
  · obtain ⟨i, rfl⟩ := hf u (mem_support_iff.1 ne)
    simpa using Nat.lt_succ_iff.1 (i p).2

/-- For a linear matrix and a gap of 1%, some form of degree 1000 in 1000 variables has neither a program of the width of
Theorem 1.1, nor a formula of the size of Theorem 6.1(b), nor a circuit with `2²⁵⁰` gates. -/
theorem exists_hard_form [Infinite F] : ∃ f ∈ forms 1000 1000 F, ¬ HasCircuit (2 ^ 250) f ∧
    ¬ HasProgram 1000 (96 * kappa F 1 (1 / 100) * 1000 * 1000 ^ 6) f ∧
    ¬ HasFormula 1000 (3 * kappa F 1 (1 / 100) * 1000 * (20 * 1000 + 60) ^ Nat.clog 2 1000) f := by
  obtain ⟨⟨f, form, hard⟩, -⟩ := exists_hard (F := F) (d := 1000) (s := 2 ^ 250) (by decide +kernel)
  have κ : kappa F 1 (1 / 100) ≤ 64 * 100 ^ 4 := (kappa_le le_rfl (by norm_num) (by norm_num)).trans (by norm_num)
  have log : Nat.clog 2 1000 = 10 := by norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat] at hard
  refine ⟨f, form, hard, fun h => hard (((h.mono (by gcongr : _ ≤ (96 * (64 * 100 ^ 4) * 1000 * 1000 ^ 6 : ℝ))).hasCircuit
    (by omega) (by omega)).mono (by norm_num)), fun h => hard (h.hasHomogeneousCircuit.hasCircuit.mono ?_)⟩
  rw [log]
  linarith

/-- Sums of products of forms of low degree have few parameters. -/
private theorem exists_not_hasDepthFour [Infinite F] {n d k b s D u : ℕ} (hk : 0 < k) (base : k * D < 2 ^ u)
    (few : u * (s * (k * (n + b).choose b)) + 1 < D) (room : D < (n + d - 1).choose d) :
    ∃ f ∈ forms n d F, ¬ HasDepthFour k b s f := by
  let factor (ξ : Fin s × Fin k × monomialsUpToDegree (Fin n) b → F) (j l) := ofCoefficients _ fun m => ξ (j, l, m)
  have degree (j) (S : Finset (Fin k)) : IsPolyMap S.card fun ξ => ∏ l ∈ S, factor ξ j l := by
    induction S using Finset.cons_induction with
    | empty => exact .const 1
    | cons l S _ ih =>
      exact ((ih.map₂ (.linear (ofCoefficients _ ∘ₗ .funLeft F F fun m => (j, l, m))) (LinearMap.mul F _)).mono
        (Finset.card_cons _).ge).congr fun ξ => by rw [Finset.prod_cons, mul_comm]; rfl
  refine (excludes_of_few_parameters (Φ := fun ξ => ∑ j, ∏ l, factor ξ j l) (e := k) (δ := 1 / 2) Subtype.val_injective
    sum_single_mem_forms (.sum fun j _ => (degree j .univ).mono (by simp)) (fun f easy => ?_) (by omega)
    (by rwa [Fintype.card_coe, card_monomialsOfDegree, Fintype.card_fin]) (fun D' le ge => ?_) (Nat.le_add_left 1 _)
    (by norm_num) (by norm_num) (.inl (Nat.lt_succ_self D))).exists_not_easy (by norm_num)
  · obtain ⟨p, hp, rfl⟩ := hasDepthFour_iff.1 easy
    have factors (j) : ∃ g : Fin k → MvPolynomial (Fin n) F, (∀ l, totalDegree (g l) ≤ b) ∧ ∏ l, g l = p j := by
      rcases hp j with zero | ⟨g, hg, e⟩
      · exact ⟨0, by simp, by simp [zero, hk.ne']⟩
      · exact ⟨g, fun l => (hg l).elim fun _ h => h.2.totalDegree_le.trans h.1, e⟩
    choose g hg e using factors
    exact ⟨fun x => (g x.1 x.2.1).coeff x.2.2.1, by simp only [factor, ofCoefficients_coeff (hg _ _), e]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_monomialsUpToDegree]
    exact (Nat.pow_le_pow_left ((Nat.mul_le_mul_left k le).trans_lt base) _).trans_lt
      (pow_mul 2 _ _ ▸ Nat.pow_lt_pow_right (by omega) (by omega))

/-- Likewise, some form of degree 1000 is not a sum of as many products as in Theorem 6.1(c), for factors of degree 32. -/
theorem exists_hard_depthFour [Infinite F] {k : ℕ} (hk : k * 32 < 2 * 1000) :
    ∃ f ∈ forms 1000 1000 F, ¬ HasDepthFour k 32 (kappa F 1 (1 / 100) * (2 * 1000 + 6) ^ (k - 1)) f := by
  obtain ⟨f, form, hard⟩ := exists_not_hasDepthFour (F := F) (n := 1000) (d := 1000) (k := 62) (b := 32)
    (s := 64 * 100 ^ 4 * 2006 ^ 61) (D := 2 ^ 1100) (u := 1110) (by omega) (by decide +kernel)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
  refine ⟨f, form, fun h => hard (sums_mono ?_ subset_rfl (h.more_factors (by omega)))⟩
  have κ : kappa F 1 (1 / 100) ≤ 64 * 100 ^ 4 := (kappa_le le_rfl (by norm_num) (by norm_num)).trans (by norm_num)
  calc _ ≤ (64 * 100 ^ 4 * (2 * 1000 + 6) ^ 61 : ℝ) := by gcongr; exacts [by norm_num, by omega]
    _ = _ := by norm_num

/-! ## Rank methods that succeed -/

/-- The barrier holds exactly when no rank method succeeds. -/
theorem barrier_iff_not_excludes {ι : Type} {a : ℕ} {δ : ℝ} {W : Set (AddMonoidAlgebra F ι)}
    {Easy : AddMonoidAlgebra F ι → Prop} (hδ : δ ≤ 1) (hW : W.Nonempty) : Barrier a δ W Easy ↔ ¬ Excludes a δ W Easy := by
  refine ⟨fun h => h.not_excludes fun _ => id, fun h N => ?_⟩
  obtain ⟨target, mem, max⟩ := exists_max_of_bounded hW (fun g => N.rank g.coeff) fun g _ => Matrix.rank_le_height _
  by_contra! none
  refine h ⟨N, target, mem, fun f hf easy => ?_⟩
  obtain ⟨g, hg, lt⟩ : ∃ g ∈ W, (N.rank f.coeff : ℝ) < (1 - δ) * N.rank g.coeff := by
    simpa [PolyMatrix.Attains] using none f hf easy
  exact lt.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (max g hg)) (sub_nonneg.2 hδ))

/-- Nisan's matrix has the coefficients as its entries, full rank at some form, and rank at most one at every product. -/
private theorem exists_nisan_matrix (n l : ℕ) :
    ∃ (Ψ : NCPolynomial (Fin n) F →ₗ[F] Matrix (Fin l → Fin n) (Fin l → Fin n) F) (index : _ → _ → FreeAddMonoid (Fin n)),
      (∀ f u u', Ψ f u u' = f.coeff (index u u')) ∧ (∃ target ∈ ncForms n (l + l) F, Ψ target = 1) ∧
      ∀ g ∈ ncForms n l F, ∀ g', (Ψ (g * g')).rank ≤ 1 := by
  classical
  let word (u : Fin l → Fin n) : FreeAddMonoid (Fin n) := .ofList (.ofFn u)
  have halves {x y : FreeAddMonoid (Fin n)} {u u'} (hx : x.length = l) : x + y = word u + word u' ↔ x = word u ∧ y = word u' :=
    ⟨fun e => List.append_inj e (hx.trans List.length_ofFn.symm), fun ⟨e, e'⟩ => e ▸ e' ▸ rfl⟩
  have inj (u u') : word u = word u' ↔ u = u' := by simp [word]
  let Ψ : NCPolynomial (Fin n) F →ₗ[F] Matrix (Fin l → Fin n) (Fin l → Fin n) F :=
    ⟨⟨fun f => .of fun u u' => f.coeff (word u + word u'), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have entry (f u u') : Ψ f u u' = f.coeff (word u + word u') := rfl
  refine ⟨Ψ, _, entry, ⟨∑ u, .single (word u + word u) 1, fun x ne => ?_, Matrix.ext fun u u' => ?_⟩, fun g hg g' => ?_⟩
  · obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa only [AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] using ne)
    obtain rfl : word u + word u = x := by simpa [Finsupp.single_apply] using hu
    simp [word, FreeAddMonoid.length]
  -- The sum of all squares of words has the identity matrix.
  · simp [entry, Matrix.sum_apply, Finsupp.single_apply, halves (x := word _) List.length_ofFn, inj, ite_and,
      Matrix.one_apply]
  -- A product has the coefficients of one factor as a column, times those of the other as a row.
  · refine Matrix.rank_le_one_iff.2 ⟨(g.coeff <| word ·), (g'.coeff <| word ·), Matrix.ext fun u u' => ?_⟩
    rw [entry, AddMonoidAlgebra.coeff_mul,
      Finsupp.sum_eq_single (word u) (fun x ne other => by simp [halves (hg x ne), other]) (by simp),
      Finsupp.sum_eq_single (word u') (by simp +contextual [halves (x := word u) List.length_ofFn]) (by simp)]
    exact ite_eq_left rfl

/-- **Nisan's matrix.** Without commutativity, one product falls short of the maximal rank by the exponential factor `n^l`. -/
theorem nisan {n l : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (h : RankRatioLE F (Set.image2 (· * ·) (ncForms n l F) (ncForms n l F)) (ncForms n (l + l) F) v) : n ^ l ≤ v := by
  obtain ⟨Ψ, -, -, ⟨target, form, full⟩, one⟩ := exists_nisan_matrix (F := F) n l
  obtain ⟨_, ⟨g, hg, g', -, rfl⟩, le⟩ := h.exists_le Ψ form
  simpa [full] using le.trans (mul_le_of_le_one_right hv (by exact_mod_cast one g hg g'))

/-- **Theorem 1.1 fails without commutativity.** With gap 1/2, Nisan's matrix excludes branching programs of exponential
width. -/
theorem nisan_excludes_programs {n l w : ℕ} (h : 2 * w < n ^ l) : Excludes 1 (1 / 2) (ncForms n (l + l) F) fun f =>
    ∃ (layers : List (Matrix (Fin w) (Fin w) (NCPolynomial (Fin n) F))) (source sink : Fin w),
      layers.length = l + l ∧ (∀ M ∈ layers, ∀ i j, M i j ∈ ncForms n 1 F) ∧ layers.prod source sink = f := by
  classical
  obtain ⟨Ψ, index, entry, ⟨target, form, full⟩, one⟩ := exists_nisan_matrix (F := F) n l
  let e := (Fintype.equivFin (Fin l → Fin n)).symm
  let N : PolyMatrix F (FreeAddMonoid (Fin n)) 1 := ⟨_, _, .of fun i j => X (index (e i) (e j)), by simp⟩
  have rank (f : NCPolynomial (Fin n) F) : N.rank f.coeff = (Ψ f).rank :=
    (congrArg Matrix.rank (Matrix.ext fun i j => by simp [N, entry])).trans (Matrix.rank_submatrix (Ψ f) e e)
  have degree (layers : List (Matrix (Fin w) (Fin w) (NCPolynomial (Fin n) F)))
      (linear : ∀ M ∈ layers, ∀ i j, M i j ∈ ncForms n 1 F) (i j) : layers.prod i j ∈ wordSpace F n layers.length := by
    induction layers generalizing i with
    | nil =>
      rw [List.prod_nil, Matrix.one_apply]
      split
      exacts [word_mem_wordSpace (u := []) rfl, zero_mem _]
    | cons M _ ih =>
      rw [List.prod_cons, Matrix.mul_apply, List.length_cons, add_comm]
      exact sum_mem fun k _ => mul_mem_wordSpace (ncForms_eq_wordSpace.subset (linear M List.mem_cons_self i k))
        (ih (fun M hM => linear M (List.mem_cons_of_mem _ hM)) k)
  refine ⟨N, target, form, fun f _ ⟨layers, source, sink, length, linear, output⟩ => ?_⟩
  -- Cut in the middle, the program is a sum of `w` products.
  have low : (Ψ f).rank ≤ w := by
    rw [← output, ← layers.prod_take_mul_prod_drop l, Matrix.mul_apply, map_sum]
    refine (Matrix.rank_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun k _ => one _ ?_ _).trans (by simp))
    simpa [ncForms_eq_wordSpace, length] using degree (layers.take l) (fun M hM => linear M (List.mem_of_mem_take hM)) source k
  have h : (2 * w : ℝ) < n ^ l := by exact_mod_cast h
  have low : ((Ψ f).rank : ℝ) ≤ w := by exact_mod_cast low
  rw [rank, rank, full]
  simp only [Matrix.rank_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  linarith

/-- **The Hessian.** With commutativity, a factor of order `n` is still lost: the `2n + 6` of `OneProduct` cannot be
replaced by less than `n/2`. -/
theorem hessian {n : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (h : RankRatioLE ℚ (Set.image2 (· * ·) (forms n 1 ℚ) (forms n 1 ℚ)) (forms n 2 ℚ) v) : n ≤ v * 2 := by
  let Ψ : MvPolynomial (Fin n) ℚ →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
    ⟨⟨fun f => .of fun i j => constantCoeff (pderiv i (pderiv j f)), fun _ _ => Matrix.ext (by simp)⟩,
      fun _ _ => Matrix.ext (by simp [constantCoeff_eq])⟩
  have entry (f i j) : Ψ f i j = constantCoeff (pderiv i (pderiv j f)) := rfl
  have full : Ψ (∑ i, X i * X i) = (2 : ℚ) • 1 := Matrix.ext fun i j => by
    by_cases e : i = j <;> simp [entry, Matrix.sum_apply, pderiv_mul, pderiv_X_eq_ite, Pi.single_apply, Finset.sum_add_distrib, e,
      eq_comm, one_add_one_eq_two, map_ofNat]
  obtain ⟨_, ⟨g, hg, g', hg', rfl⟩, le⟩ := h n n Ψ (∑ i, X i * X i)
    (IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ i))
  have zero {g} (hg : g ∈ forms n 1 ℚ) : constantCoeff g = 0 := IsHomogeneous.coeff_eq_zero hg (by simp)
  let gradient (g : MvPolynomial (Fin n) ℚ) (i : Fin n) := constantCoeff (pderiv i g)
  have two : (Ψ (g * g')).rank ≤ 2 := Matrix.rank_le_iff_exists_sum.2 ⟨![gradient g, gradient g'], ![gradient g', gradient g],
    fun i j => by simp [entry, gradient, pderiv_mul, zero hg, zero hg', mul_comm]⟩
  rw [full, Matrix.rank_smul two_ne_zero] at le
  simpa using le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast two : _ ≤ (2 : ℝ)) hv)

/-- A matrix of degree one, with a gap of one part in ten thousand, excludes programs of width one in degree nine. So the
hypotheses of `WidthMustGrow` can be met, and `Barrier` is not true of every class. -/
theorem excludes_example : Excludes 1 (1 / 10000) (forms 9 9 ℚ) (HasProgram 9 1) := by
  have log : Nat.log 2 (9 * 9 * 1) = 6 := by decide
  simpa using width_must_grow ℚ 9 9 1 1 (1 / 10000) ⟨by omega, by omega, le_rfl, by norm_num, by norm_num⟩ le_rfl
    (by rw [log]; decide +kernel) (.inr (by rw [log]; norm_num))

end RankBarrier
