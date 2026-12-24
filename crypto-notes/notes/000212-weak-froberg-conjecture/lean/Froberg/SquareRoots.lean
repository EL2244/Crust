import Froberg.Quadrics
/-!
# Square roots as variables (Section 6.4)

Theorem 6.2 gives a short proof of Theorem 1.1 whenever n of the forms are quadrics. Take commuting matrix square
roots of these quadrics and deform them towards the variables. The quotient can only shrink, and the deformed
roots can serve as the variables, so that the quadrics have become squares of variables.

The general proof of Theorem 1.1, in `MainTheorems.lean`, is independent of this one.
-/
noncomputable section
namespace Froberg
open Module Submodule Matrix Filter
open MvPolynomial (X IsHomogeneous isHomogeneous_X)
open PowerSeries (coeff)

variable {F α : Type*} [Field F] {n : ℕ}

/-! ## Square roots -/

/-- Some matrix of linear forms has the square f · Id. -/
def HasRoot (f : Poly F n) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι) (L : Matrix ι ι (Poly F n)),
    HasDegree (Poly.forms F n) L 1 ∧ L * L = f • 1

theorem HasRoot.add_mul {f u v : Poly F n} (h : HasRoot f) (hu : u ∈ Poly.forms F n 1) (hv : v ∈ Poly.forms F n 1) :
    HasRoot (f + u * v) := by
  obtain ⟨ι, _, _, _, L, degree, square⟩ := h
  refine ⟨ι ⊕ ι, inferInstance, inferInstance, inferInstance, fromBlocks L (u • 1) (v • 1) (-L), ?_, ?_⟩
  · rintro (a | a) (b | b)
    exacts [degree a b, hasDegree_scalar hu a b, hasDegree_scalar hv a b, neg_mem (degree a b)]
  · rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    simp [square, add_smul, smul_smul, mul_comm, add_comm]

/-- **Lemma 6.9.** Every quadric has a square root, since it is a sum of products of two linear forms. -/
theorem hasRoot {f : Poly F n} (hf : f ∈ Poly.forms F n 2) : HasRoot f := by
  let E : Submodule F (Poly F n) :=
    { carrier := {f | ∀ (c : F) g, HasRoot g → HasRoot (g + c • f)}
      zero_mem' c g h := by rwa [smul_zero, add_zero]
      add_mem' ha hb c g h := by rw [smul_add, ← add_assoc]; exact hb c _ (ha c g h)
      smul_mem' a f hf c g h := by rw [smul_smul]; exact hf _ g h }
  have mem : f ∈ E := Poly.generates.spans 1 E (fun j v hv c g h => by
    rw [← map_smul]; exact h.add_mul (isHomogeneous_X F j) (smul_mem _ c hv)) hf
  simpa using mem 1 0 ⟨Unit, inferInstance, inferInstance, inferInstance, 0, fun _ _ => zero_mem _, by simp⟩

/-- Roots of several quadrics commute when they are placed on different tensor factors. -/
theorem exists_commuting_roots {f : α → Poly F n} (hf : ∀ j, f j ∈ Poly.forms F n 2) (T : Finset α) :
    ∃ L : CommutingTuple (Poly.forms F n) (fun _ : α => 1), ∀ j ∈ T, L.matrix j * L.matrix j = f j • 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨.ofForms 0 fun _ => zero_mem _, by simp⟩
  | insert k T _ ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨ι, _, _, _, N, degree, square⟩ := hasRoot (hf k)
    let pairs := (Fintype.equivFin (Fin L.size × ι)).symm
    refine ⟨⟨_, Fintype.card_pos, fun j => if j = k then onRight pairs N else onLeft pairs (L.matrix j),
      fun j => ?_, fun j l => ?_⟩, fun j hj => ?_⟩
    · split_ifs
      exacts [degree.onLeft _, HasDegree.onLeft _ (L.degree j)]
    · split_ifs
      exacts [.refl _, (commute_onLeft_onRight _ _ _).symm, commute_onLeft_onRight _ _ _, (L.commute j l).map _]
    · dsimp only
      split_ifs with h
      · subst h
        exact onLeft_mul_self (pairs.trans (Equiv.prodComm _ _)) square
      · exact onLeft_mul_self pairs (hL j ((Finset.mem_insert.1 hj).resolve_left h))

/-! ## The deformed roots as variables -/

/-- Maps that commute with the variables, and reach as much of degree one as they do, reach all higher degrees. -/
theorem Generates.of_cokerDim_le {M σ : Type*} [AddCommGroup M] [Module F M] {G : ℕ → Submodule F M}
    [∀ e, FiniteDimensional F (G e)] {x y : σ → End F M} (hx : Generates G x) (raises : ∀ j, Raises G (y j) 1)
    (comm : ∀ j l, Commute (y j) (x l)) (le : cokerDim G y (fun _ => 1) 1 ≤ cokerDim G x (fun _ => 1) 1) :
    Generates G y := by
  have zero : cokerDim G x (fun _ => 1) 1 = 0 :=
    dimModulo_eq_zero_iff.2 (hx.spans 0 _ fun j b hb => mem_images j hb (Nat.zero_add 1))
  have first : G 1 ≤ images G y (fun _ => 1) 1 := dimModulo_eq_zero_iff.1 (Nat.le_zero.1 (le.trans_eq zero))
  refine ⟨raises, fun e => ?_⟩
  induction e with
  | zero => exact fun E h => first.trans (images_le fun j c hc b hb => h j b (by rwa [show c = 0 by omega] at hb))
  | succ e ih =>
    refine fun E h => hx.spans _ E fun l => ih (E.comap (x l)) fun j b hb => ?_
    rw [Submodule.mem_comap, ← (comm j l).apply_comm]
    exact h j _ (hx.raises l e b hb)

namespace CommutingTuple
variable (L : CommutingTuple (Poly.forms F n) fun _ : Fin n => 1)

/-- The matrices Yⱼ = (1 - s) Lⱼ + s xⱼ Id. -/
def deform (s : F) (j : Fin n) : Matrix (Fin L.size) (Fin L.size) (Poly F n) :=
  (1 - s) • L.matrix j + s • (X j : Poly F n) • 1

theorem deform_zero (j : Fin n) : L.deform 0 j = L.matrix j := by simp [deform]

theorem deform_one (j : Fin n) : L.deform 1 j = (X j : Poly F n) • 1 := by simp [deform]

theorem deform_degree (s : F) (j : Fin n) : HasDegree (Poly.forms F n) (L.deform s j) 1 := fun a b =>
  add_mem (smul_mem _ _ (L.degree j a b)) (smul_mem _ _ (hasDegree_scalar (isHomogeneous_X F j) a b))

theorem deform_commute (s : F) (j l : Fin n) : Commute (L.deform s j) (L.deform s l) := by
  refine .add_left (.add_right ?_ ?_) (.add_right ?_ ?_) <;> refine .smul_left (.smul_right ?_ _) _
  exacts [L.commute j l, commute_scalar _ _, (commute_scalar _ _).symm, commute_scalar _ _]

theorem deform_isPolynomial (j : Fin n) : IsPolynomial fun s : F => act F (L.deform s j) :=
  (IsPolynomial.segment (act F (L.matrix j)) (act F ((X j : Poly F n) • 1))).congr fun s =>
    LinearMap.ext fun v => by simp [deform, add_mulVec, smul_mulVec]

/-- **Lemma 6.10.** For general `s`, the Yⱼ generate Sʳ from degree zero. -/
theorem deform_generates :
    ∀ᶠ s : F in cofinite, Generates (free (Poly.forms F n) (Fin L.size)) fun j => act F (L.deform s j) := by
  have byVariables := (Poly.generates (F := F) (n := n)).free (Fin L.size)
  -- At s = 1 they are the variables, so they reach all of degree one.
  filter_upwards [eventually_cokerDim_le (d := fun _ => 1) (fun s j => act F (L.deform s j))
    (fun s j => (L.deform_degree s j).raises) (fun j v => (L.deform_isPolynomial j).app (.const v)) 1 1] with s hs
  simp only [L.deform_one] at hs
  exact byVariables.of_cokerDim_le (fun j => (L.deform_degree s j).raises)
    (fun j l => commute_act (commute_scalar _ _)) hs

/-- In the coordinates Yⱼ, the forms gᵢ are commuting matrices. Modulo the Yⱼ² they are a tuple over Rₙ. -/
theorem exists_tuple_of_generates {s : F}
    (generates : Generates (free (Poly.forms F n) (Fin L.size)) fun j => act F (L.deform s j)) {d : α → ℕ}
    {g : α → Poly F n} (hg : ∀ i, g i ∈ Poly.forms F n (d i)) : ∃ A : CommutingTuple (ModSquares.forms F n) d,
      A.series ≼
        normalizedSeries (Poly.forms F n) (Sum.elim (fun j => L.deform s j * L.deform s j) fun i => g i • 1) := by
  obtain ⟨ρ, hρ⟩ := Poly.exists_action fun j l => commute_act (F := F) (L.deform_commute s j l)
  obtain ⟨θ, hθ⟩ := exists_coordinates (G := free (Poly.forms F n) (Fin L.size)) (ρ := ρ) (r := L.size) Poly.generates
    (by simpa only [hρ]) (by simp [finrank_vectors, Poly.finrank_forms]) (by simp [finrank_vectors])
  choose B hB using fun i => hθ.exists_matrix (hasDegree_scalar (hg i)).raises
    (commute_of_commute_variables Poly.generates fun j => hρ j ▸ commute_act (commute_scalar _ _).symm)
  have root (j) : IsMatrixOf (Poly.forms F n) θ ((X j : Poly F n) • 1) (act F (L.deform s j)) 1 :=
    ⟨hasDegree_scalar (isHomogeneous_X F j), fun v => by rw [smul_mulVec, one_mulVec, hθ.map_smul, hρ]⟩
  let old := Sum.elim (fun j => L.deform s j * L.deform s j) fun i => g i • 1
  let new := Sum.elim (fun j => ((X j : Poly F n) • 1) * ((X j : Poly F n) • 1)) B
  have same : ∀ k, IsMatrixOf (Poly.forms F n) θ (new k) (act F (old k)) (Sum.elim (fun _ => 2) d k) :=
    Sum.forall.2 ⟨fun j => (act_mul (F := F) (L.deform s j) _).symm ▸ (root j).mul (root j), hB⟩
  have degree : ∀ k, HasDegree (Poly.forms F n) (old k) (Sum.elim (fun _ => 2) d k) :=
    Sum.forall.2 ⟨fun j => (L.deform_degree s j).mul (L.deform_degree s j), fun i => hasDegree_scalar (hg i)⟩
  let A : CommutingTuple (Poly.forms F n) d := ⟨L.size, L.size_pos, B, fun i => (hB i).degree,
    fun i l => hθ.commute (hB i) (hB l) (commute_act (commute_scalar _ _))⟩
  have reduce := ModSquares.isSpanningHom_mk F n
  refine ⟨A.map reduce, (reduce.normalizedSeries_le (A := new) ?_).trans ?_⟩
  · refine Sum.forall.2 ⟨fun j => .inl ?_, fun i => .inr ⟨i, rfl⟩⟩
    have := ModSquares.var_mul_self (F := F) j
    rw [ModSquares.var] at this
    ext a b
    simp [new, ← mul_assoc, this]
  · refine .of_smul (Nat.cast_pos.2 (Fintype.card_pos (α := Fin L.size))) ?_
    rw [card_smul_normalizedSeries degree, card_smul_normalizedSeries fun k => (same k).degree]
    exact hθ.cokerSeries_le same

end CommutingTuple

/-- **Ordinary systems do no better than tuples**, if they contain n quadrics. -/
theorem exists_tuple_of_quadrics [Infinite F] {f : Fin n → Poly F n} (hf : ∀ j, f j ∈ Poly.forms F n 2) {d : α → ℕ}
    {g : α → Poly F n} (hg : ∀ i, g i ∈ Poly.forms F n (d i)) (e : ℕ) :
    ∃ A : CommutingTuple (ModSquares.forms F n) d,
      coeff e A.series ≤ coeff e (hilbertSeries (Poly.forms F n) (Sum.elim f g)) := by
  obtain ⟨L, roots⟩ := exists_commuting_roots hf Finset.univ
  let C (s : F) := Sum.elim (fun j => L.deform s j * L.deform s j) fun i => g i • 1
  have degree (s) : ∀ k, HasDegree (Poly.forms F n) (C s k) (Sum.elim (fun _ => 2) d k) :=
    Sum.forall.2 ⟨fun j => (L.deform_degree s j).mul (L.deform_degree s j), fun i => hasDegree_scalar (hg i)⟩
  have polynomial : ∀ k v, IsPolynomial fun s : F => act F (C s k) v := by
    rintro (j | i) v
    · simp only [C, Sum.elim_inl, act_mul, End.mul_apply]
      exact (L.deform_isPolynomial j).app ((L.deform_isPolynomial j).app (.const v))
    · exact .const (act F (g i • 1) v)
  obtain ⟨s, generates, smaller⟩ := (L.deform_generates.and
    (eventually_cokerDim_le (fun s k => act F (C s k)) (fun s k => (degree s k).raises) polynomial 0 e)).exists
  obtain ⟨A, hA⟩ := L.exists_tuple_of_generates generates hg
  -- At s = 0 we have copies of the given forms.
  let pairs : Fin L.size ≃ Fin 1 × Fin L.size := Fintype.equivOfCardEq (by simp)
  have start : C 0 = fun k => onLeft pairs (Sum.elim f g k • 1) := by
    funext k
    rw [onLeft_scalar]
    cases k <;> simp only [C, Sum.elim_inl, Sum.elim_inr, L.deform_zero, roots _ (Finset.mem_univ _)]
  refine ⟨A, ?_⟩
  calc coeff e A.series ≤ coeff e (normalizedSeries (Poly.forms F n) (C s)) := hA e
    _ ≤ coeff e (normalizedSeries (Poly.forms F n) (C 0)) := by
      rw [coeff_normalizedSeries (degree s), coeff_normalizedSeries (degree 0)]
      gcongr
    _ ≤ _ := by
      rw [start, ← normalizedSeries_size_one]
      exact normalizedSeries_onLeft_le pairs _ e

/-- **Theorem 1.1 for n quadrics and any further forms.** -/
theorem froberg_bound_of_quadrics {m : ℕ} {f : Fin n → Poly F n} {g : Fin m → Poly F n} {d : Fin m → ℕ}
    (hf : ∀ j, IsHomogeneous (f j) 2) (hg : ∀ i, IsHomogeneous (g i) (d i)) (hd : ∀ i, 1 ≤ d i) :
    truncation ((1 - z ^ 2) ^ n * regularSeries n d) ≼ hilbertSeries (Poly.forms F n) (Sum.elim f g) := by
  intro e
  have cancel : (1 - z ^ 2) * (1 - z)⁻¹ = 1 + z := by
    have := one_sub_mul_inv le_rfl
    rw [pow_one] at this
    linear_combination (1 + z) * this
  rw [regularSeries, mul_left_comm, ← mul_pow, cancel, mul_comm]
  have extend := Poly.isSpanningHom_map F (AlgebraicClosure F) n
  obtain ⟨A, hA⟩ := exists_tuple_of_quadrics (fun j => extend.mem (hf j)) (fun i => extend.mem (hg i)) e
  refine (commuting_tuple_bound _ n m d hd A e).trans (hA.trans (le_of_eq_of_le ?_ (extend.hilbertSeries_le _ e)))
  congr 2
  exact funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)

end Froberg
