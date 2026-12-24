import PolyMultipliers.UniformProbability
import PolyMultipliers.ProtocolDefinitions
/-! Substitution in fractions, σ-adic digits, components. -/
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels

lemma rat_inj {E : Type} [Field E] : Function.Injective (rat : E[X] → RatFunc E) :=
  IsFractionRing.injective _ _
lemma rat_ne {E : Type} [Field E] {p : E[X]} (h : p ≠ 0) : rat p ≠ 0 := RatFunc.algebraMap_ne_zero h

section Subst
variable {B₀ L : Type} [Field B₀] [Field L] [Algebra B₀ L]

lemma aeval_rat (t : L[X]) (p : B₀[X]) : aeval (rat t) p = rat (aeval t p) :=
  aeval_algebraMap_apply _ _ _

lemma aeval_eq_comp (t : L[X]) (p : B₀[X]) : aeval t p = (p.map (algebraMap B₀ L)).comp t := by
  rw [comp_eq_aeval, aeval_map_algebraMap]

lemma natDegree_aeval (t : L[X]) (p : B₀[X]) :
    (aeval t p).natDegree = p.natDegree * t.natDegree := by
  rw [aeval_eq_comp, natDegree_comp, natDegree_map]

lemma aeval_inj {t : L[X]} (ht : 0 < t.natDegree) :
    Function.Injective (aeval t : B₀[X] →ₐ[B₀] L[X]) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h := natDegree_aeval t p
  rw [hp, natDegree_zero, eq_comm, mul_eq_zero] at h
  rw [eq_C_of_natDegree_eq_zero (h.resolve_right ht.ne')] at hp ⊢
  simpa using hp

/-- substitution of a nonconstant polynomial, as a ring map on fractions -/
noncomputable def substHom {t : L[X]} (ht : 0 < t.natDegree) : RatFunc B₀ →+* RatFunc L :=
  IsFractionRing.lift (g := (aeval (rat t) : B₀[X] →ₐ[B₀] RatFunc L).toRingHom) fun p q h =>
    aeval_inj ht (rat_inj (by rw [← aeval_rat, ← aeval_rat]; exact h))

lemma substHom_rat {t : L[X]} (ht : 0 < t.natDegree) (p : B₀[X]) :
    substHom ht (rat p) = rat (aeval t p) := by
  rw [← aeval_rat]; exact IsFractionRing.lift_algebraMap _ p

lemma subst_eq {t : L[X]} (ht : 0 < t.natDegree) (φ : RatFunc B₀) :
    subst φ (rat t) = substHom ht φ := by
  conv_rhs => rw [← φ.num_div_denom, map_div₀]
  rw [substHom_rat, substHom_rat, subst, aeval_rat, aeval_rat]

lemma X_pos : 0 < (X : L[X]).natDegree := by simp

lemma subst_X_div (P D : B₀[X]) : subst (rat P / rat D) (rat (X : L[X])) =
    rat (P.map (algebraMap B₀ L)) / rat (D.map (algebraMap B₀ L)) := by
  rw [subst_eq X_pos, map_div₀, substHom_rat, substHom_rat, aeval_X_left_eq_map, aeval_X_left_eq_map]

lemma subst_X_rat (P : B₀[X]) : subst (rat P) (rat (X : L[X])) = rat (P.map (algebraMap B₀ L)) := by
  rw [subst_eq X_pos, substHom_rat, aeval_X_left_eq_map]

lemma subst_X_self (φ : RatFunc L) : subst φ (rat (X : L[X])) = φ := by
  conv_lhs => rw [← φ.num_div_denom]
  rw [subst_X_div]; simp

/-- a finite family of fractions has a common monic denominator -/
lemma common_denom {J : Type} [Fintype J] (φ : J → RatFunc B₀) :
    ∃ (N : B₀[X]) (m : J → B₀[X]), N.Monic ∧ ∀ j, φ j = rat (m j) / rat N := by
  have hN : (∏ j, (φ j).denom).Monic := monic_prod_of_monic _ _ fun j _ => (φ j).monic_denom
  have h := fun j => ((φ j).denom_dvd hN.ne_zero).1 (dvd_prod_of_mem (fun j => (φ j).denom) (mem_univ j))
  choose m hm using h
  exact ⟨_, m, hN, hm⟩
end Subst

variable {B₀ B F I R J : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ : ℕ}

lemma digit_add (sg : B[X]) : ∀ a p q, digit sg a (p + q) = digit sg a p + digit sg a q
  | 0, p, q => add_modByMonic _ _
  | a + 1, p, q => by simp only [digit, add_divByMonic, digit_add sg a]

lemma digit_smul (sg : B[X]) (c : B) : ∀ a p, digit sg a (c • p) = c • digit sg a p
  | 0, p => smul_modByMonic _ _
  | a + 1, p => by simp only [digit, smul_divByMonic, digit_smul sg c a]

/-- a multiple of `D` that is a polynomial in `σ` over `B₀` -/
lemma conorm [FiniteDimensional B₀ B] (sg : B[X]) {D : B[X]} (hD : D ≠ 0) : ∃ (N : B₀[X]) (D' : B[X]),
    N.Monic ∧ N.natDegree ≤ Module.finrank B₀ B * D.natDegree ∧ D * D' = aeval sg N := by
  have := (AdjoinRoot.powerBasis hD).finite
  have : Module.Finite B₀ (AdjoinRoot D) := Module.Finite.trans B _
  obtain ⟨D', e⟩ := AdjoinRoot.mk_eq_zero.mp
    (show AdjoinRoot.mk D (aeval sg (minpoly B₀ (AdjoinRoot.mk D sg))) = 0 by
      have := aeval_algHom_apply ((AdjoinRoot.mkₐ D).restrictScalars B₀) sg
        (minpoly B₀ (AdjoinRoot.mk D sg))
      exact this.symm.trans (minpoly.aeval _ _))
  refine ⟨_, D', minpoly.monic (IsIntegral.of_finite _ _), (minpoly.natDegree_le _).trans ?_, e.symm⟩
  rw [← Module.finrank_mul_finrank B₀ B (AdjoinRoot D), (AdjoinRoot.powerBasis hD).finrank]
  rfl

variable (σ : Split B₀ B I μ)
namespace Split

lemma sg_pos : 0 < σ.sg.natDegree := σ.pos.trans_eq σ.deg.symm
lemma sg_degree : σ.sg.degree = μ := by rw [degree_eq_natDegree σ.monic.ne_zero, σ.deg]
lemma b_deg (u : I) : (σ.b u : B[X]).degree < μ := mem_degreeLT.1 (σ.b u).2
lemma mod_deg (p : B[X]) : (p %ₘ σ.sg).degree < μ := σ.sg_degree ▸ degree_modByMonic_lt p σ.monic

lemma div_deg {p : B[X]} {n : ℕ} (h : p.degree < (μ + n : ℕ)) : (p /ₘ σ.sg).degree < n := by
  rw [deg_lt_iff] at h ⊢
  by_cases h0 : p /ₘ σ.sg = 0
  · exact Or.inl h0
  right
  rw [divByMonic_eq_zero_iff σ.monic, σ.sg_degree, deg_lt_iff, not_or] at h0
  rw [natDegree_divByMonic _ σ.monic, σ.deg]
  have := h.resolve_left h0.1
  omega

lemma digit_eq_zero : ∀ (a : ℕ) (p : B[X]), p.degree < (μ * a : ℕ) → digit σ.sg a p = 0
  | 0, p, h => by
    have : p = 0 := by simpa using h
    simp [digit, this]
  | a + 1, p, h => digit_eq_zero a _ (σ.div_deg (by rwa [mul_add, mul_one, add_comm] at h))

lemma digit_deg : ∀ (a : ℕ) (p : B[X]), (digit σ.sg a p).degree < μ
  | 0, p => σ.mod_deg p
  | a + 1, _ => digit_deg a _

lemma digit_sum : ∀ (H : ℕ) (p : B[X]), p.degree < (μ * H : ℕ) →
    p = ∑ a ∈ range H, digit σ.sg a p * σ.sg ^ a
  | 0, p, h => by simpa using h
  | H + 1, p, h => by
    have := digit_sum H _ (σ.div_deg (n := μ * H) (by rwa [mul_add, mul_one, add_comm] at h))
    rw [sum_range_succ']
    simp only [digit, pow_succ, ← mul_assoc, ← sum_mul, ← this]
    rw [pow_zero, mul_one, add_comm, mul_comm, modByMonic_add_div]

include σ in
lemma deg_lt_mul (p : B[X]) {a : ℕ} (h : p.natDegree < a) : p.degree < (μ * a : ℕ) :=
  (deg_lt_iff _ _).2 (Or.inr (h.trans_le (Nat.le_mul_of_pos_left _ σ.pos)))

/-- apply a linear form to every digit -/
noncomputable def lamOf (l : B[X] →ₗ[B₀] B₀) (p : B[X]) : B₀[X] :=
  ∑ a ∈ range (p.natDegree + 1), monomial a (l (digit σ.sg a p))

variable (l : B[X] →ₗ[B₀] B₀)
lemma coeff_lamOf (p : B[X]) (a : ℕ) : (σ.lamOf l p).coeff a = l (digit σ.sg a p) := by
  simp only [lamOf, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · rw [σ.digit_eq_zero a p (σ.deg_lt_mul p (by omega)), map_zero]

lemma lamOf_add (p q : B[X]) : σ.lamOf l (p + q) = σ.lamOf l p + σ.lamOf l q := by
  ext a; simp [coeff_lamOf, digit_add]

lemma lamOf_C (c : B₀) (p : B[X]) :
    σ.lamOf l (algebraMap B₀ B[X] c * p) = C c * σ.lamOf l p := by
  ext a
  rw [← Algebra.smul_def, coeff_C_mul, coeff_lamOf, coeff_lamOf, ← algebraMap_smul B c p,
    digit_smul, algebraMap_smul, map_smul, smul_eq_mul]

lemma lamOf_sg (p : B[X]) : σ.lamOf l (σ.sg * p) = X * σ.lamOf l p := by
  ext a
  cases a with
  | zero => simp [coeff_lamOf, digit, self_mul_modByMonic σ.monic]
  | succ a => simp [coeff_lamOf, digit, mul_divByMonic_cancel_left _ σ.monic]

lemma lamOf_semi (q : B₀[X]) (p : B[X]) : σ.lamOf l (aeval σ.sg q * p) = q * σ.lamOf l p := by
  induction q using Polynomial.induction_on generalizing p with
  | C c => rw [aeval_C, lamOf_C]
  | add q q' h h' => rw [map_add, add_mul, lamOf_add, h, h', add_mul]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_assoc, h, lamOf_sg]; ring

lemma lamOf_deg {p : B[X]} {H : ℕ} (h : p.degree < (μ * H : ℕ)) : (σ.lamOf l p).degree < H := by
  rw [degree_lt_iff_coeff_zero]
  intro a ha
  rw [coeff_lamOf, σ.digit_eq_zero a p (deg_lt_mono h (Nat.mul_le_mul_left _ ha)), map_zero]

lemma lamOf_low {p : B[X]} (h : p.degree < μ) : σ.lamOf l p = C (l p) := by
  have h1 : (σ.lamOf l p).degree < (1 : ℕ) := σ.lamOf_deg l (by simpa using h)
  rw [eq_C_of_degree_le_zero (p := σ.lamOf l p) (by simpa [Nat.WithBot.lt_one_iff_le_zero] using h1), coeff_lamOf, digit,
    (modByMonic_eq_self_iff σ.monic).2 (σ.sg_degree ▸ h)]

lemma lamOf_sum {ι : Type} (t : Finset ι) (p : ι → B[X]) :
    σ.lamOf l (∑ i ∈ t, p i) = ∑ i ∈ t, σ.lamOf l (p i) :=
  map_sum (AddMonoidHom.mk' (σ.lamOf l) (σ.lamOf_add l)) p t

lemma lamOf_asm (M : B[X]) (f : I → B₀[X]) :
    σ.lamOf l (M * σ.asm f) = ∑ u, f u * σ.lamOf l (M * σ.b u) := by
  rw [asm, mul_sum, lamOf_sum]
  exact sum_congr rfl fun u _ => by rw [← lamOf_semi]; congr 1; ring

lemma exists_coord (u : I) : ∃ l : B[X] →ₗ[B₀] B₀, ∀ f, σ.lamOf l (σ.asm f) = f u := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := (degreeLT B μ).restrictScalars B₀) (σ.b.coord u)
  refine ⟨l, fun f => ?_⟩
  have h : ∀ v, l (σ.b v) = if v = u then 1 else 0 := fun v => by
    have := LinearMap.congr_fun hl (σ.b v)
    refine this.trans ?_
    change σ.b.coord u (σ.b v) = _
    simp [Finsupp.single_apply]
  rw [← one_mul (σ.asm f), lamOf_asm]
  simp only [one_mul, σ.lamOf_low l (σ.b_deg _), h]
  simp [apply_ite C]

lemma asm_inj : Function.Injective σ.asm := fun f g h => funext fun u => by
  obtain ⟨l, hl⟩ := σ.exists_coord u
  rw [← hl f, h, hl]

lemma asm_surj' : ∀ (H : ℕ) (p : B[X]), p.degree < (μ * H : ℕ) → ∃ f, σ.asm f = p
  | 0, p, h => ⟨0, by have : p = 0 := by simpa using h
                      simp [asm, this]⟩
  | H + 1, p, h => by
    obtain ⟨f, hf⟩ := asm_surj' H _ (σ.div_deg (n := μ * H) (by rwa [mul_add, mul_one, add_comm] at h))
    have h0 := congrArg Subtype.val (σ.b.sum_repr ⟨_, mem_degreeLT.2 (σ.mod_deg p)⟩)
    refine ⟨fun u => C (σ.b.repr ⟨_, mem_degreeLT.2 (σ.mod_deg p)⟩ u) + X * f u, ?_⟩
    conv_rhs => rw [← modByMonic_add_div p σ.sg, ← hf]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def] at h0
    simp only [asm, map_add, map_mul, aeval_C, aeval_X, mul_add, sum_add_distrib, mul_sum]
    congr 1
    · exact (sum_congr rfl fun u _ => mul_comm _ _).trans h0
    · exact sum_congr rfl fun u _ => by ring

lemma asm_surj : Function.Surjective σ.asm := fun p =>
  σ.asm_surj' _ p (σ.deg_lt_mul p (Nat.lt_succ_self _))

lemma asm_cmp (p : B[X]) : σ.asm (σ.cmp p) = p := Function.rightInverse_invFun σ.asm_surj p
lemma cmp_asm (f : I → B₀[X]) : σ.cmp (σ.asm f) = f := Function.leftInverse_invFun σ.asm_inj f

lemma cmp_eq (u : I) : ∃ l : B[X] →ₗ[B₀] B₀, ∀ p, σ.cmp p u = σ.lamOf l p := by
  obtain ⟨l, hl⟩ := σ.exists_coord u
  exact ⟨l, fun p => by rw [← hl (σ.cmp p), asm_cmp]⟩

lemma cmp_deg {p : B[X]} {H : ℕ} (h : p.degree < (μ * H : ℕ)) (u : I) :
    (σ.cmp p u).degree < H := by
  obtain ⟨l, hl⟩ := σ.cmp_eq u
  rw [hl]; exact σ.lamOf_deg l h

lemma mul_aeval_deg {p : B[X]} (hp : p.degree < μ) {q : B₀[X]} {H : ℕ} (hq : q.degree < H) :
    (p * aeval σ.sg q).degree < (μ * H : ℕ) := by
  rcases (deg_lt_iff _ _).1 hq with rfl | hq
  · exact (deg_lt_iff _ _).2 (Or.inl (by simp))
  obtain ⟨H, rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  rw [mul_comm p]
  refine deg_mul_lt (d := μ * H) ?_ hp (by rw [mul_add]; omega)
  rw [natDegree_aeval, σ.deg, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

lemma asm_deg {f : I → B₀[X]} {H : ℕ} (h : ∀ u, (f u).degree < H) :
    (σ.asm f).degree < (μ * H : ℕ) := deg_sum_lt _ fun u _ => σ.mul_aeval_deg (σ.b_deg u) (h u)

lemma asmRat_div (m : I → B₀[X]) (N : B₀[X]) :
    σ.asmRat (fun u => rat (m u) / rat N) = rat (σ.asm m) / rat (aeval σ.sg N) := by
  simp only [asmRat, asm, subst_eq σ.sg_pos, map_div₀, substHom_rat, rat, map_sum, map_mul, sum_div,
    mul_div_assoc]

lemma aeval_ne {N : B₀[X]} (h : N ≠ 0) : aeval σ.sg N ≠ 0 := fun e =>
  h (aeval_inj σ.sg_pos (by rw [e, map_zero]))

lemma asmRat_inj : Function.Injective σ.asmRat := by
  intro φ φ' h
  obtain ⟨N, m, hN, hm⟩ := common_denom (Sum.elim φ φ')
  have e : φ = fun u => rat (m (.inl u)) / rat N := funext fun u => hm (.inl u)
  have e' : φ' = fun u => rat (m (.inr u)) / rat N := funext fun u => hm (.inr u)
  rw [e, e', asmRat_div, asmRat_div, div_left_inj' (rat_ne (σ.aeval_ne hN.ne_zero))] at h
  rw [e, e']
  funext u
  rw [congrFun (σ.asm_inj (rat_inj h)) u]

/-- the components of `P_i / D` over one denominator, with degrees -/
lemma components [FiniteDimensional B₀ B] {D : B[X]} (hD : D ≠ 0) {r : ℕ} (hr : D.natDegree ≤ r) :
    ∃ (N : B₀[X]) (D' : B[X]), N.Monic ∧ N.natDegree ≤ Module.finrank B₀ B * r ∧
      D * D' = aeval σ.sg N ∧ (∀ P : B[X],
        rat P / rat D = σ.asmRat fun u => rat (σ.cmp (D' * P) u) / rat N) ∧
      ∀ (H : ℕ) (P : B[X]), P.degree < (μ * H + r : ℕ) →
        ∀ u, (σ.cmp (D' * P) u).degree < (H + Module.finrank B₀ B * r : ℕ) := by
  obtain ⟨N, D', hN, hd, e⟩ := conorm (B₀ := B₀) σ.sg hD
  have hD' : D' ≠ 0 := fun h => σ.aeval_ne hN.ne_zero (by rw [← e, h, mul_zero])
  refine ⟨N, D', hN, hd.trans (Nat.mul_le_mul_left _ hr), e, fun P => ?_, fun H P hP => ?_⟩
  · rw [asmRat_div, asm_cmp, ← e, rat, rat, rat, rat, map_mul, map_mul]
    have := rat_ne hD; have := rat_ne hD'
    field_simp
  · refine σ.cmp_deg (deg_mul_lt le_rfl hP ?_)
    have h1 := congrArg natDegree e
    rw [natDegree_mul hD hD', natDegree_aeval, σ.deg] at h1
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hβ : 0 < Module.finrank B₀ B := Module.finrank_pos
    have h2 := Nat.mul_le_mul_right μ hd
    have h3 : x ≤ μ * (Module.finrank B₀ B * x) :=
      (Nat.le_mul_of_pos_left _ hβ).trans (Nat.le_mul_of_pos_left _ σ.pos)
    nlinarith

lemma asmRat_surj [FiniteDimensional B₀ B] : Function.Surjective σ.asmRat := fun φ => by
  obtain ⟨N, D', -, -, -, h, -⟩ := σ.components φ.denom_ne_zero le_rfl
  exact ⟨_, (h φ.num).symm.trans φ.num_div_denom⟩
end Split
end PolyMultLevels
