import Proof.Weil.Basic
import Proof.Weil.Ideals

/-! # The divisor of zeros of a function `U(x) + V(x) y` -/
namespace HashToGroup.Proof.Weil.Data
open NistP Polynomial Div
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K] [IsAlgClosed K] (d : Data K p)

/-- The cubic. -/
noncomputable def g : K[X] := X ^ 3 + C d.a * X + C d.b

/-- The abscissa, and zero at infinity. -/
def xc : d.P → K
  | .zero => 0
  | .some x _ _ => x

/-- `D` is the multiset of finite zeros of `U + V y`. -/
def IsDiv (U V : K[X]) (D : Multiset d.P) : Prop :=
  Ideal.span {fn d.a d.b U V} = (D.map pid).prod

theorem g_eq : d.g = cub d.a d.b := rfl

theorem isAff_xc {P : d.P} (h : P ≠ 0) : ∃ y, IsAff P (d.xc P) y := by
  obtain ⟨x, y, hn, rfl⟩ := exists_isAff h
  exact ⟨y, hn, rfl⟩

theorem IsDiv.fn_ne {U V : K[X]} {D : Multiset d.P} (hD : d.IsDiv U V D) : fn d.a d.b U V ≠ 0 := by
  intro e
  apply prod_ne_bot D
  rw [← hD, e, Ideal.span_singleton_zero]

theorem map_prod_pid (τ : CR d.a d.b →+* CR d.a d.b) (f : d.P → d.P) {D : Multiset d.P}
    (h : ∀ P ∈ D, (pid P).map τ = pid (f P)) : ((D.map pid).prod).map τ = ((D.map f).map pid).prod := by
  induction D using Multiset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | cons P D ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Ideal.map_mul]
    rw [h P (Multiset.mem_cons_self _ _), ih fun Q hQ => h Q (Multiset.mem_cons_of_mem hQ)]

/-- The conjugation `y ↦ -y`. -/
noncomputable def conj : CR d.a d.b →+* CR d.a d.b :=
  hom (algebraMap K[X] (CR d.a d.b)) (-eta d.a d.b) (by rw [neg_sq, eta_sq])

theorem isDiv_conj {U V : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (hD : d.IsDiv U V D) :
    d.IsDiv U (-V) (D.map Neg.neg) := by
  unfold IsDiv at hD ⊢
  rw [← d.map_prod_pid d.conj Neg.neg, ← hD, Ideal.map_span, Set.image_singleton, conj, hom_fn]
  · rw [fn, map_neg, neg_mul, mul_neg]
  · intro P hP
    obtain ⟨x, y, hA⟩ := exists_isAff (P := P) (fun e => hD0 (e ▸ hP))
    rw [pid_aff hA, pid_aff hA.neg, Ideal.map_span, Set.image_pair, conj, map_sub _ (eta _ _), hom_alg, hom_alg,
      hom_eta]
    have e : -eta d.a d.b - algebraMap K[X] (CR d.a d.b) (C y) =
        -(eta d.a d.b - algebraMap K[X] (CR d.a d.b) (C (-y))) := by
      rw [C_neg, map_neg]; ring
    rw [e, Ideal.span_pair_neg]

theorem prod_neg_mul {D : Multiset d.P} (hD0 : 0 ∉ D) :
    (D.map pid).prod * ((D.map Neg.neg).map pid).prod =
      Ideal.span {algebraMap K[X] (CR d.a d.b) (D.map (fun P => X - C (d.xc P))).prod} := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons P D ih =>
    obtain ⟨y, hA⟩ := d.isAff_xc (P := P) (fun e => hD0 (e ▸ Multiset.mem_cons_self _ _))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [map_mul, ← Ideal.span_singleton_mul_span_singleton, ← ih fun m => hD0 (Multiset.mem_cons_of_mem m),
      ← neg_mul_pid hA]
    ring

theorem span_roots (s : Multiset K) : ∃ E : Multiset d.P, 0 ∉ E ∧
    Ideal.span {algebraMap K[X] (CR d.a d.b) (s.map (fun x => X - C x)).prod} = (E.map pid).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons x s ih =>
    obtain ⟨E, hE, e⟩ := ih
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + d.a * x + d.b) (n := 2) (by norm_num)
    have hA : IsAff (a := d.a) (b := d.b) (.some x y (d.nonsingular_of_eq hy)) x y := ⟨_, rfl⟩
    generalize WeierstrassCurve.Affine.Point.some x y (d.nonsingular_of_eq hy) = P at hA
    refine ⟨(-P) ::ₘ P ::ₘ E, ?_, ?_⟩
    · simp only [Multiset.mem_cons, not_or]
      exact ⟨hA.neg.ne_zero.symm, hA.ne_zero.symm, hE⟩
    · simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [map_mul, ← Ideal.span_singleton_mul_span_singleton, e, ← mul_assoc, neg_mul_pid hA]

theorem alg_inj : Function.Injective (algebraMap K[X] (CR d.a d.b)) := FaithfulSMul.algebraMap_injective _ _

theorem unit_C {l : K} (hl : l ≠ 0) : IsUnit (algebraMap K[X] (CR d.a d.b) (C l)) :=
  (isUnit_C.2 hl.isUnit).map _

theorem exists_isDiv {U V : K[X]} (h : U ≠ 0 ∨ V ≠ 0) : ∃ D, 0 ∉ D ∧ d.IsDiv U V D := by
  have h1 : fn d.a d.b U V ≠ 0 := fun e => h.elim (· (fn_eq_zero e).1) (· (fn_eq_zero e).2)
  have h2 : fn d.a d.b U (-V) ≠ 0 := fun e => h.elim (· (fn_eq_zero e).1) (· (neg_eq_zero.1 (fn_eq_zero e).2))
  have h3 := fn_mul_conj (a := d.a) (b := d.b) U V
  set N := U ^ 2 - cub d.a d.b * V ^ 2
  have hN : N ≠ 0 := fun e => mul_ne_zero h1 h2 (by rw [h3, e, map_zero])
  obtain ⟨E, hE, e⟩ := d.span_roots N.roots
  have h4 : N = C N.leadingCoeff * (N.roots.map (fun x => X - C x)).prod :=
    (IsAlgClosed.splits N).eq_prod_roots
  refine factor hE (J := Ideal.span {fn d.a d.b U (-V)}) ?_
  rw [Ideal.span_singleton_mul_span_singleton, h3, ← e]
  conv_lhs => rw [h4, map_mul]
  exact Ideal.span_singleton_mul_left_unit (d.unit_C (leadingCoeff_ne_zero.2 hN)) _

theorem isDiv_unique {U V : K[X]} {D E : Multiset d.P} (hD0 : 0 ∉ D) (hE0 : 0 ∉ E)
    (hD : d.IsDiv U V D) (hE : d.IsDiv U V E) : D = E := by
  unfold IsDiv at hD hE
  exact prod_inj hD0 hE0 (by rw [← hD, ← hE])

theorem isDiv_ne_zero {U V : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (hD : d.IsDiv U V D) : U ≠ 0 ∨ V ≠ 0 := by
  by_cases hU : U = 0
  · refine Or.inr fun hV => IsDiv.fn_ne d hD ?_
    rw [hU, hV, fn, map_zero, zero_mul, add_zero]
  · exact Or.inl hU

theorem isDiv_sum {U V : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (hD : d.IsDiv U V D) : D.sum = 0 :=
  (sum_eq_zero_iff D).2 ⟨_, hD.fn_ne, hD.symm⟩

theorem isDiv_norm {U V : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (hD : d.IsDiv U V D) :
    U ^ 2 - d.g * V ^ 2 = C (U ^ 2 - d.g * V ^ 2).leadingCoeff * (D.map (fun P => X - C (d.xc P))).prod := by
  have h := d.prod_neg_mul hD0
  rw [← hD, ← d.isDiv_conj hD0 hD, Ideal.span_singleton_mul_span_singleton, fn_mul_conj,
    Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨l, -, e⟩ := unit_const u.isUnit
  rw [e, ← map_mul] at hu
  have h2 := d.alg_inj hu
  have hm : (D.map (fun P => X - C (d.xc P))).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun P _ => monic_X_sub_C _
  rw [g_eq, ← h2, leadingCoeff_mul, hm.leadingCoeff, leadingCoeff_C, one_mul, mul_comm]

theorem exists_fun {D : Multiset d.P} (hD0 : 0 ∉ D) (hs : D.sum = 0) : ∃ U V, d.IsDiv U V D := by
  obtain ⟨f, -, e⟩ := (sum_eq_zero_iff D).1 hs
  obtain ⟨U, V, rfl⟩ := exists_fn f
  exact ⟨U, V, e.symm⟩

theorem isDiv_scalar {U V U' V' : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (h : d.IsDiv U V D) (h' : d.IsDiv U' V' D) :
    ∃ l : K, l ≠ 0 ∧ U' = C l * U ∧ V' = C l * V := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 (h.trans h'.symm)
  obtain ⟨l, hl, e⟩ := unit_const u.isUnit
  rw [e, mul_comm, ← fn_C_mul] at hu
  exact ⟨l, hl, fn_inj hu.symm⟩

theorem isDiv_smul {U V : K[X]} {D : Multiset d.P} (h : d.IsDiv U V D) {l : K} (hl : l ≠ 0) :
    d.IsDiv (C l * U) (C l * V) D := by
  unfold IsDiv at h ⊢
  rw [fn_C_mul, Ideal.span_singleton_mul_left_unit (d.unit_C hl), h]

theorem mem_isDiv {U V : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (hD : d.IsDiv U V D) {P : d.P} {x y : K}
    (hP : IsAff P x y) : P ∈ D ↔ U.eval x + V.eval x * y = 0 := by
  rw [← prod_le_pid hP.ne_zero hD0, ← hD, Ideal.span_singleton_le_iff_mem, fn_mem_pid hP]

/-- Frobenius on the coefficients. -/
noncomputable def frR : CR d.a d.b →+* CR d.a d.b :=
  hom ((algebraMap K[X] (CR d.a d.b)).comp (mapRingHom (frobenius K p))) (eta d.a d.b) (by
    rw [eta_sq, RingHom.comp_apply]
    congr 1
    simp [cub, frobenius_def, d.ha, d.hb])

theorem isDiv_fr {U V : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (hD : d.IsDiv U V D) :
    d.IsDiv (U.map (frobenius K p)) (V.map (frobenius K p)) (D.map d.fr) := by
  unfold IsDiv at hD ⊢
  rw [← d.map_prod_pid d.frR d.fr, ← hD, Ideal.map_span, Set.image_singleton, frR, hom_fn]
  · rfl
  · intro P hP
    obtain ⟨x, y, hA⟩ := exists_isAff (P := P) (fun e => hD0 (e ▸ hP))
    have hB : IsAff (d.fr P) (frobenius K p x) (frobenius K p y) := isAff_mapFun _ _ _ hA
    rw [pid_aff hA, pid_aff hB, Ideal.map_span, Set.image_pair, frR, map_sub _ (eta _ _), hom_alg, hom_alg,
      hom_eta]
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_sub, map_X, map_C]

end HashToGroup.Proof.Weil.Data
