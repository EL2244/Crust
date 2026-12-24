import DeepPinDefinitions

/-! Duality and rank lemmas, and the theorem pinBound. -/
open Polynomial Finset Module
namespace DeepPin
set_option linter.unusedSectionVars false
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]

noncomputable def Z (x : ι → F) (S : Finset ι) : F[X] := ∏ s ∈ S, (X - C (x s))
noncomputable def P (x : ι → F) (S : Finset ι) : (ι → F) →ₗ[F] F[X] where
  toFun l := ∑ s ∈ S, C (l s) * Z x (S.erase s)
  map_add' a b := by simp [add_mul, sum_add_distrib]
  map_smul' c a := by simp [smul_eq_C_mul, mul_sum, mul_assoc]

variable {x : ι → F} {κ : ℕ} {S E : Finset ι}
lemma Tr.mono (h : Tr x E) (hs : S ⊆ E) : Tr x S := Set.InjOn.mono (coe_subset.2 hs) h
lemma Z_monic : (Z x S).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
lemma Z_deg : (Z x S).natDegree = S.card := by
  unfold Z; rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
lemma Z_erase {s} (h : s ∈ S) : Z x S = (X - C (x s)) * Z x (S.erase s) :=
  (mul_prod_erase _ (fun s => X - C (x s)) h).symm
lemma Z_root {s} (h : s ∈ S) : (Z x S).eval (x s) = 0 := by simp [Z_erase h]
lemma Z_ne (hS : Tr x S) {s} (h : s ∈ S) : (Z x (S.erase s)).eval (x s) ≠ 0 := by
  unfold Z; rw [eval_prod]
  refine prod_ne_zero_iff.2 fun a ha => ?_
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun e => (mem_erase.1 ha).1 (hS h (mem_erase.1 ha).2 e).symm
lemma Z_dvd (hS : Tr x S) {b : F[X]} (h : ∀ s ∈ S, b.eval (x s) = 0) : Z x S ∣ b :=
  Finset.prod_dvd_of_coprime (fun _ ha _ hb e => isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero_of_ne fun h => e (hS ha hb h)).isUnit) fun s hs => dvd_iff_isRoot.2 (h s hs)

lemma P_eval {s} (h : s ∈ S) (l : ι → F) :
    (P x S l).eval (x s) = l s * (Z x (S.erase s)).eval (x s) := by
  show eval _ (∑ s ∈ S, _) = _
  rw [eval_finsetSum, sum_eq_single s]
  · simp
  · intro b _ e
    rw [eval_mul, Z_root (mem_erase.2 ⟨e.symm, h⟩), mul_zero]
  · exact fun h' => absurd h h'

lemma P_coeff {l} (hl : l ∈ dual x κ S) {n} (hn : S.card ≤ n + κ) : (P x S l).coeff n = 0 := by
  show coeff (∑ s ∈ S, _) _ = _
  have e : ∀ s ∈ S, (C (l s) * Z x (S.erase s)).coeff n =
      ∑ i ∈ Icc (n+1) S.card, l s * x s ^ (i - (n+1)) * (Z x S).coeff i := fun s hs => by
    have : Z x (S.erase s) = Z x S /ₘ (X - C (x s)) := by
      rw [Z_erase hs, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    rw [coeff_C_mul, this, coeff_divByMonic_X_sub_C, Z_deg, mul_sum]
    simp only [mul_assoc]
  rw [finsetSum_coeff, sum_congr rfl e, sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have h := hl.2 (i - (n+1)) (by have := mem_Icc.1 hi; omega)
  rw [← sum_subset (subset_univ S) fun s _ hs => by simp [hl.1 s hs]] at h
  rw [← sum_mul, h, zero_mul]

lemma P_deg {l} (hl : l ∈ dual x κ S) {m} (hm : S.card ≤ κ + m + 1) : (P x S l).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ h => P_coeff hl (by omega)

lemma P_sub (h : S ⊆ E) {l : ι → F} (hl : ∀ s, s ∉ S → l s = 0) :
    P x E l = Z x (E \ S) * P x S l := by
  show (∑ s ∈ E, _) = _ * (∑ s ∈ S, _)
  rw [← sum_subset h fun s _ hs => by simp [hl s hs], mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have : Z x (E.erase s) = Z x (E \ S) * Z x (S.erase s) := by
    unfold Z
    rw [← prod_sdiff (erase_subset_erase s h)]
    congr 2
    ext a; simp only [mem_sdiff, mem_erase]
    constructor
    · tauto
    · exact fun h => ⟨⟨fun e => h.2 (e ▸ hs), h.1⟩, fun h' => h.2 h'.2⟩
  rw [this]; ring

lemma dual_rank (hS : Tr x S) {m} (hm : S.card ≤ κ + m) : finrank F (dual x κ S) ≤ m := by
  let f : dual x κ S →ₗ[F] (Fin m → F) :=
    LinearMap.pi fun i => lcoeff F i ∘ₗ P x S ∘ₗ (dual x κ S).subtype
  have : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro l h
    have h0 : P x S l = 0 := by
      ext n
      by_cases hn : n < m
      · exact congrFun h ⟨n, hn⟩
      · exact P_coeff l.2 (by omega)
    ext s
    by_cases hs : s ∈ S
    · have := P_eval (x := x) hs l
      rw [h0, eval_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Z_ne hS hs)
    · exact l.2.1 s hs
  simpa using LinearMap.finrank_le_finrank_of_injective this

lemma interp (hS : Tr x S) (a : F) : ∃ c : ι → F, (∀ s, s ∉ S → c s = 0) ∧
    ∀ t < S.card, ∑ s, c s * x s ^ t = a ^ t := by
  refine ⟨fun s => if s ∈ S then (Lagrange.basis S x s).eval a else 0, fun s h => by simp [h],
    fun t ht => ?_⟩
  have := congrArg (eval a) (Lagrange.eq_interpolate (f := X ^ t) hS
    (by rw [degree_X_pow]; exact_mod_cast ht))
  simp only [Lagrange.interpolate_apply, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, this]
  simp only [mul_comm]

lemma interp_poly {A : Type} [CommRing A] [Algebra F A] {c : ι → F} {a : F} {N : ℕ}
    (h : ∀ t < N, ∑ s, c s * x s ^ t = a ^ t) (f : A[X]) (hf : ∀ n, N ≤ n → f.coeff n = 0) :
    ∑ s, c s • f.eval (algebraMap F A (x s)) = f.eval (algebraMap F A a) := by
  simp only [eval_eq_sum, Polynomial.sum, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n < N := by by_contra h'; exact mem_support_iff.1 hn (hf n (by omega))
  rw [← map_pow, ← h n hn', map_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]; ring

lemma dual_mono (h : S ⊆ E) : dual x κ S ≤ dual x κ E :=
  fun _ hl => ⟨fun s hs => hl.1 s fun h' => hs (h h'), hl.2⟩

lemma ex_dual (hS : Tr x S) (hκ : κ ≤ S.card) {y} (hy : y ∉ S) :
    ∃ μ ∈ dual x κ (insert y S), μ y = 1 := by
  obtain ⟨c, h1, h2⟩ := interp hS (x y)
  refine ⟨Pi.single y 1 - c, ⟨fun s hs => ?_, fun t ht => ?_⟩, by simp [h1 y hy]⟩
  · simp only [mem_insert, not_or] at hs
    simp [h1 s hs.2, hs.1]
  · simp [sub_mul, h2 t (by omega), Pi.single_apply]

lemma decomp (μ : ι → ι → F) (hμ : ∀ y ∈ E \ S, μ y ∈ dual x κ (insert y S) ∧ μ y y = 1) {l}
    (hl : l ∈ dual x κ E) : l - ∑ y ∈ E \ S, l y • μ y ∈ dual x κ S := by
  have h : l - ∑ y ∈ E \ S, l y • μ y ∈ dual x κ univ :=
    sub_mem (dual_mono (subset_univ _) hl) (Submodule.sum_mem _ fun y hy =>
      Submodule.smul_mem _ _ (dual_mono (subset_univ _) (hμ y hy).1))
  refine ⟨fun s hs => ?_, h.2⟩
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single s]
  · by_cases h : s ∈ E
    · simp [(hμ s (mem_sdiff.2 ⟨h, hs⟩)).2]
    · simp [hl.1 s h]
  · intro b hb e
    rw [(hμ b hb).1.1 s (by simp [hs, e.symm]), mul_zero]
  · intro h
    rw [hl.1 s fun h' => h (mem_sdiff.2 ⟨h', hs⟩), zero_mul]

section
variable {A : Type} [AddCommGroup A] [Module F A] {W : ι → A}
local notation "L" => Fintype.linearCombination F W
lemma I_mono (h : S ⊆ E) : I x κ W S ≤ I x κ W E := Submodule.map_mono (dual_mono h)

lemma extend (h : ∀ y ∈ E \ S, ∃ μ ∈ dual x κ (insert y S), μ y = 1 ∧ L μ ∈ I x κ W S) :
    I x κ W E ≤ I x κ W S := by
  choose! μ h1 h2 h3 using h
  rintro _ ⟨l, hl, rfl⟩
  have := decomp μ (fun y hy => ⟨h1 y hy, h2 y hy⟩) hl
  rw [← sub_add_cancel l (∑ y ∈ E \ S, l y • μ y), map_add, map_sum]
  refine add_mem ⟨_, this, rfl⟩ (Submodule.sum_mem _ fun y hy => ?_)
  rw [map_smul]; exact Submodule.smul_mem _ _ (h3 y hy)

lemma I_rank (hS : Tr x S) {m} (hm : S.card ≤ κ + m) : finrank F (I x κ W S) ≤ m :=
  (Submodule.finrank_map_le _ _).trans (dual_rank hS hm)

lemma greedy [FiniteDimensional F A] (hE : Tr x E) (hS : S ⊆ E) (hc : S.card = κ) :
    ∀ m ≤ finrank F (I x κ W E), ∃ T ⊆ E, S ⊆ T ∧ T.card = κ + m ∧ m ≤ finrank F (I x κ W T)
  | 0, _ => ⟨S, hS, Subset.rfl, hc, Nat.zero_le _⟩
  | m+1, hm => by
    obtain ⟨T, h1, h2, h3, h4⟩ := greedy hE hS hc m (by omega)
    by_contra hno
    have : I x κ W E ≤ I x κ W T := extend fun y hy => by
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      obtain ⟨μ, a, b⟩ := ex_dual (κ := κ) (hE.mono h1) (by omega) hy2
      refine ⟨μ, a, b, ?_⟩
      have e : I x κ W T = I x κ W (insert y T) :=
        Submodule.eq_of_le_of_finrank_le (I_mono (subset_insert _ _)) (by
          by_contra h
          exact hno ⟨insert y T, insert_subset hy1 h1, h2.trans (subset_insert _ _),
            by rw [card_insert_of_notMem hy2]; omega, by omega⟩)
      rw [e]; exact ⟨μ, a, rfl⟩
    have a := Submodule.finrank_mono this
    have b := I_rank (W := W) (hE.mono h1) h3.le
    omega

lemma ker_zero (hS : Tr x S) {m} (hm : S.card ≤ κ + m) (h : m ≤ finrank F (I x κ W S)) {l}
    (hl : l ∈ dual x κ S) (h0 : L l = 0) : l = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (L ∘ₗ (dual x κ S).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h1
  have h2 := dual_rank hS hm
  have h3 : LinearMap.ker (L ∘ₗ (dual x κ S).subtype) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by unfold I at h; omega)
  have : (⟨l, hl⟩ : dual x κ S) ∈ LinearMap.ker (L ∘ₗ (dual x κ S).subtype) := h0
  rw [h3, Submodule.mem_bot] at this
  exact congrArg Subtype.val this
end

variable {v : ι → R → F}
lemma pg_eq (l : ι → F) : pg x v S l = (P x S l, fun i => P x S fun s => l s * v s i) := rfl
lemma mem_Ag {π : PG F R} {s} :
    s ∈ Ag x v π ↔ ∀ i, π.1.eval (x s) * v s i = (π.2 i).eval (x s) := by simp [Ag]
lemma nrm_le {π : PG F R} {m} :
    nrm κ π ≤ m ↔ π.1.natDegree ≤ m ∧ ∀ i, (π.2 i).natDegree ≤ κ + m := by
  simp [nrm, add_comm]
lemma Red.ne {π : PG F R} (h : Red π) {s} (hs : s ∈ Ag x v π) : π.1.eval (x s) ≠ 0 := by
  obtain ⟨-, a, b, e⟩ := h
  intro h0
  have := congrArg (eval (x s)) e
  simp [eval_finsetSum, ← mem_Ag.1 hs, h0] at this
lemma pg_Ag (l : ι → F) : S ⊆ Ag x v (pg x v S l) := fun s hs => mem_Ag.2 fun i => by
  simp only [pg_eq, P_eval hs]; ring
lemma pg_nrm {l} (hl : l ∈ dual x κ S) {m} (hm : S.card ≤ κ + m + 1) : nrm κ (pg x v S l) ≤ m :=
  nrm_le.2 ⟨P_deg hl hm, fun i => P_deg (κ := 0) (l := fun s => l s * v s i)
    ⟨fun s hs => by simp [hl.1 s hs], by simp⟩ (by omega)⟩

lemma reduce (π : PG F R) (h : π.1 ≠ 0) :
    ∃ d, ∃ π' : PG F R, Red π' ∧ π.1 = d * π'.1 ∧ ∀ i, π.2 i = d * π'.2 i := by
  let f : Option R → F[X] := fun o => o.elim π.1 π.2
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range f))).principal
  have h1 : ∀ o, d ∣ f o := fun o => Ideal.mem_span_singleton.1 (by
    change f o ∈ Submodule.span _ _; rw [← hd]; exact Ideal.subset_span ⟨o, rfl⟩)
  choose k hk using h1
  have h2 : d ∈ Ideal.span (Set.range f) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h2
  have e0 : π.1 = d * k none := hk none
  have hd0 : d ≠ 0 := fun e => h (by rw [e0, e, zero_mul])
  have hk0 : k none ≠ 0 := fun e => h (by rw [e0, e, mul_zero])
  have hu : C (k none).leadingCoeff * C (k none).leadingCoeff⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hk0), C_1]
  have h1 : ∑ o, c o * k o = 1 := mul_left_cancel₀ hd0 (by
    rw [mul_sum, mul_one]; refine Eq.trans (sum_congr rfl fun o _ => ?_) hc; rw [hk o]; ring)
  set u := C (k none).leadingCoeff
  set w := C (k none).leadingCoeff⁻¹
  refine ⟨d * u, (k none * w, fun i => k (some i) * w), ⟨monic_mul_leadingCoeff_inv hk0,
    c none * u, fun i => c (some i) * u, ?_⟩, ?_, fun i => ?_⟩
  · rw [← h1, Fintype.sum_option]
    congr 1
    · linear_combination (c none * k none) * hu
    · exact sum_congr rfl fun i _ => by linear_combination (c (some i) * k (some i)) * hu
  · linear_combination e0 - (d * k none) * hu
  · have e : π.2 i = d * k (some i) := hk (some i)
    linear_combination e - (d * k (some i)) * hu

section
variable {A : Type} [CommRing A] [Algebra F A] {W : ι → A} {Θ Y : A} {Φ : R → A}
noncomputable def Dl (Θ : A) (Φ : R → A) (Y : A) (π : PG F R) : A :=
  ∑ i, Φ i * aeval Θ (π.2 i) - Y * aeval Θ π.1

lemma Dl_pg (hW : ∀ s, W s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y) {l : ι → F}
    (hl : ∀ s, s ∉ S → l s = 0) :
    Dl Θ Φ Y (pg x v S l) = - aeval Θ (Z x S) * ∑ s, l s • W s := by
  rw [← sum_subset (subset_univ S) fun s _ hs => by simp [hl s hs]]
  show ∑ i, Φ i * aeval Θ (∑ s ∈ S, C (l s * v s i) * Z x (S.erase s)) -
    Y * aeval Θ (∑ s ∈ S, C (l s) * Z x (S.erase s)) = _
  simp only [map_sum, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  have h := hW s
  rw [Z_erase hs]
  simp only [map_mul, map_sub, aeval_C, aeval_X, Algebra.smul_def] at h ⊢
  have e : ∑ i, Φ i * (algebraMap F A (l s) * algebraMap F A (v s i) * aeval Θ (Z x (S.erase s))) =
      algebraMap F A (l s) * aeval Θ (Z x (S.erase s)) * ∑ i, algebraMap F A (v s i) * Φ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  linear_combination (-(algebraMap F A (l s) * aeval Θ (Z x (S.erase s)))) * h

lemma Z_unit (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) : IsUnit (aeval Θ (Z x S)) := by
  unfold Z; rw [map_prod]
  refine IsUnit.prod_iff.2 fun s _ => ?_
  simpa using (hU (x s)).neg

lemma canon (hW : ∀ s, W s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y)
    (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) {π : PG F R} (hπ : Red π) {h0 : F[X]} (hh : h0 ≠ 0)
    (ha : aeval Θ h0 * Dl Θ Φ Y π = 0) (hS : Tr x S) (hA : S ⊆ Ag x v π)
    (hc : κ + nrm κ π + h0.natDegree ≤ S.card) {y} (hy : y ∈ Ag x v π) (hy' : y ∉ S) :
    ∃ μ ∈ dual x κ (insert y S), μ y = 1 ∧ ∑ s, μ s • W s = 0 := by
  obtain ⟨h, e, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 hh (x y)
  have hd : h.natDegree ≤ h0.natDegree := natDegree_le_of_dvd (Dvd.intro_left _ e.symm) hh
  have ha' : aeval Θ h * Dl Θ Φ Y π = 0 := by
    rw [e, map_mul, map_pow, mul_assoc] at ha
    refine (IsUnit.mul_right_eq_zero (IsUnit.pow _ ?_)).1 ha
    simpa using (hU (x y)).neg
  have hQ : (h * π.1).eval (x y) ≠ 0 := by
    rw [eval_mul]; exact mul_ne_zero (fun e => hnd (dvd_iff_isRoot.2 e)) (hπ.ne hy)
  obtain ⟨n1, n2⟩ := nrm_le.1 (le_refl (nrm κ π))
  set N : A[X] := h.map (algebraMap F A) *
    (∑ i, C (Φ i) * (π.2 i).map (algebraMap F A) - C Y * π.1.map (algebraMap F A)) with hN
  have N0 : N.IsRoot Θ := by
    simpa [hN, IsRoot, eval_finsetSum, eval_map_algebraMap, Dl] using ha'
  have Nd : N.natDegree ≤ S.card := by
    refine natDegree_mul_le.trans (le_trans (add_le_add natDegree_map_le
      ((natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (n2 i)))
        ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by omega)))))) (by omega))
  have Gv : ∀ s ∈ Ag x v π, (N /ₘ (X - C Θ)).eval (algebraMap F A (x s)) =
      (h * π.1).eval (x s) • W s := fun s hs => by
    have := congrArg (eval (algebraMap F A (x s))) (mul_divByMonic_eq_iff_isRoot.2 N0)
    rw [eval_mul, eval_sub, eval_X, eval_C] at this
    refine (hU (x s)).mul_left_cancel (this.trans ?_)
    rw [mul_smul_comm, mul_comm _ (W s), hW]
    simp only [hN, eval_mul, eval_sub, eval_finsetSum, eval_C, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, ← mem_Ag.1 hs, map_mul, Algebra.smul_def, mul_sub,
      mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  obtain ⟨c, c1, c2⟩ := interp hS (x y)
  have i1 := interp_poly c2 (N /ₘ (X - C Θ)) fun n hn => by
    rw [coeff_divByMonic_X_sub_C, Icc_eq_empty (by omega), sum_empty]
  set Q := h * π.1 with hQd
  refine ⟨Pi.single y 1 - fun s => (Q.eval (x y))⁻¹ * (c s * Q.eval (x s)),
    ⟨fun s hs => ?_, fun t ht => ?_⟩, by simp [c1 y hy'], ?_⟩
  · simp only [mem_insert, not_or] at hs
    simp [c1 s hs.2, hs.1]
  · have i2 := interp_poly (A := F) c2 (Q * X ^ t) fun n hn => coeff_eq_zero_of_natDegree_lt (by
      have a := natDegree_mul_le (p := Q) (q := X ^ t)
      have b : Q.natDegree ≤ _ := natDegree_mul_le
      rw [natDegree_X_pow] at a; omega)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, eval_mul, eval_pow, eval_X] at i2
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, i2, Pi.single_apply]
    simp [hQ]
  · have : ∑ s, (c s * Q.eval (x s)) • W s = Q.eval (x y) • W y := by
      rw [← Gv y hy, ← i1]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ S
      · rw [Gv s (hA hs), mul_smul]
      · simp [c1 s hs]
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, mul_smul _ (_ * _), ← smul_sum, this,
      Pi.single_apply]
    simp [smul_smul, hQ]

lemma Gen.unit {D} (h : Gen F Θ D) (hD : 2 ≤ D) (a : F) : IsUnit (algebraMap F A a - Θ) := by
  have := (h (X - C a) (X_sub_C_ne_zero a) (by simp; omega)).neg
  simpa using this
lemma quo_mul {a : F} (h : IsUnit (algebraMap F A a - Θ)) (w : R → F) :
    quo Θ Φ Y a w * (algebraMap F A a - Θ) = ∑ i, w i • Φ i - Y := by
  rw [quo, mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]
end
theorem pinBound {K0 B : Type} [Field K0] [Algebra F K0] [FiniteDimensional F K0]
    [CommRing B] [Algebra F B] [FiniteDimensional F B]
    (x : ι → F) (v : ι → R → F) (κ t t0 D' : ℕ) (ξ : K0) (φ : R → K0) (y0 : K0)
    (θ : B) (ψ : R → B) (y : B) (hξ : Gen F ξ t) (ht : 2 ≤ t) (hθ : Gen F θ D') (hD : 2 ≤ D')
    (ht0 : t0 ≤ t) (E : Finset ι) (hE : Tr x E) (ha : κ + t0 ≤ E.card)
    (W : ι → K0 × B) (hW : W = Wd x v ξ φ y0 θ ψ y) :
    (∀ S ⊆ E, S.card = κ → ∃ T ⊆ E, T.card = t0 ∧ t0 ≤ finrank F (I x κ W (S ∪ T))) ∨
    (∃ ρ < t0, ∃ S0 ⊆ E, S0.card = κ + ρ ∧ ρ ≤ finrank F (I x κ W S0) ∧
      ∃ s s', s ≠ s' ∧ ∃ π ∈ Fam x v κ S0 s, ∃ π' ∈ Fam x v κ S0 s',
        (∃ i, aeval ξ (cross π π' i) ≠ 0) ∧ ∑ i, φ i * aeval ξ (cross π π' i) = 0) ∨
    (∃ π : PG F R, ∃ U ⊆ E, Red π ∧ E \ U ⊆ Ag x v π ∧ Fit ξ φ y0 π ∧ Ker x v κ W E π ∧
      I x κ W (Ag x v π ∪ U) = I x κ W E ∧ finrank F (I x κ W E) < t0 ∧
      nrm κ π + U.card ≤ finrank F (I x κ W E) ∧
      (¬ Fit θ ψ y π → nrm κ π + U.card + D' ≤ finrank F (I x κ W E))) := by
  have U1 := hξ.unit ht
  have U2 := hθ.unit hD
  have hU : ∀ a, IsUnit (algebraMap F (K0 × B) a - (ξ, θ)) := fun a =>
    Prod.isUnit_iff.2 ⟨U1 a, U2 a⟩
  have hWm : ∀ s, W s * (algebraMap F (K0 × B) (x s) - (ξ, θ)) =
      ∑ i, v s i • (φ i, ψ i) - (y0, y) := fun s => by
    subst hW
    ext
    · simpa [Wd, Prod.fst_sum] using quo_mul (U1 (x s)) (v s)
    · simpa [Wd, Prod.snd_sum] using quo_mul (U2 (x s)) (v s)
  have av : ∀ f : F[X], aeval (ξ, θ) f = (aeval ξ f, aeval θ f) := fun f =>
    Prod.ext (aeval_algHom_apply (AlgHom.fst F K0 B) (ξ, θ) f).symm
      (aeval_algHom_apply (AlgHom.snd F K0 B) (ξ, θ) f).symm
  have dv : ∀ π : PG F R, Dl (ξ, θ) (fun i => (φ i, ψ i)) (y0, y) π = (Dl ξ φ y0 π, Dl θ ψ y π) := fun π => by
    ext <;> simp [Dl, av, Prod.fst_sum, Prod.snd_sum]
  have LL : ∀ l, Fintype.linearCombination F W l = ∑ s, l s • W s := fun l =>
    Fintype.linearCombination_apply _ _ _
  clear hW
  set ρ := finrank F (I x κ W E) with hρ
  by_cases hf : t0 ≤ ρ
  · left
    intro S hS hc
    obtain ⟨T, a, b, c, d⟩ := greedy (W := W) hE hS hc t0 hf
    exact ⟨T \ S, sdiff_subset.trans a, by rw [card_sdiff_of_subset b]; omega,
      by rwa [union_sdiff_of_subset b]⟩
  right
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (s := E) (n := κ) (by omega)
  obtain ⟨S0, s1, -, s3, s4⟩ := greedy (W := W) hE hS hc ρ le_rfl
  have hI : I x κ W S0 = I x κ W E := Submodule.eq_of_le_of_finrank_le (I_mono s1) s4
  have T0 := hE.mono s1
  have hl : ∀ s ∈ E \ S0, ∃ l ∈ dual x κ (insert s S0), l s = 1 ∧ ∑ s, l s • W s = 0 := by
    intro s hs
    obtain ⟨a, b⟩ := mem_sdiff.1 hs
    obtain ⟨μ, c, d⟩ := ex_dual (κ := κ) T0 (by omega) b
    obtain ⟨ν, e, f⟩ : Fintype.linearCombination F W μ ∈ I x κ W S0 := by
      rw [hI]; exact ⟨μ, dual_mono (insert_subset a s1) c, rfl⟩
    exact ⟨μ - ν, sub_mem c (dual_mono (subset_insert _ _) e), by simp [d, e.1 s b],
      by rw [← LL, map_sub, f, sub_self]⟩
  choose! l l1 l2 l3 using hl
  set c : ι → F := fun s => (Z x ((insert s S0).erase s)).eval (x s)
  have Ts : ∀ s ∈ E \ S0, Tr x (insert s S0) := fun s hs =>
    hE.mono (insert_subset (mem_sdiff.1 hs).1 s1)
  have c0 : ∀ s ∈ E \ S0, c s ≠ 0 := fun s hs => Z_ne (Ts s hs) (mem_insert_self _ _)
  set π : ι → PG F R := fun s => pg x v (insert s S0) ((c s)⁻¹ • l s) with hπ
  have hn : ∀ s ∈ E \ S0, nrm κ (π s) ≤ ρ := fun s hs => pg_nrm (Submodule.smul_mem _ _ (l1 s hs))
    (by rw [card_insert_of_notMem (mem_sdiff.1 hs).2]; omega)
  have hF : ∀ s ∈ E \ S0, π s ∈ Fam x v κ S0 s := fun s hs =>
    ⟨(mem_sdiff.1 hs).2, Ts s hs, by have := hn s hs; omega, pg_Ag _, by
      refine (P_eval (mem_insert_self _ _) _).trans ?_
      simp only [Pi.smul_apply, l2 s hs, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (c0 s hs)⟩
  have hD0 : ∀ s ∈ E \ S0, Dl (ξ, θ) (fun i => (φ i, ψ i)) (y0, y) (π s) = 0 := fun s hs => by
    rw [hπ, Dl_pg hWm (Submodule.smul_mem _ _ (l1 s hs)).1, ← LL, map_smul, LL, l3 s hs]; simp
  by_cases hsp : ∃ s ∈ E \ S0, ∃ s' ∈ E \ S0, ∃ i, aeval ξ (cross (π s) (π s') i) ≠ 0
  · left
    obtain ⟨s, hs, s', hs', i, hi⟩ := hsp
    refine ⟨ρ, by omega, S0, s1, s3, s4, s, s', ?_, _, hF s hs, _, hF s' hs', ⟨i, hi⟩, ?_⟩
    · rintro rfl; simp [cross] at hi
    · have a := congrArg Prod.fst ((dv _).symm.trans (hD0 s hs))
      have b := congrArg Prod.fst ((dv _).symm.trans (hD0 s' hs'))
      simp only [Dl, Prod.fst_zero] at a b
      simp only [cross, map_sub, map_mul, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
      linear_combination aeval ξ (π s').1 * a - aeval ξ (π s).1 * b
  right
  push Not at hsp
  have hcr : ∀ s ∈ E \ S0, ∀ s' ∈ E \ S0, ∀ i, cross (π s) (π s') i = 0 := by
    intro s hs s' hs' i
    obtain ⟨b, hb⟩ : Z x S0 ∣ cross (π s) (π s') i := Z_dvd T0 fun u hu => by
      simp only [cross, eval_sub, eval_mul, ← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_of_mem hu)),
        ← mem_Ag.1 ((hF s' hs').2.2.2.1 (mem_insert_of_mem hu))]
      ring
    by_contra h0
    have b0 : b ≠ 0 := fun e => h0 (by rw [hb, e, mul_zero])
    have d1 : (cross (π s) (π s') i).natDegree ≤ κ + ρ + ρ :=
      (natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le.trans (add_le_add ((nrm_le.1 (hn s hs)).2 i) (nrm_le.1 (hn s' hs')).1))
        (natDegree_mul_le.trans (add_le_add ((nrm_le.1 (hn s' hs')).2 i) (nrm_le.1 (hn s hs)).1)))
    have := hsp s hs s' hs' i
    rw [hb, natDegree_mul Z_monic.ne_zero b0, Z_deg] at d1
    rw [hb, map_mul] at this
    exact mul_ne_zero (Z_unit U1).ne_zero (hξ b b0 (by omega)).ne_zero this
  obtain ⟨s0, hs0⟩ : (E \ S0).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset s1]; omega)
  have p0 : (π s0).1 ≠ 0 := fun e => by
    have := (hF s0 hs0).2.2.2.2
    simp [e] at this
  obtain ⟨d, π0, hR, e1, e2⟩ := reduce (π s0) p0
  have d0 : d ≠ 0 := fun e => p0 (by rw [e1, e, zero_mul])
  have hcr0 : ∀ s ∈ E \ S0, ∀ i, cross π0 (π s) i = 0 := fun s hs i => by
    have := hcr s0 hs0 s hs i
    simp only [cross, e1, e2] at this ⊢
    refine (mul_eq_zero.1 ?_).resolve_left d0
    linear_combination this
  have hout : ∀ s ∈ E \ S0, s ∈ Ag x v π0 := fun s hs => mem_Ag.2 fun i => by
    have := congrArg (eval (x s)) (hcr0 s hs i)
    simp only [cross, eval_sub, eval_mul, ← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_self _ _)),
      (hF s hs).2.2.2.2, eval_zero] at this
    linear_combination -this
  set U := E \ Ag x v π0 with hUd
  have hUE : U ⊆ E := sdiff_subset
  have hEU : E \ U ⊆ Ag x v π0 := fun s hs => by
    by_contra h; exact (mem_sdiff.1 hs).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hs).1, h⟩)
  obtain ⟨h, eh⟩ : Z x U ∣ d := Z_dvd (hE.mono hUE) fun s hs => by
    obtain ⟨a, b⟩ := mem_sdiff.1 hs
    have hs0' : s ∈ S0 := by by_contra h; exact b (hout s (mem_sdiff.2 ⟨a, h⟩))
    by_contra hne
    refine b (mem_Ag.2 fun i => mul_left_cancel₀ hne ?_)
    have := mem_Ag.1 ((hF s0 hs0).2.2.2.1 (mem_insert_of_mem hs0')) i
    rwa [e1, e2, eval_mul, eval_mul, mul_assoc] at this
  have h0 : h ≠ 0 := fun e => d0 (by rw [eh, e, mul_zero])
  have dd : d.natDegree = U.card + h.natDegree := by
    rw [eh, natDegree_mul Z_monic.ne_zero h0, Z_deg]
  have hnn : nrm κ π0 + d.natDegree ≤ ρ := by
    obtain ⟨n1, n2⟩ := nrm_le.1 (hn s0 hs0)
    rw [e1, natDegree_mul d0 hR.1.ne_zero] at n1
    have : nrm κ π0 ≤ ρ - d.natDegree := nrm_le.2 ⟨by omega, fun i => by
      by_cases g0 : π0.2 i = 0
      · simp [g0]
      · have := n2 i
        rw [e2, natDegree_mul d0 g0] at this; omega⟩
    omega
  have hann : aeval (ξ, θ) h * Dl (ξ, θ) (fun i => (φ i, ψ i)) (y0, y) π0 = 0 := by
    refine (Z_unit (x := x) (S := U) hU).mul_right_eq_zero.1 ?_
    rw [← hD0 s0 hs0, ← mul_assoc, ← map_mul, ← eh]
    simp only [Dl, e1, e2, map_mul, mul_sub, mul_sum, mul_left_comm]
  have hann' := hann
  rw [av, dv, Prod.mk_mul_mk, Prod.mk_eq_zero] at hann'
  refine ⟨π0, U, hUE, hR, hEU, sub_eq_zero.1
    ((hξ h h0 (by omega)).mul_right_eq_zero.1 hann'.1), ⟨⟨l s0, dual_mono (insert_subset
      (mem_sdiff.1 hs0).1 s1) (l1 s0 hs0), fun e => by simpa [e] using l2 s0 hs0, l3 s0 hs0⟩,
      fun m m1 m2 => ?_⟩, le_antisymm (extend fun s hs => ?_) (I_mono fun s hs => ?_),
    by omega, by omega, fun hfit => ?_⟩
  · have z := ker_zero (W := W) T0 s3.le s4 (decomp l (fun s hs => ⟨l1 s hs, l2 s hs⟩) m1) (by
      rw [map_sub, map_sum, LL, m2, sum_eq_zero, sub_zero]
      intro s hs; rw [map_smul, LL, l3 s hs, smul_zero])
    funext i
    let Ψ : (ι → F) →ₗ[F] F[X] := LinearMap.mulLeft F (π0.2 i) ∘ₗ P x E -
      LinearMap.mulRight F π0.1 ∘ₗ P x E ∘ₗ LinearMap.mulRight F fun s => v s i
    show Ψ m = 0
    rw [sub_eq_zero.1 z, map_sum]
    refine sum_eq_zero fun s hs => ?_
    have sub := insert_subset (mem_sdiff.1 hs).1 s1
    have k1 := (Submodule.smul_mem _ (c s)⁻¹ (l1 s hs)).1
    have : Ψ ((c s)⁻¹ • l s) = Z x (E \ insert s S0) * cross π0 (π s) i := by
      show π0.2 i * P x E _ - P x E (fun u => ((c s)⁻¹ • l s) u * v u i) * π0.1 = _
      rw [P_sub sub k1, P_sub sub fun u hu => by rw [k1 u hu, zero_mul]]
      simp only [cross, hπ, pg_eq]; ring
    rw [hcr0 s hs, mul_zero, map_smul, smul_eq_zero] at this
    rw [map_smul, this.resolve_left (inv_ne_zero (c0 s hs)), smul_zero]
  · obtain ⟨a, b⟩ := mem_sdiff.1 hs
    obtain ⟨μ, m1, m2, m3⟩ := canon (κ := κ) hWm hU hR h0 hann (hE.mono sdiff_subset) hEU
      (by have := card_le_card hUE; rw [card_sdiff_of_subset hUE]; omega)
      ((mem_union.1 a).resolve_right fun h => b (hUE h)) fun h => b (mem_sdiff.1 h).1
    exact ⟨μ, dual_mono (insert_subset_insert _ sdiff_subset) m1, m2, by rw [LL, m3]; simp⟩
  · by_cases h : s ∈ Ag x v π0
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.2 ⟨hs, h⟩)
  · by_contra hlt
    exact hfit (sub_eq_zero.1 ((hθ h h0 (by omega)).mul_right_eq_zero.1 hann'.2))
end DeepPin
#print axioms DeepPin.pinBound
