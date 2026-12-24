import Mathlib
import SizeFunction
open Finset Polynomial
namespace RingViewUnique
variable {O F : Type*} [CommRing O] [Field F]

/-- Last case from class equalities (a odd, not assumed short).
Either at most k = deg Z points x occur, or both responses have views with a common u. -/
theorem last_case [IsDomain O] [DecidableEq F] (red : O →+* F)
    (ker : ∀ x, red x = 0 ↔ 2 ∣ x) (two : (2:O) ≠ 0) (Z : F[X]) (k' : ℕ) (hk : k' < Z.natDegree)
    (a : O) (ha : red a ≠ 0) (n : Fin (k'+1) → O)
    {Ω : Type*} (x : Ω → F) (c c'' : Ω → Fin (k'+1) → O) (v v'' : Ω → O)
    (hx : ∀ ω, Z.eval (x ω) ≠ 0) (hc : ∀ ω i, red (c ω i) = x ω ^ i.val / Z.eval (x ω))
    (oc : ∀ ω ω', 2 * a * v ω - ∑ i, n i * c ω i = 2 * a * v ω' - ∑ i, n i * c ω' i)
    (oc'' : ∀ ω ω', 2 * a * v'' ω - ∑ i, n i * c'' ω i = 2 * a * v'' ω' - ∑ i, n i * c'' ω' i) :
    (∃ S : Finset F, S.card ≤ Z.natDegree ∧ ∀ ω, x ω ∈ S) ∨ ∃ (u : Fin (k'+1) → F) (y y'' : F), ∀ ω,
      red (v ω) = y + ∑ i, u i * red (c ω i) ∧ red (v'' ω) = y'' + ∑ i, u i * red (c'' ω i) := by
  rcases isEmpty_or_nonempty Ω with h | ⟨⟨ω0⟩⟩
  · left; exact ⟨∅, by simp, fun ω => h.elim ω⟩
  have r2 : red 2 = 0 := (ker 2).2 dvd_rfl
  set Y := 2 * a * v ω0 - ∑ i, n i * c ω0 i with hY
  set N : F[X] := ∑ i : Fin (k'+1), C (red (n i)) * X ^ i.val with hN
  have dN : N.natDegree ≤ k' := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
  by_cases hP : C (red Y) * Z + N = 0
  swap
  · left
    refine ⟨(C (red Y) * Z + N).roots.toFinset, le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _)
      (le_trans (natDegree_add_le _ _) (max_le (natDegree_C_mul_le _ _) (by omega)))), fun ω => ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot, hY, oc ω0 ω]
    simp only [hN, eval_add, eval_mul, eval_C, eval_finset_sum, eval_pow, eval_X, map_sub red, map_mul red,
      map_sum red, r2, hc, zero_mul, zero_sub, neg_mul, sum_mul]
    rw [neg_add_eq_zero]
    exact sum_congr rfl fun _ _ => by have := hx ω; field_simp
  right
  have Y0 : red Y = 0 := by
    have := congrArg (fun p => p.coeff Z.natDegree) hP
    simp only [coeff_add, coeff_C_mul, coeff_zero, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt dN hk),
      add_zero, mul_eq_zero, coeff_natDegree, leadingCoeff_eq_zero] at this
    refine this.resolve_right fun h => hx ω0 (by simp [h])
  have n0 : ∀ i, 2 ∣ n i := fun i => by
    rw [Y0, C_0, zero_mul, zero_add] at hP
    have := congrArg (fun p => p.coeff i.val) hP
    simp only [hN, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero, Fin.val_inj, sum_ite_eq, mem_univ, if_true] at this
    exact (ker _).1 this
  choose m hm using n0
  have halve : ∀ (c c' : Fin (k'+1) → O) (v v' : O), 2 * a * v - ∑ i, n i * c i = 2 * a * v' - ∑ i, n i * c' i →
      red v = (red v' - ∑ i, red (m i) / red a * red (c' i)) + ∑ i, red (m i) / red a * red (c i) := by
    intro c c' v v' h
    have : a * v - ∑ i, m i * c i = a * v' - ∑ i, m i * c' i := by
      apply mul_left_cancel₀ two
      simp only [hm, mul_assoc, ← mul_sum] at h
      linear_combination h
    have := congrArg red this
    simp only [map_sub, map_mul, map_sum] at this
    simp only [div_mul_eq_mul_div, ← sum_div]
    field_simp
    linear_combination this
  exact ⟨fun i => red (m i) / red a, _, _, fun ω =>
    ⟨halve _ _ _ _ (oc ω ω0),
     halve _ _ _ _ (oc'' ω ω0)⟩⟩

/-- Prefix: submultiplicative height, all columns ≤ N0, joint height > N0 give I with N0 < H(I) ≤ N0². -/
lemma prefix_ {ι : Type*} [DecidableEq ι] (H : Finset ι → ℝ) (N0 : ℝ) (h0 : H ∅ ≤ N0) (nn : ∀ I, 0 ≤ H I)
    (sub : ∀ I i, H (insert i I) ≤ H I * H {i}) (h1 : ∀ i, H {i} ≤ N0) (S : Finset ι) :
    H S ≤ N0 ∨ ∃ I, N0 < H I ∧ H I ≤ N0^2 := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl h0
  | insert i S _ ih =>
    rcases ih with h | h
    · rcases le_or_gt (H (insert i S)) N0 with g | g
      · exact Or.inl g
      · exact Or.inr ⟨_, g, (sub S i).trans (by rw [sq]; exact mul_le_mul h (h1 i) (nn _) ((nn _).trans h))⟩
    · exact Or.inr h

/-- y reads only x and the coins outside I. -/
def Off {X ι O A : Type*} (I : Finset ι) (y : X × (ι → O) → A) : Prop :=
  ∀ ω ω', ω.1 = ω'.1 → (∀ i, i ∉ I → ω.2 i = ω'.2 i) → y ω = y ω'

lemma off_choice {X ι O A : Type*} [Zero A] (I : Finset ι) (P : X × (ι → O) → Prop) (f : X × (ι → O) → A)
    (h : ∀ ω ω', P ω → P ω' → ω.1 = ω'.1 → (∀ i, i ∉ I → ω.2 i = ω'.2 i) → f ω = f ω') :
    ∃ y, Off I y ∧ ∀ ω, P ω → f ω = y ω := by
  classical
  refine ⟨fun ω => if e : ∃ z, P z ∧ z.1 = ω.1 ∧ ∀ i, i ∉ I → z.2 i = ω.2 i then f e.choose else 0, ?_, ?_⟩
  · intro ω ω' e1 e2
    have : (fun z : X × (ι → O) => P z ∧ z.1 = ω.1 ∧ ∀ i, i ∉ I → z.2 i = ω.2 i) =
        fun z => P z ∧ z.1 = ω'.1 ∧ ∀ i, i ∉ I → z.2 i = ω'.2 i := by
      ext z; rw [e1]; exact and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun i => forall_congr' fun hi => by rw [e2 i hi]
    simp only [this]
  · intro ω hω
    have e : ∃ z, P z ∧ z.1 = ω.1 ∧ ∀ i, i ∉ I → z.2 i = ω.2 i := ⟨ω, hω, rfl, fun _ _ => rfl⟩
    simp only [dif_pos e]
    exact (h _ _ e.choose_spec.1 hω e.choose_spec.2.1 e.choose_spec.2.2).symm

open MeasureTheory in
/-- **coin_all, all cases.** Coin (x, d), c_i = l_i(x) + 2 d_i, any law μ. Inputs: the Gaussian mass bound (tall, point), the tail
eps_g, and the height facts sub, clear (Minkowski), oddden, which are proved below for number fields. -/
theorem coin_all [IsDomain O] [DecidableEq F] {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    {q : O} {nrm Q} (S : Sz q nrm Q) (n2 : ∀ x, nrm (2 * x) ≤ 2 * nrm x) (red : O →+* F)
    (ker : ∀ x, red x = 0 ↔ 2 ∣ x) (two : (2:O) ≠ 0) (Z : F[X]) (k' : ℕ) (hk : k' < Z.natDegree)
    (T B τ g N0 : ℝ) (T0 : 0 ≤ T) (τ0 : 0 ≤ τ) (Q1 : 8 * T * B < Q) (Q2 : 4 * τ * (1 + g) * B < Q)
    (φ : Fin (k'+1) → O)
    [MeasurableSpace (F × (Fin (k'+1) → O))] (μ : Measure (F × (Fin (k'+1) → O))) (ε0 εg ρ : ENNReal)
    (l c'' : F → Fin (k'+1) → O) (hl : ∀ x i, Z.eval x ≠ 0 → red (l x i) = x ^ i.val / Z.eval x)
    (H : Finset (Fin (k'+1)) → (Fin (k'+1) → K) → ℝ) (Fr : Finset (Fin (k'+1)) → (Fin (k'+1) → O) → Prop)
    (N1 : 1 ≤ N0) (H0 : ∀ V, H ∅ V ≤ N0) (Hn : ∀ I V, 0 ≤ H I V) (sub : ∀ I i V, H (insert i I) V ≤ H I V * H {i} V)
    (clear : ∀ I V, H I V ≤ N0^2 → ∃ (a : O) (n : Fin (k'+1) → O), a ≠ 0 ∧
      (∀ i ∈ I, algebraMap O K (n i) = algebraMap O K a * V i) ∧ (∀ i ∈ I, q ∣ a * (2 * φ i) - n i) ∧ (∀ x, nrm (a * x) ≤ τ * nrm x) ∧ Fr I n)
    (oddden : ∀ V, H univ V ≤ N0 → ∃ (a : O) (n : Fin (k'+1) → O), ¬ 2 ∣ a ∧
      ∀ i, algebraMap O K (n i) = algebraMap O K a * V i)
    (unif : ∀ S : Finset F, μ {ω | ω.1 ∈ S} ≤ S.card * ρ)
    (point : ∀ i (y : _ → O), Off {i} y → μ {ω | ω.2 i = y ω} ≤ ε0)
    (tall : ∀ I V (y : _ → K × O), N0 < H I V → Off I y →
      μ {ω | ∃ z : O, nrm z ≤ B ∧ algebraMap O K z - ∑ i ∈ I, algebraMap O K (ω.2 i) * V i = (y ω).1 ∧
        q ∣ z - ∑ i ∈ I, ω.2 i * (2 * φ i) - (y ω).2} ≤ ε0)
    (tail : ∀ I n, Fr I n → μ {ω | ¬ nrm (∑ i ∈ I, n i * (l ω.1 i + 2 * ω.2 i)) ≤ 2 * τ * g * B} ≤ εg)
    (φ0 φ0'' : O) (P : F × (Fin (k'+1) → O) → Prop) (v v'' : F × (Fin (k'+1) → O) → O)
    (short'' : ∀ n ω, Fr univ n → P ω → nrm (∑ i, n i * c'' ω.1 i) ≤ 2 * τ * g * B)
    (hP : ∀ ω, P ω → Z.eval ω.1 ≠ 0 ∧ nrm (v ω) ≤ B ∧ nrm (v'' ω) ≤ B ∧
      q ∣ v ω - (φ0 + ∑ i, (l ω.1 i + 2 * ω.2 i) * φ i) ∧ q ∣ v'' ω - (φ0'' + ∑ i, c'' ω.1 i * φ i))
    (hT : ∀ ω ω' i, P ω → P ω' → ω.1 = ω'.1 → ∀ x, nrm ((ω.2 i - ω'.2 i) * x) ≤ 2 * T * nrm x) :
    μ {ω | P ω} ≤ max ε0 (Z.natDegree * ρ) + εg ∨ ∃ (u : Fin (k'+1) → F) (y y'' : F),
      μ {ω | P ω ∧ ¬ (red (v ω) = y + ∑ i, u i * (ω.1 ^ i.val / Z.eval ω.1) ∧
        red (v'' ω) = y'' + ∑ i, u i * red (c'' ω.1 i))} ≤ εg := by
  classical
  have inj := IsFractionRing.injective O K
  set ι := algebraMap O K
  have fork : ∀ ω ω' i, P ω → P ω' → ω.1 = ω'.1 → (∀ j, j ∉ ({i} : Finset _) → ω.2 j = ω'.2 j) →
      q ∣ (ω.2 i - ω'.2 i) * (2 * φ i) - (v ω - v ω') ∧ nrm (v ω - v ω') ≤ 2 * B := by
    intro ω ω' i h h' e1 e2
    refine ⟨?_, by linarith [S.sub (v ω) (v ω'), (hP ω h).2.1, (hP ω' h').2.1]⟩
    have e : ∑ j, (l ω.1 j + 2 * ω.2 j) * φ j - ∑ j, (l ω'.1 j + 2 * ω'.2 j) * φ j = (ω.2 i - ω'.2 i) * (2 * φ i) := by
      rw [← sum_sub_distrib, sum_eq_single i]
      · rw [e1]; ring
      · intro j _ hj; rw [e1, e2 j (by simpa using hj), sub_self]
      · simp
    convert dvd_sub (hP ω' h').2.2.2.1 (hP ω h).2.2.2.1 using 1
    linear_combination -e
  have L0 : μ {ω | P ω} ≤ ε0 → μ {ω | P ω} ≤ max ε0 (Z.natDegree * ρ) + εg :=
    fun h => h.trans ((le_max_left _ _).trans le_self_add)
  by_cases two_ : ∀ i, ∃ ω ω', P ω ∧ P ω' ∧ ω.1 = ω'.1 ∧ (∀ j, j ∉ ({i} : Finset _) → ω.2 j = ω'.2 j) ∧ ω.2 i ≠ ω'.2 i
  swap
  · push Not at two_
    obtain ⟨i, hi⟩ := two_
    obtain ⟨y, y1, y2⟩ := off_choice {i} P (fun ω => ω.2 i) hi
    exact Or.inl (L0 (le_trans (measure_mono y2) (point i y y1)))
  choose w w' p1 p2 p3 p4 p5 using two_
  set eb := fun i => (w i).2 i - (w' i).2 i
  set vb := fun i => v (w i) - v (w' i)
  have e0 : ∀ i, eb i ≠ 0 := fun i => sub_ne_zero.2 (p5 i)
  have e0' : ∀ i, ι (eb i) ≠ 0 := fun i => (map_ne_zero_iff _ inj).2 (e0 i)
  have fk := fun i => fork _ _ i (p1 i) (p2 i) (p3 i) (p4 i)
  have eT := fun i => hT _ _ i (p1 i) (p2 i) (p3 i)
  set V := fun i => ι (vb i) / ι (eb i) with hV
  have cls : ∀ I (P' : _ → Prop), (∀ ω, P' ω → P ω) → N0 < H I V → (∀ ω ω', P' ω → P' ω' → ω.1 = ω'.1 →
      (∀ i, i ∉ I → ω.2 i = ω'.2 i) → ι (v ω) - ∑ i ∈ I, ι (ω.2 i) * V i = ι (v ω') - ∑ i ∈ I, ι (ω'.2 i) * V i) →
      μ {ω | P' ω} ≤ ε0 := by
    intro I P' s h1 h2
    obtain ⟨y, y1, y2⟩ := off_choice I P' _ h2
    refine le_trans (measure_mono ?_) (tall I V (fun ω => (y ω, φ0 + ∑ i, l ω.1 i * φ i + ∑ i ∈ Iᶜ, ω.2 i * (2 * φ i))) h1
      fun ω ω' e1 e2 => Prod.ext (y1 ω ω' e1 e2) ?_)
    · refine fun ω h => ⟨v ω, (hP ω (s ω h)).2.1, y2 ω h, ?_⟩
      convert (hP ω (s ω h)).2.2.2.1 using 1
      have e1 := sum_add_sum_compl I (fun i => ω.2 i * (2 * φ i))
      have e2 : ∑ i, (l ω.1 i + 2 * ω.2 i) * φ i = ∑ i, l ω.1 i * φ i + ∑ i, ω.2 i * (2 * φ i) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      linear_combination e2 - e1
    · simp only [e1]
      congr 1
      exact sum_congr rfl fun i hi => by rw [e2 i (mem_compl.1 hi)]
  by_cases col : ∀ i, H {i} V ≤ N0
  swap
  · push Not at col
    obtain ⟨i, hi⟩ := col
    refine Or.inl (L0 (cls {i} P (fun _ h => h) hi fun ω ω' h h' e1 e2 => ?_))
    have f := fork ω ω' i h h' e1 e2
    have := congrArg ι (cross S T0 Q1 (2 * φ i) (eb i) (vb i) _ _ (fk i).1 f.1 (eT i) (hT _ _ i h h' e1) (fk i).2 f.2)
    simp only [sum_singleton, hV]
    rw [map_mul, map_mul, map_sub ι (ω.2 i), map_sub ι (v ω)] at this
    have := e0' i
    field_simp
    linear_combination -‹(ι (ω.2 i) - ι (ω'.2 i)) * ι (vb i) = _›
  have sz : ∀ a z s, (∀ x, nrm (a * x) ≤ τ * nrm x) → nrm z ≤ B → nrm s ≤ 2 * τ * g * B → nrm (2 * a * z - s) < Q / 2 := by
    intro a z s h1 h2 h3
    have := S.sub (2 * a * z) s
    have := n2 (a * z)
    rw [← mul_assoc] at this
    nlinarith [h1 z, mul_le_mul_of_nonneg_left h2 τ0]
  have split : ∀ (Ty : _ → Prop) (e : ENNReal), μ {ω | ¬ Ty ω} ≤ εg → μ {ω | P ω ∧ Ty ω} ≤ e → μ {ω | P ω} ≤ e + εg :=
    fun Ty e h1 h2 => le_trans (le_trans (measure_mono fun ω h => by
      by_cases t : Ty ω
      exacts [Or.inl ⟨h, t⟩, Or.inr t]) (measure_union_le {ω | P ω ∧ Ty ω} {ω | ¬ Ty ω})) (add_le_add h2 h1)
  rcases prefix_ (fun I => H I V) N0 (H0 V) (fun I => Hn I V) (fun I i => sub I i V) col univ with h | ⟨I, h1, h2⟩
  swap
  · obtain ⟨a, n, a0, an, dn, aτ, fr⟩ := clear I V h2
    refine Or.inl (split _ _ (tail I n fr) (le_trans (cls I _ (fun _ h => h.1) h1 ?_) (le_max_left _ _)))
    intro ω ω' h h' e1 e2
    have sp : ∀ z : F × (Fin (k'+1) → O), φ0 + ∑ i, (l z.1 i + 2 * z.2 i) * φ i =
        (φ0 + ∑ i ∈ Iᶜ, (l z.1 i + 2 * z.2 i) * φ i) + ∑ i : I, (l z.1 i + 2 * z.2 i) * φ i := fun z => by
      rw [sum_coe_sort I (fun i => (l z.1 i + 2 * z.2 i) * φ i), add_assoc, sum_compl_add_sum]
    have r : ∑ i ∈ Iᶜ, (l ω'.1 i + 2 * ω'.2 i) * φ i = ∑ i ∈ Iᶜ, (l ω.1 i + 2 * ω.2 i) * φ i :=
      sum_congr rfl fun i hi => by rw [e1, e2 i (mem_compl.1 hi)]
    have oc := one_class (ι := I) S _ a (fun i => φ i) (fun i => n i) (fun i => l ω.1 i + 2 * ω.2 i)
      (fun i => l ω'.1 i + 2 * ω'.2 i) (v ω) (v ω') (fun i => dn i i.2) (sp ω ▸ (hP ω h.1).2.2.2.1)
      (r ▸ sp ω' ▸ (hP ω' h'.1).2.2.2.1)
      (sz _ _ _ aτ (hP ω h.1).2.1 (by rw [sum_coe_sort I (fun i => n i * (l ω.1 i + 2 * ω.2 i))]; exact h.2))
      (sz _ _ _ aτ (hP ω' h'.1).2.1 (by rw [sum_coe_sort I (fun i => n i * (l ω'.1 i + 2 * ω'.2 i))]; exact h'.2))
    rw [sum_coe_sort I (fun i => n i * (l ω.1 i + 2 * ω.2 i)), sum_coe_sort I (fun i => n i * (l ω'.1 i + 2 * ω'.2 i)), ← e1] at oc
    have oc := congrArg ι oc
    have k : ∀ d : Fin (k'+1) → O, ι (∑ i ∈ I, n i * (l ω.1 i + 2 * d i)) =
        ι (∑ i ∈ I, n i * l ω.1 i) + ι (2 * a) * ∑ i ∈ I, ι (d i) * V i := fun d => by
      rw [map_sum, map_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => by simp only [map_mul, map_add, an i hi]; ring
    rw [map_sub, map_sub, k, k, map_mul ι (2 * a), map_mul ι (2 * a)] at oc
    apply mul_left_cancel₀ ((map_ne_zero_iff _ inj).2 (mul_ne_zero two a0))
    linear_combination oc
  obtain ⟨a, n, a0, an, dn, aτ, fr⟩ := clear univ V (h.trans (by nlinarith))
  obtain ⟨a', n', ao, an'⟩ := oddden V h
  have tr : ∀ (c c' : Fin (k'+1) → O) z z', 2 * a * z - ∑ i, n i * c i = 2 * a * z' - ∑ i, n i * c' i →
      2 * a' * z - ∑ i, n' i * c i = 2 * a' * z' - ∑ i, n' i * c' i := by
    intro c c' z z' e
    have k : ∀ c : Fin (k'+1) → O, a * ∑ i, n' i * c i = a' * ∑ i, n i * c i := fun c => by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => inj ?_
      simp only [map_mul, an i (mem_univ _), an' i]; ring
    apply mul_left_cancel₀ a0
    linear_combination a' * e - k c + k c'
  have r2 : red 2 = 0 := (ker 2).2 dvd_rfl
  have dn' := fun i => dn i (mem_univ _)
  have hc : ∀ ω, P ω → ∀ i, red (l ω.1 i + 2 * ω.2 i) = ω.1 ^ i.val / Z.eval ω.1 := fun ω h i => by
    rw [map_add, map_mul, r2, zero_mul, add_zero, hl _ _ (hP _ h).1]
  rcases last_case red ker two Z k' hk a' (fun e => ao ((ker _).1 e)) n'
    (Ω := {ω // P ω ∧ nrm (∑ i, n i * (l ω.1 i + 2 * ω.2 i)) ≤ 2 * τ * g * B}) (fun ω => ω.1.1)
    (fun ω i => l ω.1.1 i + 2 * ω.1.2 i) (fun ω => c'' ω.1.1) (fun ω => v ω.1) (fun ω => v'' ω.1)
    (fun ω => (hP _ ω.2.1).1) (fun ω => hc _ ω.2.1)
    (fun ω ω' => tr _ _ _ _ (one_class S φ0 a φ n _ _ _ _ dn' (hP _ ω.2.1).2.2.2.1 (hP _ ω'.2.1).2.2.2.1
      (sz _ _ _ aτ (hP _ ω.2.1).2.1 ω.2.2) (sz _ _ _ aτ (hP _ ω'.2.1).2.1 ω'.2.2)))
    (fun ω ω' => tr _ _ _ _ (one_class S φ0'' a φ n _ _ _ _ dn' (hP _ ω.2.1).2.2.2.2 (hP _ ω'.2.1).2.2.2.2
      (sz _ _ _ aτ (hP _ ω.2.1).2.2.1 (short'' n _ fr ω.2.1)) (sz _ _ _ aτ (hP _ ω'.2.1).2.2.1 (short'' n _ fr ω'.2.1))))
    with ⟨A, A1, A2⟩ | ⟨u, y, y'', hu⟩
  · refine Or.inl (split _ _ (tail univ n fr) (le_trans (le_trans (measure_mono fun ω h => A2 ⟨ω, h⟩) (unif A))
      (le_trans ?_ (le_max_right _ _))))
    gcongr
  · refine Or.inr ⟨u, y, y'', le_trans (measure_mono ?_) (tail univ n fr)⟩
    refine fun ω h t => h.2 ?_
    have := hu ⟨ω, h.1, t⟩
    simpa only [hc ω h.1] using this

open MeasureTheory in
/-- Fubini: the hypotheses tall, point of coin_all (y reading x and the other coins) follow from the fixed-y statements
for independent coins: x ← ν, d_i ← D x i. -/
theorem fubini {X ι O A : Type*} [Fintype X] [Fintype ι] [DecidableEq ι] [Countable O] [MeasurableSpace O]
    [DiscreteMeasurableSpace O] [MeasurableSpace X] [DiscreteMeasurableSpace X] (ν : X → ENNReal) (hν : ∑ x, ν x = 1)
    (D : X → ι → Measure O) [∀ x i, IsProbabilityMeasure (D x i)] (I : Finset ι) (E : (I → O) → A → Prop) (ε : ENNReal)
    (h : ∀ x y, Measure.pi (fun i : I => D x i) {c | E c y} ≤ ε) (y : X × (ι → O) → A) (hy : Off I y) :
    (∑ x, ν x • (Measure.pi (D x)).map (Prod.mk x)) {ω | E (fun i => ω.2 i) (y ω)} ≤ ε := by
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  calc _ ≤ ∑ x, ν x * ε := by
        refine sum_le_sum fun x _ => ?_
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
        gcongr
        have mp := (measurePreserving_piEquivPiSubtypeProd (D x) (· ∈ I)).symm
        rw [← mp.measure_preimage_equiv, Measure.prod_apply_symm MeasurableSet.of_discrete]
        refine le_trans (lintegral_mono (g := fun _ => ε) fun r => ?_) (by simp)
        by_cases ne : Nonempty (I → O)
        · obtain ⟨c0⟩ := ne
          refine le_trans (le_of_eq ?_) (h x (y (x, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => O) (· ∈ I)).symm (c0, r))))
          congr 1
          · congr; exact Subsingleton.elim _ _
          ext c
          simp only [Set.mem_preimage, Set.mem_setOf_eq]
          rw [hy (x, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => O) (· ∈ I)).symm (c, r))
            (x, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => O) (· ∈ I)).symm (c0, r)) rfl
            fun i hi => by simp [MeasurableEquiv.piEquivPiSubtypeProd, hi]]
          simp [MeasurableEquiv.piEquivPiSubtypeProd]
        · exact le_trans (measure_mono (t := ∅) fun c _ => ne ⟨c⟩) (by simp)
    _ = ε := by rw [← sum_mul, hν, one_mul]
end RingViewUnique
#print axioms RingViewUnique.fubini
#print axioms RingViewUnique.prefix_
#print axioms RingViewUnique.coin_all

namespace RingHeights
open NumberField InfinitePlace Finset
variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] {ι : Type*}
local notation "r" => Fintype.card (InfinitePlace K)

/-- rms of the embeddings (K totally complex: one per conjugate pair). -/
noncomputable def rms (x : 𝓞 K) : ℝ := √((∑ w : InfinitePlace K, w (x : K) ^ 2) / r)
variable {q : 𝓞 K} {ψ : ι → 𝓞 K}
/-- The ideal: a V_i integral and ≡ a ψ_i mod q. -/
def den (q : 𝓞 K) (ψ : ι → 𝓞 K) (I : Finset ι) (V : ι → K) : Ideal (𝓞 K) where
  carrier := {a | ∀ i ∈ I, ∃ n : 𝓞 K, algebraMap (𝓞 K) K n = algebraMap (𝓞 K) K a * V i ∧ q ∣ a * ψ i - n}
  add_mem' := fun {a b} ha hb i hi => by
    obtain ⟨n, hn⟩ := ha i hi; obtain ⟨m, hm⟩ := hb i hi; exact ⟨n + m, by rw [map_add, map_add, hn.1, hm.1]; ring, by convert hn.2.add hm.2 using 1; ring⟩
  zero_mem' := fun i _ => ⟨0, by simp⟩
  smul_mem' := fun c a ha i hi => by
    obtain ⟨n, hn⟩ := ha i hi; exact ⟨c * n, by rw [smul_eq_mul, map_mul, map_mul, hn.1]; ring, by convert hn.2.mul_left c using 1; rw [smul_eq_mul]; ring⟩
/-- joint height (one row): N(den) ∏_σ (1+F_σ²/b²)^(1/2), two σ per place. -/
noncomputable def Ht (q : 𝓞 K) (ψ : ι → 𝓞 K) (b : ℝ) (I : Finset ι) (V : ι → K) : ℝ :=
  Ideal.absNorm (den q ψ I V) * ∏ w : InfinitePlace K, (1 + (∑ i ∈ I, w (V i) ^ 2) / b^2)

lemma r0 : (0:ℝ) < r := by exact_mod_cast Fintype.card_pos
lemma rms_sub (x y : 𝓞 K) : rms (x - y) ≤ rms x + rms y := by
  have e : ∀ z : 𝓞 K, rms z = ‖(WithLp.toLp 2 fun w : InfinitePlace K => w.embedding (z : K) : EuclideanSpace ℂ _)‖ / √r :=
    fun z => by simp only [rms, EuclideanSpace.norm_eq, norm_embedding_eq]; rw [Real.sqrt_div (by positivity)]
  rw [e, e, e, ← add_div]
  gcongr
  convert norm_sub_le _ _ using 2
  ext w; simp
lemma rms_mul (a x : 𝓞 K) (t : ℝ) (h : ∀ w : InfinitePlace K, w (a : K) ≤ t) (t0 : 0 ≤ t) : rms (a * x) ≤ t * rms x := by
  unfold rms
  rw [← Real.sqrt_sq t0, ← Real.sqrt_mul (by positivity), ← mul_div_assoc, mul_sum]
  have := r0 (K := K)
  gcongr with w
  push_cast
  rw [map_mul, mul_pow]
  have := apply_nonneg w (a : K)
  gcongr; exact h w
lemma nrm_eq (x : 𝓞 K) : (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace K, w (x : K) ^ 2 := by
  have := prod_eq_abs_norm (x : K)
  simp only [IsTotallyComplex.mult_eq] at this
  rw [this, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp
lemma amgm (x : 𝓞 K) : (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ (rms x ^ 2) ^ r := by
  have p := r0 (K := K)
  have := Real.geom_mean_le_arith_mean_weighted univ (fun _ : InfinitePlace K => (r : ℝ)⁻¹) (fun w => w (x : K) ^ 2)
    (fun _ _ => by positivity) (by simp) (fun _ _ => by positivity)
  rw [Real.finset_prod_rpow _ _ (fun _ _ => by positivity), ← mul_sum] at this
  rw [nrm_eq, rms, Real.sq_sqrt (by positivity), div_eq_inv_mul,
    ← Real.rpow_inv_natCast_pow (x := ∏ w : InfinitePlace K, w (x : K) ^ 2) (n := r) (by positivity) Fintype.card_ne_zero]
  gcongr
lemma le_norm {P J : Ideal (𝓞 K)} (h : J ≤ P) (h0 : J ≠ ⊥) : (Ideal.absNorm P : ℝ) ≤ Ideal.absNorm J := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h0)) (Ideal.absNorm_dvd_absNorm_of_le h)
lemma nat_norm (q : ℕ) : (Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) : ℝ) = ((q:ℝ)^2)^r := by
  rw [nrm_eq]; simp [← norm_embedding_eq]
theorem sz (q : ℕ) : RingViewUnique.Sz (q : 𝓞 K) rms q := ⟨rms_sub, fun x h1 h2 => by
  by_contra ne
  have := (le_norm (Ideal.span_singleton_le_span_singleton.2 h1) (by simpa using ne)).trans (amgm x)
  rw [nat_norm] at this
  have x0 : 0 ≤ rms x := Real.sqrt_nonneg _
  exact absurd this (not_le.2 (pow_lt_pow_left₀ (pow_lt_pow_left₀ h2 x0 two_ne_zero) (by positivity) Fintype.card_ne_zero))⟩
lemma den0 (q0 : q ≠ 0) (I : Finset ι) (V : ι → K) : den q ψ I V ≠ ⊥ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) I V
  intro h
  have : q * (b : 𝓞 K) ∈ den q ψ I V := fun i hi => by
    obtain ⟨n, hn⟩ := hb i hi
    exact ⟨q * n, by rw [Algebra.smul_def] at hn; rw [map_mul, map_mul, hn, mul_assoc], _, by rw [mul_assoc, ← mul_sub]⟩
  rw [h] at this
  exact mul_ne_zero q0 (nonZeroDivisors.coe_ne_zero b) this
theorem Ht_empty (b : ℝ) (V : ι → K) : Ht q ψ b ∅ V = 1 := by
  have : den q ψ (∅ : Finset ι) V = ⊤ := eq_top_iff.2 fun a _ i hi => by simp at hi
  simp [Ht, this]
theorem Ht_union [DecidableEq ι] (q0 : q ≠ 0) (b : ℝ) (I J : Finset ι) (V : ι → K) : Ht q ψ b (I ∪ J) V ≤ Ht q ψ b I V * Ht q ψ b J V := by
  unfold Ht
  rw [mul_mul_mul_comm, ← prod_mul_distrib, ← Nat.cast_mul, ← map_mul]
  gcongr with w
  · have : den q ψ I V ⊓ den q ψ J V ≤ den q ψ (I ∪ J) V := fun a h i hi => (mem_union.1 hi).elim (h.1 i) (h.2 i)
    exact_mod_cast le_norm (Ideal.mul_le_inf.trans this)
      (mul_ne_zero (den0 q0 I V) (den0 q0 J V))
  · have := sum_union_inter (s₁ := I) (s₂ := J) (f := fun i => w (V i) ^ 2 / b^2)
    simp only [sum_div]
    have h1 : 0 ≤ ∑ i ∈ I, w (V i) ^ 2 / b^2 := by positivity
    have h2 : 0 ≤ ∑ i ∈ J, w (V i) ^ 2 / b^2 := by positivity
    have h3 : 0 ≤ ∑ i ∈ I ∩ J, w (V i) ^ 2 / b^2 := by positivity
    nlinarith [mul_nonneg h1 h2]
theorem oddden (q0 : q ≠ 0) (b : ℝ) (I : Finset ι) (V : ι → K) (h : Ht q ψ b I V < 4^r) : ∃ a ∈ den q ψ I V, ¬ 2 ∣ a := by
  by_contra c
  push Not at c
  have := le_norm (P := Ideal.span {((2:ℕ) : 𝓞 K)}) (fun a ha => Ideal.mem_span_singleton.2 (c a ha)) (den0 q0 I V)
  rw [nat_norm] at this
  have p : 1 ≤ ∏ w : InfinitePlace K, (1 + (∑ i ∈ I, w (V i) ^ 2) / b^2) :=
    le_trans (by simp) (prod_le_prod₀ (f := fun _ => (1:ℝ)) (by simp) fun _ _ => le_add_of_nonneg_right (by positivity))
  unfold Ht at h
  norm_num at this
  nlinarith [(Nat.cast_nonneg (Ideal.absNorm (den q ψ I V)) : (0:ℝ) ≤ _)]
open mixedEmbedding in
/-- Clearing (Minkowski): τ^d > (2/π)^(d/2) √|disc| H, i.e. τ > v √(2d/π) H^(1/d). -/
theorem clear (q0 : q ≠ 0) (b τ : ℝ) (τ0 : 0 ≤ τ) (I : Finset ι) (V : ι → K)
    (h : 2^r * √|(discr K : ℝ)| * Ht q ψ b I V < (Real.pi * τ^2)^r) :
    ∃ a ∈ den q ψ I V, a ≠ 0 ∧ ∀ w : InfinitePlace K, w (a : K)^2 * (1 + (∑ i ∈ I, w (V i) ^ 2) / b^2) ≤ τ^2 := by
  classical
  set s := fun w : InfinitePlace K => 1 + (∑ i ∈ I, w (V i) ^ 2) / b^2 with hs
  have s0 : ∀ w, 0 < s w := fun w => by positivity
  have cc : nrComplexPlaces K = r := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  obtain ⟨a, a1, a2, a3⟩ := exists_ne_zero_mem_ideal_lt K
    (Units.mk0 (den q ψ I V : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (FractionalIdeal.coeIdeal_ne_zero.2 (den0 q0 I V)))
    (f := fun w => NNReal.mk (τ / √(s w)) (by positivity)) (by
      rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top _ _).ne (by rw [convexBodyLT_volume]; finiteness),
        convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank, IsTotallyComplex.finrank]
      have P0 : 0 < ∏ w, s w := prod_pos fun w _ => s0 w
      have e : ∏ w : InfinitePlace K, (τ / √(s w))^2 = (τ^2)^r / ∏ w, s w := by
        simp only [div_pow, Real.sq_sqrt (s0 _).le, prod_div_distrib, prod_const, card_univ]
      simp [convexBodyLTFactor, IsTotallyComplex.nrRealPlaces_eq_zero, cc, IsTotallyComplex.mult_eq,
        FractionalIdeal.coeIdeal_absNorm, ENNReal.toReal_prod, -prod_div_distrib, -div_pow]
      rw [e, ← mul_div_assoc, ← mul_pow, lt_div_iff₀ P0]
      convert h using 1
      rw [Ht, Int.norm_eq_abs, two_mul, pow_add]; field_simp; rfl)
  obtain ⟨a', h1, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 a1
  refine ⟨a', h1, fun e => a2 (by simp [e]), fun w => ?_⟩
  have := (lt_div_iff₀ (Real.sqrt_pos.2 (s0 w))).1 (a3 w)
  have n := apply_nonneg w (a' : K)
  have := pow_le_pow_left₀ (by positivity) this.le 2
  rwa [mul_pow, Real.sq_sqrt (s0 w).le] at this
/-- Size of a combination Σ n_i c_i (Cauchy-Schwarz per place). -/
theorem short (I : Finset ι) (n c : ι → 𝓞 K) (t M : ℝ) (t0 : 0 ≤ t) (M0 : 0 ≤ M)
    (h : ∀ w : InfinitePlace K, ∑ i ∈ I, w (n i : K)^2 ≤ t^2) (hc : ∑ i ∈ I, rms (c i)^2 ≤ M^2) :
    rms (∑ i ∈ I, n i * c i) ≤ t * M := by
  have p := r0 (K := K)
  have e : ∀ i, rms (c i)^2 = (∑ w : InfinitePlace K, w (c i : K) ^ 2) / r := fun i => Real.sq_sqrt (by positivity)
  simp only [e, ← sum_div] at hc
  rw [rms, Real.sqrt_le_left (by positivity), mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [← mul_div_assoc, sum_comm, mul_sum]
  gcongr with w
  have t1 : w ((∑ i ∈ I, n i * c i : 𝓞 K) : K) ≤ ∑ i ∈ I, w (n i : K) * w (c i : K) := by
    simp only [← norm_embedding_eq, ← norm_mul]
    convert norm_sum_le _ _
    simp
  have n0 := apply_nonneg w ((∑ i ∈ I, n i * c i : 𝓞 K) : K)
  refine (pow_le_pow_left₀ n0 t1 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  gcongr; exact h w

open MeasureTheory Polynomial in
/-- **coin_all over a totally complex number field with 2 inert**, heights concrete. Hypotheses: the Gaussian mass bound for the law
(tall, point), the tail eps_g; any modulus q ≠ 0, b² Σ|c''_i|² ≤ (2gB)², k' < k. -/
theorem gaussian_tail_nf {F : Type*} [Field F] [DecidableEq F] (q : ℕ) (red : 𝓞 K →+* F) (ker : ∀ x, red x = 0 ↔ 2 ∣ x)
    (Z : F[X]) (k' : ℕ) (hk : k' < Z.natDegree) (T B τ g N0 b M : ℝ) (T0 : 0 ≤ T) (τ0 : 0 ≤ τ) (b0 : 0 < b) (M0 : 0 ≤ M)
    (Q1 : 8 * T * B < q) (Q2 : 4 * τ * (1 + g) * B < q) (N1 : 1 ≤ N0) (N2 : N0 < 4^r)
    (hτ : 2^r * √|(NumberField.discr K : ℝ)| * N0^2 < (Real.pi * τ^2)^r) (hM : b * M ≤ 2 * g * B)
    (q0 : (q : 𝓞 K) ≠ 0) (φ : Fin (k'+1) → 𝓞 K)
    [MeasurableSpace (F × (Fin (k'+1) → 𝓞 K))] (μ : Measure (F × (Fin (k'+1) → 𝓞 K))) (ε0 εg ρ : ENNReal)
    (l c'' : F → Fin (k'+1) → 𝓞 K) (hl : ∀ x i, Z.eval x ≠ 0 → red (l x i) = x ^ i.val / Z.eval x)
    (unif : ∀ S : Finset F, μ {ω | ω.1 ∈ S} ≤ S.card * ρ)
    (point : ∀ i (y : _ → 𝓞 K), RingViewUnique.Off {i} y → μ {ω | ω.2 i = y ω} ≤ ε0)
    (tall : ∀ I V (y : _ → K × 𝓞 K), N0 < Ht q (fun i => 2 * φ i) b I V → RingViewUnique.Off I y →
      μ {ω | ∃ z : 𝓞 K, rms z ≤ B ∧ algebraMap (𝓞 K) K z - ∑ i ∈ I, algebraMap (𝓞 K) K (ω.2 i) * V i = (y ω).1 ∧
        (q : 𝓞 K) ∣ z - ∑ i ∈ I, ω.2 i * (2 * φ i) - (y ω).2} ≤ ε0)
    (tail : ∀ (I : Finset (Fin (k'+1))) (n : Fin (k'+1) → 𝓞 K), (∀ w : InfinitePlace K, ∑ i ∈ I, w (n i : K)^2 ≤ (τ * b)^2) →
      μ {ω | ¬ rms (∑ i ∈ I, n i * (l ω.1 i + 2 * ω.2 i)) ≤ 2 * τ * g * B} ≤ εg)
    (φ0 φ0'' : 𝓞 K) (P : F × (Fin (k'+1) → 𝓞 K) → Prop) (v v'' : F × (Fin (k'+1) → 𝓞 K) → 𝓞 K)
    (hP : ∀ ω, P ω → Z.eval ω.1 ≠ 0 ∧ rms (v ω) ≤ B ∧ rms (v'' ω) ≤ B ∧
      (q : 𝓞 K) ∣ v ω - (φ0 + ∑ i, (l ω.1 i + 2 * ω.2 i) * φ i) ∧ (q : 𝓞 K) ∣ v'' ω - (φ0'' + ∑ i, c'' ω.1 i * φ i))
    (filt : ∀ ω, P ω → (∀ i (w : InfinitePlace K), w ((l ω.1 i + 2 * ω.2 i : 𝓞 K) : K) ≤ 2 * T) ∧
      ∑ i, rms (c'' ω.1 i)^2 ≤ M^2) :
    μ {ω | P ω} ≤ max ε0 (Z.natDegree * ρ) + εg ∨ ∃ (u : Fin (k'+1) → F) (y y'' : F),
      μ {ω | P ω ∧ ¬ (red (v ω) = y + ∑ i, u i * (ω.1 ^ i.val / Z.eval ω.1) ∧
        red (v'' ω) = y'' + ∑ i, u i * red (c'' ω.1 i))} ≤ εg := by
  classical
  have w2 : ∀ w : InfinitePlace K, w (2 : K) = 2 := fun w => by rw [← norm_embedding_eq, map_ofNat]; simp
  refine RingViewUnique.coin_all (K := K) (sz q) (fun x => rms_mul 2 x 2 (fun w => (w2 w).le) two_pos.le) red ker two_ne_zero Z k' hk
    T B τ g N0 T0 τ0 Q1 Q2 φ μ ε0 εg ρ l c'' hl (Ht q (fun i => 2 * φ i) b)
    (fun I n => ∀ w : InfinitePlace K, ∑ i ∈ I, w (n i : K)^2 ≤ (τ * b)^2) N1 (fun V => (Ht_empty b V).le.trans N1)
    (fun I V => by unfold Ht; positivity) (fun I i V => by rw [insert_eq, union_comm]; exact Ht_union q0 b I {i} V)
    (fun I V h => ?_) (fun V h => ?_) unif point tall tail φ0 φ0'' P v v'' (fun n ω h p => ?_) hP
    (fun ω ω' i p p' e x => rms_mul _ x _ (fun w => ?_) (by positivity))
  · obtain ⟨a, a1, a2, a3⟩ := clear q0 b τ τ0 I V (lt_of_le_of_lt (by gcongr) hτ)
    choose! n hn hn' using a1
    refine ⟨a, n, a2, hn, hn', fun x => rms_mul a x τ (fun w => ?_) τ0, fun w => ?_⟩
    · refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq (le_trans ?_ (a3 w)) τ0)
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · have e : ∑ i ∈ I, w (n i : K)^2 = w (a : K)^2 * ∑ i ∈ I, w (V i)^2 := by
        rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [← mul_pow, ← map_mul]; congr 2; exact hn i hi
      have := a3 w
      rw [mul_add, ← mul_div_assoc, ← e] at this
      rw [mul_pow, ← div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (w (a : K))]
  · obtain ⟨a, a1, a2⟩ := oddden q0 b univ V (h.trans_lt N2)
    choose n hn using a1
    exact ⟨a, fun i => n i (mem_univ _), a2, fun i => (hn i _).1⟩
  · refine (short univ n _ (τ * b) M (by positivity) M0 h (filt ω p).2).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM τ0]
  · have h1 := (filt ω p).1 i w
    have h2 := (filt ω' p').1 i w
    rw [← norm_embedding_eq] at h1 h2
    have := norm_sub_le (w.embedding ((l ω.1 i + 2 * ω.2 i : 𝓞 K) : K)) (w.embedding ((l ω'.1 i + 2 * ω'.2 i : 𝓞 K) : K))
    have e2 : ((l ω.1 i + 2 * ω.2 i : 𝓞 K) : K) - ((l ω'.1 i + 2 * ω'.2 i : 𝓞 K) : K) = 2 * ((ω.2 i - ω'.2 i : 𝓞 K) : K) := by
      rw [e]; push_cast; simp only [map_ofNat]; ring
    rw [← map_sub, norm_embedding_eq, e2, map_mul, w2] at this
    linarith
end RingHeights
#print axioms RingHeights.clear
#print axioms RingHeights.Ht_union
#print axioms RingHeights.gaussian_tail_nf
namespace HeightThetaBounds
open NumberField InfinitePlace Finset
variable {K : Type*} [Field K] [NumberField K] {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
local notation "Pl" => InfinitePlace K

/-- {a : a V_i ∈ Λ for all i}; den V for Λ = O. -/
def den {ι : Type*} (Λ : Submodule (𝓞 K) M) (V : ι → M) : Ideal (𝓞 K) where
  carrier := {a | ∀ i, a • V i ∈ Λ}
  add_mem' := fun ha hb i => by rw [add_smul]; exact Λ.add_mem (ha i) (hb i)
  zero_mem' := fun i => by simp
  smul_mem' := fun c a ha i => by rw [smul_assoc]; exact Λ.smul_mem _ (ha i)
def Tor (Λ : Submodule (𝓞 K) M) : Prop := ∀ m, ∃ a : 𝓞 K, a ≠ 0 ∧ a • m ∈ Λ
lemma den0 {ι : Type*} [Fintype ι] (Λ : Submodule (𝓞 K) M) (h1 : Tor Λ) (V : ι → M) : den Λ V ≠ ⊥ := by
  classical
  choose a a0 ha using h1
  intro h
  have : ∏ i, a (V i) ∈ den Λ V := fun i => by
    rw [← prod_erase_mul univ _ (mem_univ i), mul_smul]; exact Λ.smul_mem _ (ha _)
  rw [h] at this
  exact prod_ne_zero_iff.2 (fun i _ => a0 _) this
lemma one_le {J : Ideal (𝓞 K)} (h0 : J ≠ ⊥) : (1:ℝ) ≤ Ideal.absNorm J := by
  exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h0)
lemma le_norm {P J : Ideal (𝓞 K)} (h : J ≤ P) (h0 : J ≠ ⊥) : (Ideal.absNorm P : ℝ) ≤ Ideal.absNorm J := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h0)) (Ideal.absNorm_dvd_absNorm_of_le h)
lemma square (γ : ℝ) (c y W : ℂ) (this : 0 < 1 + γ * ‖W‖^2) : ‖c‖^2 + γ * ‖y + c * W‖^2 =
    (1 + γ * ‖W‖^2) * ‖((γ / (1 + γ * ‖W‖^2) : ℝ) : ℂ) * (y * (starRingEnd ℂ) W) + c‖^2 + γ / (1 + γ * ‖W‖^2) * ‖y‖^2 := by
  set t := γ / (1 + γ * ‖W‖^2) with ht
  have e : t * (1 + γ * ‖W‖^2) = γ := by rw [ht]; field_simp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at e ⊢
  linear_combination (-(t * (y.re^2 + y.im^2) * (W.re^2 + W.im^2)) - 2 * (c.re * (y.re * W.re + y.im * W.im) +
    c.im * (y.im * W.re - y.re * W.im)) - (y.re^2 + y.im^2)) * e
lemma minmul (a b c N : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 1 ≤ N) (h : c ≤ a * b) : min c N ≤ min a N * min b N := by
  have := min_le_left c N; have := min_le_right c N
  rcases le_total a N with h1 | h1 <;> rcases le_total b N with h2 | h2 <;> simp only [min_eq_left, min_eq_right, h1, h2] <;> nlinarith
lemma one_le_prod_ (f : Pl → ℝ) (h : ∀ w, 1 ≤ f w) : 1 ≤ ∏ w, f w :=
  le_trans (by simp) (prod_le_prod₀ (f := fun _ => (1:ℝ)) (by simp) fun w _ => h w)

open Classical in
/-- The rank-one input (Poisson + Banaszczyk + AM-GM on the dual ideal), a hypothesis: Θ = (1+η)(s/v)^d. -/
def Theta (K : Type*) [Field K] [NumberField K] (κ Θ N0 : ℝ) : Prop :=
  ∀ (J : Ideal (𝓞 K)) (h : InfinitePlace K → ℝ) (z : InfinitePlace K → ℂ), J ≠ ⊥ → (∀ w, 1 ≤ h w) →
    ∑' c : 𝓞 K, (if c ∈ J then ENNReal.ofReal (Real.exp (-κ * ∑ w, h w * ‖z w + w.embedding (c : K)‖^2)) else 0)
      ≤ ENNReal.ofReal (Θ / min (Ideal.absNorm J * ∏ w, h w) N0)

open Classical in
theorem core (κ Θ N0 : ℝ) (κ0 : 0 ≤ κ) (Θ0 : 0 ≤ Θ) (N1 : 1 ≤ N0) (th : Theta K κ Θ N0) (k : ℕ) :
    ∀ (U : Fin k → M) (V : Fin k → K) (a : Fin k → Pl → ℂ) (y : M) (Λ : Submodule (𝓞 K) M) (p : Pl → ℂ) (γ : Pl → ℝ), Tor Λ → (∀ w, 0 ≤ γ w) →
    ∑' d : Fin k → 𝓞 K, (if y + ∑ i, d i • U i ∈ Λ then ENNReal.ofReal (Real.exp (-κ * ∑ w,
      (∑ i, ‖a i w + w.embedding (d i : K)‖^2 + γ w * ‖p w + ∑ i, (a i w + w.embedding (d i : K)) * w.embedding (V i)‖^2))) else 0)
      ≤ ENNReal.ofReal (Θ^k / min (Ideal.absNorm (den Λ U) * ∏ w, (1 + γ w * ∑ i, w (V i)^2)) N0) := by
  induction k with
  | zero =>
    intro U V a y Λ p γ h1 hγ
    have : den Λ U = ⊤ := eq_top_iff.2 fun a _ i => i.elim0
    rw [tsum_fintype, Fintype.sum_unique]
    split_ifs
    · refine ENNReal.ofReal_le_ofReal ?_
      simp [this, N1]
      exact mul_nonneg κ0 (sum_nonneg fun w _ => mul_nonneg (hγ w) (by positivity))
    · simp
  | succ k ih =>
    intro U V a y Λ p γ h1 hγ
    set J := den Λ (fun _ : Unit => U 0)
    set h := fun w : Pl => 1 + γ w * ‖w.embedding (V 0)‖^2 with hh
    have h1' : ∀ w, 1 ≤ h w := fun w => le_add_of_nonneg_right (mul_nonneg (hγ w) (by positivity))
    have h0 : ∀ w, 0 < h w := fun w => lt_of_lt_of_le one_pos (h1' w)
    set Λ' := Λ ⊔ Submodule.span (𝓞 K) {U 0}
    have L1 : Tor Λ' := fun m => (h1 m).imp fun a h => ⟨h.1, Submodule.mem_sup_left h.2⟩
    have g0 : ∀ w, 0 ≤ γ w / h w := fun w => div_nonneg (hγ w) (h0 w).le
    have IH := ih (fun i => U i.succ) (fun i => V i.succ) (fun i => a i.succ) y Λ' p (fun w => γ w / h w) L1 g0
    rw [← (Fin.consEquiv fun _ => 𝓞 K).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine le_trans (ENNReal.tsum_le_tsum fun d => ?_) (le_trans (le_of_eq ENNReal.tsum_mul_right)
      (le_trans (mul_le_mul_left IH (ENNReal.ofReal (Θ / min (Ideal.absNorm J * ∏ w, h w) N0))) ?_))
    · simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      by_cases ex : ∃ c0 : 𝓞 K, y + (c0 • U 0 + ∑ i, d i • U i.succ) ∈ Λ
      swap
      · push Not at ex; simp [ex]
      obtain ⟨c0, hc0⟩ := ex
      have m : y + ∑ i, d i • U i.succ ∈ Λ' := by
        have := Λ'.sub_mem (Submodule.mem_sup_left hc0)
          (Submodule.mem_sup_right (Submodule.smul_mem _ c0 (Submodule.mem_span_singleton_self (U 0))))
        convert this using 1; abel
      rw [if_pos m, ← (Equiv.addLeft c0).tsum_eq]
      set Y := fun w : Pl => p w + ∑ i, (a i.succ w + w.embedding (d i : K)) * w.embedding (V i.succ) with hY
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (th J h (fun w => ((γ w / h w : ℝ) : ℂ) *
        (Y w * (starRingEnd ℂ) (w.embedding (V 0))) + (a 0 w + w.embedding (c0 : K))) (den0 _ h1 _) h1') _)
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun c => ?_
      have iff : y + ((c0 + c) • U 0 + ∑ i, d i • U i.succ) ∈ Λ ↔ c ∈ J := by
        rw [show y + ((c0 + c) • U 0 + ∑ i, d i • U i.succ) = (y + (c0 • U 0 + ∑ i, d i • U i.succ)) + c • U 0 by
          rw [add_smul]; abel, Λ.add_mem_iff_right hc0]
        exact ⟨fun h _ => h, fun h => h ()⟩
      simp only [Equiv.coe_addLeft, iff]
      split_ifs
      · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add, ← sum_add_distrib]
        congr 3
        refine sum_congr rfl fun w _ => ?_
        have s := square (γ w) (a 0 w + w.embedding ((c0 + c : 𝓞 K) : K)) (Y w) (w.embedding (V 0)) (h0 w)
        have e : w.embedding ((c0 + c : 𝓞 K) : K) = w.embedding (c0 : K) + w.embedding (c : K) := by simp
        rw [e] at s ⊢
        rw [add_comm (_ * w.embedding (V 0)), ← add_assoc (p w), add_assoc (_ * _), add_assoc (a 0 w)]
        linear_combination s
      · simp
    · have n1 : 1 ≤ (Ideal.absNorm (den Λ' fun i : Fin k => U i.succ) : ℝ) * ∏ w, (1 + γ w / h w * ∑ i : Fin k, w (V i.succ)^2) :=
        one_le_mul_of_one_le_of_one_le (one_le (den0 _ L1 _))
          (one_le_prod_ _ fun w => le_add_of_nonneg_right (mul_nonneg (g0 w) (by positivity)))
      have n2 : 1 ≤ (Ideal.absNorm J : ℝ) * ∏ w, h w := one_le_mul_of_one_le_of_one_le (one_le (den0 _ h1 _)) (one_le_prod_ _ h1')
      have n3 : 1 ≤ (Ideal.absNorm (den Λ U) : ℝ) * ∏ w, (1 + γ w * ∑ i, w (V i)^2) :=
        one_le_mul_of_one_le_of_one_le (one_le (den0 _ h1 _))
          (one_le_prod_ _ fun w => le_add_of_nonneg_right (mul_nonneg (hγ w) (by positivity)))
      rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) (le_min (by linarith) (by linarith))), div_mul_div_comm, ← pow_succ]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (lt_min (by linarith) (by linarith))
        (minmul _ _ _ _ n1 n2 N1 ?_))
      rw [mul_mul_mul_comm, ← prod_mul_distrib, ← Nat.cast_mul, ← map_mul]
      refine mul_le_mul (le_norm (Ideal.mul_le.2 fun b hb j hj i => ?_) (mul_ne_zero (den0 _ L1 _) (den0 _ h1 _)))
        (le_of_eq (prod_congr rfl fun w _ => ?_))
        (prod_nonneg fun w _ => add_nonneg zero_le_one (mul_nonneg (hγ w) (by positivity))) (by positivity)
      · refine Fin.cases ?_ (fun i => ?_) i
        · rw [mul_smul]; exact Λ.smul_mem _ (hj ())
        · obtain ⟨l, hl, m, hm, e⟩ := Submodule.mem_sup.1 (hb i)
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
          rw [mul_comm, mul_smul, ← e, smul_add, smul_comm]
          exact Λ.add_mem (Λ.smul_mem _ hl) (Λ.smul_mem _ (hj ()))
      · have := (h0 w).ne'
        rw [Fin.sum_univ_succ, add_mul, mul_right_comm, div_mul_cancel₀ _ this, hh]
        simp only [norm_embedding_eq]; ring

open Classical in
/-- **Gaussian mass bound, one row (all uses in coin_all), any k, any cosets, given Theta.** Unnormalised Gaussian mass of
{y + Σ d_i V_i integral, Σ_w |.|² ≤ R} ≤ exp(κ R/b²) Θ^k / min(H_b(V), N0); with κ R/b² = π t this is the numerator
of k0/min(H, N0); the normaliser ≥ ((1-η)(s/v)^d)^k is not part of this statement. -/
theorem gauss_mass (κ Θ N0 b R : ℝ) (κ0 : 0 ≤ κ) (Θ0 : 0 ≤ Θ) (N1 : 1 ≤ N0) (th : Theta K κ Θ N0) (k : ℕ)
    (V : Fin k → K) (a : Fin k → Pl → ℂ) (y : K) (U : Fin k → M) (y' : M) (Λ : Submodule (𝓞 K) M) (tor : Tor Λ) :
    ∑' d : Fin k → 𝓞 K, (if (y' + ∑ i, d i • U i ∈ Λ ∧ ∑ w : Pl, w (y + ∑ i, d i • V i)^2 ≤ R) then
      ENNReal.ofReal (Real.exp (-κ * ∑ w, ∑ i, ‖a i w + w.embedding (d i : K)‖^2)) else 0)
      ≤ ENNReal.ofReal (Real.exp (κ * R / b^2)) *
        ENNReal.ofReal (Θ^k / min (Ideal.absNorm (den Λ U) * ∏ w : Pl, (1 + (b^2)⁻¹ * ∑ i, w (V i)^2)) N0) := by
  refine le_trans ?_ (mul_le_mul_right (core κ Θ N0 κ0 Θ0 N1 th k U V a y' Λ
    (fun w => w.embedding y - ∑ i, a i w * w.embedding (V i)) (fun _ => (b^2)⁻¹) tor
    fun _ => by positivity) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  split_ifs with h1 h2
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have e : ∀ w : Pl, ‖w.embedding y - ∑ i, a i w * w.embedding (V i) +
        ∑ i, (a i w + w.embedding (d i : K)) * w.embedding (V i)‖ = w (y + ∑ i, d i • V i) := fun w => by
      rw [← norm_embedding_eq]; congr 1
      simp [add_mul, sum_add_distrib, Algebra.smul_def]
      rw [← add_assoc, sub_add_cancel]
    simp only [e, sum_add_distrib, ← mul_sum]
    have := mul_le_mul_of_nonneg_left h1.2 (mul_nonneg κ0 (by positivity : 0 ≤ (b^2)⁻¹))
    rw [div_eq_mul_inv]; linarith
  · exact absurd h1.1 h2
  all_goals simp
end HeightThetaBounds
#print axioms HeightThetaBounds.core
#print axioms HeightThetaBounds.gauss_mass

namespace HeightCoinLink
open NumberField InfinitePlace Finset MeasureTheory RingHeights
variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
local notation "r" => Fintype.card (InfinitePlace K)

open Classical in
/-- Gaussian mass bound for the product law on the block I, fixed y. -/
theorem gaussian_mass_pi {ι : Type*} [Countable (𝓞 K)] [MeasurableSpace (𝓞 K)] [DiscreteMeasurableSpace (𝓞 K)]
    (κ Θ N0 b B Zl : ℝ) (κ0 : 0 ≤ κ) (Θ0 : 0 ≤ Θ) (N1 : 1 ≤ N0) (Z0 : 0 < Zl) (th : HeightThetaBounds.Theta K κ Θ N0)
    (a : ι → InfinitePlace K → ℂ) (D : ι → Measure (𝓞 K)) [∀ i, IsProbabilityMeasure (D i)]
    (hD : ∀ i d, D i {d} ≤ ENNReal.ofReal (Real.exp (-κ * ∑ w, ‖a i w + w.embedding (d : K)‖^2) / Zl))
    (q : 𝓞 K) (q0 : q ≠ 0) (ψ : ι → 𝓞 K) (I : Finset ι) (V : ι → K) (y : K × 𝓞 K) :
    Measure.pi (fun i : I => D i) {c | ∃ z : 𝓞 K, rms z ≤ B ∧ algebraMap (𝓞 K) K z - ∑ i : I, algebraMap (𝓞 K) K (c i) * V i = y.1 ∧ q ∣ z - ∑ i : I, c i * ψ i - y.2}
      ≤ ENNReal.ofReal (Real.exp (κ * (r * B^2) / b^2) * (Θ / Zl)^I.card / min (Ht q ψ b I V) N0) := by
  set e := I.equivFin.symm
  let Λ : Submodule (𝓞 K) (K × 𝓞 K) :=
    { carrier := {m | ∃ n : 𝓞 K, algebraMap (𝓞 K) K n = m.1 ∧ q ∣ m.2 - n}
      add_mem' := fun ⟨n, h1, h2⟩ ⟨m, h3, h4⟩ => ⟨n + m, by simp [h1, h3], by convert h2.add h4 using 1; simp; ring⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c m ⟨n, h1, h2⟩ => ⟨c * n, by rw [map_mul, h1, Prod.smul_fst, Algebra.smul_def],
        by convert h2.mul_left c using 1; simp; ring⟩ }
  have mem : ∀ (x : 𝓞 K) (v : K) (p : 𝓞 K), x • (v, p) ∈ Λ ↔
      ∃ n : 𝓞 K, algebraMap (𝓞 K) K n = algebraMap (𝓞 K) K x * v ∧ q ∣ x * p - n := fun x v p => by
    rw [← Algebra.smul_def]; rfl
  have tor : HeightThetaBounds.Tor Λ := fun m => by
    obtain ⟨x, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (den0 (ψ := fun _ : Unit => m.2) q0 univ fun _ => m.1)
    exact ⟨x, h2, (mem x m.1 m.2).2 (h1 () (mem_univ _))⟩
  have H := HeightThetaBounds.gauss_mass κ Θ N0 b (r * B^2) κ0 Θ0 N1 th I.card (fun j => V (e j)) (fun j => a (e j)) y.1
    (fun j => (V (e j), ψ (e j))) y Λ tor
  have hd : HeightThetaBounds.den Λ (fun j => (V (e j), ψ (e j))) = den q ψ I V := by
    ext x
    refine ⟨fun h i hi => ?_, fun h j => (mem _ _ _).2 (h (e j) (e j).2)⟩
    simpa using (mem _ _ _).1 (h (e.symm ⟨i, hi⟩))
  have hH : Ideal.absNorm (den q ψ I V) * ∏ w : InfinitePlace K, (1 + (b^2)⁻¹ * ∑ j, w (V (e j))^2) = Ht q ψ b I V := by
    unfold Ht; congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [e.sum_comp (fun i : I => w (V i)^2), sum_coe_sort I (fun i => w (V i)^2), div_eq_inv_mul]
  rw [hd, hH] at H
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete,
    ← (Equiv.arrowCongr e (Equiv.refl (𝓞 K))).tsum_eq]
  refine le_trans (ENNReal.tsum_le_tsum fun d => ?_) (le_trans (le_of_eq ENNReal.tsum_mul_left)
    (le_trans (mul_le_mul_right H (ENNReal.ofReal ((Zl^I.card)⁻¹))) (le_of_eq ?_)))
  · rw [Set.indicator_apply]
    split_ifs with h1 h2
    · rw [Measure.pi_singleton]
      refine le_trans (prod_le_prod' fun i _ => hD i _) (le_of_eq ?_)
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul (by positivity), prod_div_distrib,
        ← Real.exp_sum, ← mul_sum, ← e.sum_comp, sum_comm, div_eq_inv_mul]
      simp
    · exfalso
      obtain ⟨z, z1, z2, z3⟩ := h1
      have : y.1 + ∑ j, d j • V (e j) = algebraMap (𝓞 K) K z := by
        rw [← z2, ← e.sum_comp]; simp [Algebra.smul_def]
      rw [this] at h2
      refine h2 ⟨⟨z, by rw [← this]; simp [Prod.fst_sum], ?_⟩, ?_⟩
      · rw [← e.sum_comp] at z3
        convert z3.neg_right using 1
        simp [Prod.snd_sum]; ring
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) z1 2
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ r0, mul_comm] at this
      exact this
    all_goals simp
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [div_pow]; ring

open Classical in
/-- The hypotheses tall and point of gaussian_tail_nf for independent Gaussian coins, eps0 = k0/N0 with
k0 = exp(κ r B²/b²)(Θ/Zl)^n; point mass ≤ 1/Zl. Assumed: Theta and the normaliser bound in hD. -/
theorem link {X ι : Type*} [Fintype X] [Fintype ι] [Countable (𝓞 K)] [MeasurableSpace (𝓞 K)] [DiscreteMeasurableSpace (𝓞 K)]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (ν : X → ENNReal) (hν : ∑ x, ν x = 1)
    (κ Θ N0 b B Zl : ℝ) (κ0 : 0 ≤ κ) (N1 : 1 ≤ N0) (Z0 : 0 < Zl) (ZΘ : Zl ≤ Θ) (th : HeightThetaBounds.Theta K κ Θ N0)
    (a : X → ι → InfinitePlace K → ℂ) (D : X → ι → Measure (𝓞 K)) [∀ x i, IsProbabilityMeasure (D x i)]
    (hD : ∀ x i d, D x i {d} ≤ ENNReal.ofReal (Real.exp (-κ * ∑ w, ‖a x i w + w.embedding (d : K)‖^2) / Zl))
    (q : 𝓞 K) (q0 : q ≠ 0) (ψ : ι → 𝓞 K) :
    (∀ I V (y : _ → K × 𝓞 K), N0 < Ht q ψ b I V → RingViewUnique.Off I y → (∑ x, ν x • (Measure.pi (D x)).map (Prod.mk x))
      {ω | ∃ z : 𝓞 K, rms z ≤ B ∧ algebraMap (𝓞 K) K z - ∑ i ∈ I, algebraMap (𝓞 K) K (ω.2 i) * V i = (y ω).1 ∧
        q ∣ z - ∑ i ∈ I, ω.2 i * ψ i - (y ω).2}
      ≤ ENNReal.ofReal (Real.exp (κ * (r * B^2) / b^2) * (Θ / Zl)^Fintype.card ι / N0)) ∧
    ∀ i (y : _ → 𝓞 K), RingViewUnique.Off {i} y → (∑ x, ν x • (Measure.pi (D x)).map (Prod.mk x)) {ω | ω.2 i = y ω}
      ≤ ENNReal.ofReal (1 / Zl) := by
  constructor
  · intro I V y h hy
    have := RingViewUnique.fubini ν hν D I (fun c (y : K × 𝓞 K) => ∃ z : 𝓞 K, rms z ≤ B ∧
      algebraMap (𝓞 K) K z - ∑ i : I, algebraMap (𝓞 K) K (c i) * V i = y.1 ∧ q ∣ z - ∑ i : I, c i * ψ i - y.2) _
      (fun x y => by convert gaussian_mass_pi κ Θ N0 b B Zl κ0 (Z0.le.trans ZΘ) N1 Z0 th (a x) (D x) (hD x) q q0 ψ I V y) y hy
    refine le_trans (le_trans (le_of_eq ?_) this) (ENNReal.ofReal_le_ofReal ?_)
    · congr 1; ext ω
      simp only [Set.mem_setOf_eq, sum_coe_sort I (fun i => algebraMap (𝓞 K) K (ω.2 i) * V i), sum_coe_sort I (fun i => ω.2 i * ψ i)]
    · rw [min_eq_right h.le]
      gcongr
      · exact (one_le_div Z0).2 ZΘ
      · exact card_le_univ I
  · intro i y hy
    refine RingViewUnique.fubini ν hν D {i} (fun c y => c ⟨i, mem_singleton_self i⟩ = y) _ (fun x y => ?_) y hy
    have := (measurePreserving_eval (fun j : ({i} : Finset ι) => D x j) ⟨i, mem_singleton_self i⟩).measure_preimage
      (s := {y}) MeasurableSet.of_discrete.nullMeasurableSet
    refine le_trans (le_of_eq this) ((hD x i y).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
end HeightCoinLink
#print axioms HeightCoinLink.gaussian_mass_pi
#print axioms HeightCoinLink.link

namespace RingViewTails
open NumberField InfinitePlace Finset MeasureTheory RingHeights Polynomial
variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
local notation "r" => Fintype.card (InfinitePlace K)
local notation "Pl" => InfinitePlace K

/-- Second rank-one input (same Poisson + Banaszczyk bound, wider Gaussian on O), a hypothesis. -/
def ThetaWide (K : Type*) [Field K] [NumberField K] (κ Θ : ℝ) : Prop :=
  ∀ (h : InfinitePlace K → ℝ) (z : InfinitePlace K → ℂ), (∀ w, 0 < h w ∧ h w ≤ 1) →
    ∑' c : 𝓞 K, ENNReal.ofReal (Real.exp (-κ * ∑ w, h w * ‖z w + w.embedding (c : K)‖^2)) ≤ ENNReal.ofReal (Θ / ∏ w, h w)

theorem mgf (κ Θ : ℝ) (Θ0 : 0 ≤ Θ) (th : ThetaWide K κ Θ) (k : ℕ) :
    ∀ (V a : Fin k → Pl → ℂ) (γ : Pl → ℝ), (∀ w, γ w ≤ 0 ∧ 0 < 1 + γ w * ∑ i, ‖V i w‖^2) →
    ∑' d : Fin k → 𝓞 K, ENNReal.ofReal (Real.exp (-κ * ∑ w,
      (∑ i, ‖a i w + w.embedding (d i : K)‖^2 + γ w * ‖∑ i, (a i w + w.embedding (d i : K)) * V i w‖^2)))
      ≤ ENNReal.ofReal (Θ^k / ∏ w, (1 + γ w * ∑ i, ‖V i w‖^2)) := by
  induction k with
  | zero => intro V a γ _; rw [tsum_fintype]; simp
  | succ k ih =>
    intro V a γ hγ
    set h := fun w : Pl => 1 + γ w * ‖V 0 w‖^2 with hh
    have h0 : ∀ w, 0 < h w ∧ h w ≤ 1 := fun w => by
      have := hγ w
      rw [Fin.sum_univ_succ] at this
      have s : 0 ≤ ∑ i : Fin k, ‖V i.succ w‖^2 := by positivity
      constructor <;> simp only [hh] <;> nlinarith [sq_nonneg ‖V 0 w‖, mul_nonneg (neg_nonneg.2 this.1) s]
    have e : ∀ w, (1 + γ w / h w * ∑ i : Fin k, ‖V i.succ w‖^2) * h w = 1 + γ w * ∑ i, ‖V i w‖^2 := fun w => by
      rw [Fin.sum_univ_succ, add_mul, mul_right_comm, div_mul_cancel₀ _ (h0 w).1.ne', hh]; ring
    have g0 : ∀ w, γ w / h w ≤ 0 ∧ 0 < 1 + γ w / h w * ∑ i : Fin k, ‖V i.succ w‖^2 := fun w =>
      ⟨div_nonpos_of_nonpos_of_nonneg (hγ w).1 (h0 w).1.le, (mul_pos_iff_of_pos_right (h0 w).1).1 (e w ▸ (hγ w).2)⟩
    have IH := ih (fun i => V i.succ) (fun i => a i.succ) (fun w => γ w / h w) g0
    rw [← (Fin.consEquiv fun _ => 𝓞 K).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine le_trans (ENNReal.tsum_le_tsum fun d => ?_) (le_trans (le_of_eq ENNReal.tsum_mul_right)
      (le_trans (mul_le_mul_left IH (ENNReal.ofReal (Θ / ∏ w, h w))) (le_of_eq ?_)))
    · simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      set Y := fun w : Pl => ∑ i : Fin k, (a i.succ w + w.embedding (d i : K)) * V i.succ w with hY
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (th h (fun w => ((γ w / h w : ℝ) : ℂ) *
        (Y w * (starRingEnd ℂ) (V 0 w)) + a 0 w) h0) _)
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun c => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add, ← sum_add_distrib]
      congr 3
      refine sum_congr rfl fun w _ => ?_
      have s := HeightThetaBounds.square (γ w) (a 0 w + w.embedding (c : K)) (Y w) (V 0 w) (h0 w).1
      rw [add_comm (_ * V 0 w), add_assoc (_ * _)]
      linear_combination s
    · rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) (prod_nonneg fun w _ => (g0 w).2.le)), div_mul_div_comm,
        ← pow_succ, ← prod_mul_distrib]
      simp only [e]

open Classical in
theorem tail_pi {ι : Type*} [Countable (𝓞 K)] [MeasurableSpace (𝓞 K)] [DiscreteMeasurableSpace (𝓞 K)]
    (κ Θ Zl t θ A : ℝ) (κ0 : 0 ≤ κ) (Θ0 : 0 ≤ Θ) (Z0 : 0 < Zl) (t0 : 0 < t) (θ0 : 0 ≤ θ) (θ1 : θ < 1) (A0 : 0 ≤ A) (th : ThetaWide K κ Θ)
    (l : ι → 𝓞 K) (D : ι → Measure (𝓞 K)) [∀ i, IsProbabilityMeasure (D i)]
    (hD : ∀ i d, D i {d} ≤ ENNReal.ofReal (Real.exp (-κ * ∑ w : Pl, ‖w.embedding (l i : K) / 2 + w.embedding (d : K)‖^2) / Zl))
    (I : Finset ι) (n : ι → 𝓞 K) (hn : ∀ w : Pl, ∑ i ∈ I, w (n i : K)^2 ≤ t^2) :
    Measure.pi (fun i : I => D i) {c | ¬ rms (∑ i : I, n i * (l i + 2 * c i)) ≤ 2 * A}
      ≤ ENNReal.ofReal (Real.exp (-(κ * (θ / t^2) * (r * A^2))) * (Θ / Zl)^I.card / (1 - θ)^r) := by
  set e := I.equivFin.symm
  have b : ∀ w : Pl, 1 - θ ≤ 1 + -(θ / t^2) * ∑ j, ‖w.embedding (n (e j) : K)‖^2 := fun w => by
    simp only [norm_embedding_eq]
    rw [e.sum_comp (fun i : I => w (n i : K)^2), sum_coe_sort I (fun i => w (n i : K)^2)]
    have := mul_le_mul_of_nonneg_left (hn w) (show 0 ≤ θ / t^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have H := mgf κ Θ Θ0 th I.card (fun j w => w.embedding (n (e j) : K)) (fun j w => w.embedding (l (e j) : K) / 2)
    (fun _ => -(θ / t^2)) fun w => ⟨neg_nonpos.2 (by positivity), by linarith [b w]⟩
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete,
    ← (Equiv.arrowCongr e (Equiv.refl (𝓞 K))).tsum_eq]
  refine le_trans (ENNReal.tsum_le_tsum fun d => ?_) (le_trans (le_of_eq ENNReal.tsum_mul_left)
    (le_trans (mul_le_mul_right H (ENNReal.ofReal ((Zl^I.card)⁻¹ * Real.exp (-(κ * (θ / t^2) * (r * A^2)))))) ?_))
  · rw [Set.indicator_apply]
    split_ifs with h1
    swap
    · simp
    rw [Measure.pi_singleton]
    refine le_trans (prod_le_prod' fun i _ => hD i _) ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul (by positivity), prod_div_distrib,
      ← Real.exp_sum, ← mul_sum, ← e.sum_comp, sum_comm, div_eq_inv_mul, mul_assoc, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (by simp) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity))
    have h2 := (Real.lt_sqrt (by positivity)).1 (not_le.1 h1)
    rw [lt_div_iff₀ r0, ← e.sum_comp] at h2
    have h3 : ∀ w : Pl, w ((∑ j, n (e j) * (l (e j) + 2 * d j) : 𝓞 K) : K)^2 =
        4 * ‖∑ j, (w.embedding (l (e j) : K) / 2 + w.embedding (d j : K)) * w.embedding (n (e j) : K)‖^2 := fun w => by
      have : w.embedding ((∑ j, n (e j) * (l (e j) + 2 * d j) : 𝓞 K) : K) =
          2 * ∑ j, (w.embedding (l (e j) : K) / 2 + w.embedding (d j : K)) * w.embedding (n (e j) : K) := by
        rw [mul_sum]
        change (w.embedding.comp (algebraMap (𝓞 K) K)) _ = ∑ j, 2 * (((w.embedding.comp (algebraMap (𝓞 K) K)) _ / 2 +
          (w.embedding.comp (algebraMap (𝓞 K) K)) _) * (w.embedding.comp (algebraMap (𝓞 K) K)) _)
        simp only [map_sum, map_mul, map_add, map_ofNat]
        exact sum_congr rfl fun _ _ => by ring
      rw [← norm_embedding_eq, this, norm_mul, mul_pow]; norm_num
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, id, Equiv.symm_apply_apply, h3, ← mul_sum,
      sum_add_distrib] at h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h2.le (show 0 ≤ κ * (θ / t^2) by positivity)]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have p : (1 - θ)^r ≤ ∏ w : Pl, (1 + -(θ / t^2) * ∑ j, ‖w.embedding (n (e j) : K)‖^2) :=
      le_trans (by simp) (prod_le_prod₀ (f := fun _ => 1 - θ) (fun _ _ => by linarith) fun w _ => b w)
    have := div_le_div_of_nonneg_left (pow_nonneg Θ0 I.card) (pow_pos (by linarith) _) p
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
    rw [div_pow]; ring

open Classical in
/-- **coin_all end to end, any modulus**: x ← ν (point mass ≤ ρ), ch_i = l_i/2 + d_i independent Gaussians.
Only Theta, ThetaWide and the normaliser bound (hD) are assumed. With κ r B²/b² = π t:
eps0 = e^(πt)(Θ/Zl)^(k'+1)/N0, eps_g = e^(-θ π t g²)(Θ/Zl)^(k'+1)/(1-θ)^r. -/
theorem gaussian_tail_full {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    [Countable (𝓞 K)] [MeasurableSpace (𝓞 K)] [DiscreteMeasurableSpace (𝓞 K)]
    (q : ℕ) (q0 : (q : 𝓞 K) ≠ 0) (red : 𝓞 K →+* F) (ker : ∀ x, red x = 0 ↔ 2 ∣ x)
    (Z : F[X]) (k' : ℕ) (hk : k' < Z.natDegree) (T B τ g N0 b M κ Θ Zl θ : ℝ) (T0 : 0 ≤ T) (τ0 : 0 < τ) (b0 : 0 < b) (M0 : 0 ≤ M)
    (Q1 : 8 * T * B < q) (Q2 : 4 * τ * (1 + g) * B < q) (N1 : 1 ≤ N0) (N2 : N0 < 4^r)
    (hτ : 2^r * √|(NumberField.discr K : ℝ)| * N0^2 < (Real.pi * τ^2)^r) (hM : b * M ≤ 2 * g * B)
    (κ0 : 0 ≤ κ) (NZ : N0 ≤ Zl) (ZΘ : Zl ≤ Θ) (θ0 : 0 ≤ θ) (θ1 : θ < 1) (th : HeightThetaBounds.Theta K κ Θ N0) (th' : ThetaWide K κ Θ)
    (ν : F → ENNReal) (hν : ∑ x, ν x = 1) (ρ : ENNReal) (hρ : ∀ x, ν x ≤ ρ)
    (l c'' : F → Fin (k'+1) → 𝓞 K) (hl : ∀ x i, Z.eval x ≠ 0 → red (l x i) = x ^ i.val / Z.eval x)
    (D : F → Fin (k'+1) → Measure (𝓞 K)) [∀ x i, IsProbabilityMeasure (D x i)]
    (hD : ∀ x i d, D x i {d} ≤ ENNReal.ofReal (Real.exp (-κ * ∑ w : Pl, ‖w.embedding (l x i : K) / 2 + w.embedding (d : K)‖^2) / Zl))
    (φ0 φ0'' : 𝓞 K) (φ : Fin (k'+1) → 𝓞 K) (P : F × (Fin (k'+1) → 𝓞 K) → Prop) (v v'' : F × (Fin (k'+1) → 𝓞 K) → 𝓞 K)
    (hP : ∀ ω, P ω → Z.eval ω.1 ≠ 0 ∧ rms (v ω) ≤ B ∧ rms (v'' ω) ≤ B ∧
      (q : 𝓞 K) ∣ v ω - (φ0 + ∑ i, (l ω.1 i + 2 * ω.2 i) * φ i) ∧ (q : 𝓞 K) ∣ v'' ω - (φ0'' + ∑ i, c'' ω.1 i * φ i))
    (filt : ∀ ω, P ω → (∀ i (w : Pl), w ((l ω.1 i + 2 * ω.2 i : 𝓞 K) : K) ≤ 2 * T) ∧ ∑ i, rms (c'' ω.1 i)^2 ≤ M^2)
    (μ : Measure (F × (Fin (k'+1) → 𝓞 K))) (hμ : μ = ∑ x, ν x • (Measure.pi (D x)).map (Prod.mk x)) (ε0 εg : ENNReal)
    (h0 : ε0 = ENNReal.ofReal (Real.exp (κ * (r * B^2) / b^2) * (Θ / Zl)^(k'+1) / N0))
    (hg : εg = ENNReal.ofReal (Real.exp (-(θ * g^2 * (κ * (r * B^2) / b^2))) * (Θ / Zl)^(k'+1) / (1 - θ)^r)) :
    μ {ω | P ω} ≤ max ε0 (Z.natDegree * ρ) + εg ∨ ∃ (u : Fin (k'+1) → F) (y y'' : F),
      μ {ω | P ω ∧ ¬ (red (v ω) = y + ∑ i, u i * (ω.1 ^ i.val / Z.eval ω.1) ∧
        red (v'' ω) = y'' + ∑ i, u i * red (c'' ω.1 i))} ≤ εg := by
  have Z0 : 0 < Zl := by linarith
  have o : 1 ≤ Θ / Zl := (one_le_div Z0).2 ZΘ
  obtain ⟨L1, L2⟩ := HeightCoinLink.link ν hν κ Θ N0 b B Zl κ0 N1 Z0 ZΘ th (fun x i w => w.embedding (l x i : K) / 2) D hD q q0 (fun i => 2 * φ i)
  subst hμ h0 hg
  refine gaussian_tail_nf q red ker Z k' hk T B τ g N0 b M T0 τ0.le b0 M0 Q1 Q2 N1 N2 hτ hM q0 φ _ _ _ ρ l c'' hl (fun S => ?_)
    (fun i y hy => (L2 i y hy).trans (ENNReal.ofReal_le_ofReal ?_)) (fun I V y h hy => by simpa using L1 I V y h hy)
    (fun I n hn => ?_) φ0 φ0'' P v v'' hP filt
  · rw [Measure.coe_finset_sum, Finset.sum_apply]
    calc _ ≤ ∑ x, if x ∈ S then ρ else 0 := by
          refine sum_le_sum fun x _ => ?_
          rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
          split_ifs with h <;> simp [h, hρ]
      _ = _ := by simp
  · exact div_le_div₀ (by positivity) (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ o))
      (by linarith) NZ
  · have gB : 0 ≤ τ * g * B := by nlinarith [mul_nonneg b0.le M0]
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    refine le_trans (sum_le_sum fun x _ => ?_) (le_of_eq (by rw [← sum_mul, hν, one_mul]))
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    gcongr
    have := RingViewUnique.fubini (X := Unit) (A := Unit) (fun _ => 1) (by simp) (fun _ => D x) I
      (fun c _ => ¬ rms (∑ i : I, n i * (l x i + 2 * c i)) ≤ 2 * (τ * g * B)) _
      (fun _ _ => by convert tail_pi κ Θ Zl (τ * b) θ (τ * g * B) κ0 (by linarith) Z0 (by positivity) θ0 θ1 gB th' (l x) (D x) (hD x) I n hn)
      (fun _ => ()) (fun _ _ _ _ => rfl)
    rw [Fintype.sum_unique, one_smul, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at this
    refine le_trans (le_trans (le_of_eq ?_) this) (ENNReal.ofReal_le_ofReal ?_)
    · congr 1; ext c
      simp only [Set.mem_preimage, Set.mem_setOf_eq, sum_coe_sort I (fun i => n i * (l x i + 2 * c i)), mul_assoc]
    · have : 0 < 1 - θ := by linarith
      rw [show κ * (θ / (τ * b)^2) * (r * (τ * g * B)^2) = θ * g^2 * (κ * (r * B^2) / b^2) by field_simp]
      gcongr
      exact (card_le_univ I).trans (by simp)
end RingViewTails
#print axioms RingViewTails.tail_pi
#print axioms RingViewTails.gaussian_tail_full
