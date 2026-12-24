import Support.SeededPinDefs

/-! Seeded pin generators, trace classes, explicit coins for γ. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

section Prob
lemma amgm {J : Type} [Fintype J] (z : J → ℚ) (hz : ∀ i, 0 ≤ z i) {c : ℚ} (hp : 0 < Fintype.card J)
    (h : ∑ i, z i ≤ Fintype.card J * c) : ∏ i, z i ≤ c ^ Fintype.card J := by
  set t := Fintype.card J with ht
  have hq : (0 : ℝ) < t := by exact_mod_cast hp
  have hz' : ∀ i, (0 : ℝ) ≤ z i := fun i => by exact_mod_cast hz i
  have key := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (t : ℝ)⁻¹) (fun i => (z i : ℝ))
    (fun _ _ => by positivity) (by simp [← ht, mul_inv_cancel₀ hq.ne']) (fun i _ => hz' i)
  have h2 : (∏ i, (z i : ℝ) ^ (t : ℝ)⁻¹) ^ t = ∏ i, (z i : ℝ) := by
    rw [← prod_pow]
    exact prod_congr rfl fun i _ => Real.rpow_inv_natCast_pow (hz' i) hp.ne'
  have h3 : (∑ i, (z i : ℝ)) ≤ t * c := by exact_mod_cast h
  have : ∏ i, (z i : ℝ) ≤ (c : ℝ) ^ t := by
    rw [← h2]
    apply pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (hz' i) _)
    rw [← mul_sum] at key
    refine key.trans ?_
    rwa [inv_mul_le_iff₀ hq]
  exact_mod_cast this

open Classical in
lemma Pr_eq_Ex {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : Pr p = Ex fun ω => if p ω then 1 else 0 := by
  unfold Pr Ex; rw [sum_boole]

lemma Ex_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : Ex f ≤ Ex g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (by positivity)

lemma Ex_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℚ) : Ex (fun ω => f ω + g ω) = Ex f + Ex g := by
  unfold Ex; rw [sum_add_distrib, add_div]

lemma Ex_const_le {Ω : Type*} [Fintype Ω] {c : ℚ} (hc : 0 ≤ c) : Ex (fun _ : Ω => c) ≤ c := by
  unfold Ex
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc]
  exact mul_le_of_le_one_right hc (div_self_le_one _)

lemma Ex_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    Ex f = Ex fun a => Ex fun b => f (a, b) := by
  unfold Ex
  rw [Fintype.sum_prod_type, ← sum_div, Fintype.card_prod, div_div, Nat.cast_mul, mul_comm]

lemma Ex_pi {J : Type} [Fintype J] [DecidableEq J] {O : J → Type} [∀ j, Fintype (O j)]
    (f : ∀ j, O j → ℚ) : Ex (fun ω : ∀ j, O j => ∏ j, f j (ω j)) = ∏ j, Ex (f j) := by
  unfold Ex
  rw [prod_div_distrib, prod_univ_sum, Fintype.card_pi, Nat.cast_prod, Fintype.piFinset_univ]

lemma Pr_le_one {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : Pr p ≤ 1 := by
  rw [Pr_eq_Ex]
  exact (Ex_mono fun ω => by split_ifs <;> norm_num).trans (Ex_const_le zero_le_one)

lemma Pr_step {α β : Type*} [Fintype α] [Fintype β] (bad : α → Prop) (p : α × β → Prop) {c : ℚ}
    (hc : 0 ≤ c) (h : ∀ a, ¬ bad a → Pr (fun b => p (a, b)) ≤ c) : Pr p ≤ Pr bad + c := by
  classical
  rw [Pr_eq_Ex, Pr_eq_Ex bad, Ex_prod]
  refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add le_rfl (Ex_const_le hc)))
  rw [← Pr_eq_Ex fun b => p (a, b)]
  by_cases e : bad a
  · simp only [e, ite_true]; linarith [Pr_le_one fun b => p (a, b)]
  · simpa [e] using h a e

/-- Pr is invariant under a bijection of the coins -/
lemma Pr_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop) :
    Pr (fun a => p (e a)) = Pr p := by
  classical
  rw [Pr_eq_Ex, Pr_eq_Ex]; unfold Ex
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp fun b => if p b then (1 : ℚ) else 0

lemma Pr_bij {α β : Type*} [Fintype α] [Fintype β] {f : α → β} (hf : Function.Bijective f)
    (p : β → Prop) : Pr (fun a => p (f a)) = Pr p := Pr_equiv (Equiv.ofBijective f hf) p

open Classical in
/-- independent nodes, mean collision chance ≤ ep -/
lemma prod_mom {J : Type} [Fintype J] [DecidableEq J] {O : J → Type} [∀ j, Fintype (O j)]
    (col : ∀ j, O j → Prop) {ep om : ℚ} (h0 : 0 ≤ om) (hp : 0 < Fintype.card J)
    (h : ∑ j, Pr (col j) ≤ Fintype.card J * ep) :
    Ex (fun ω : ∀ j, O j => om ^ (univ.filter fun j => ¬ col j (ω j)).card) ≤
      (ep + om) ^ Fintype.card J := by
  have e : ∀ ω : ∀ j, O j, om ^ (univ.filter fun j => ¬ col j (ω j)).card =
      ∏ j, (fun j o => if col j o then 1 else om) j (ω j) := fun ω => by
    simp [prod_ite]
  simp only [e]
  rw [Ex_pi fun j o => if col j o then (1 : ℚ) else om]
  refine amgm _ (fun j => div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (by positivity)) hp ?_
  refine (sum_le_sum (g := fun j => Pr (col j) + om) fun j _ => ?_).trans ?_
  · rw [Pr_eq_Ex]
    refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add le_rfl (Ex_const_le h0)))
    split_ifs <;> linarith
  · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; linarith
end Prob

variable {F R J K C : Type} [Field F] [Fintype R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K]

theorem sep_of [FiniteDimensional F K] {ξ : J → K} {D : ℕ} (hD : ∀ j, D ≤ (minpoly F (ξ j)).natDegree)
    (hi : Function.Injective fun j => minpoly F (ξ j)) : Sep F ξ D := by
  classical
  intro h h0
  have hI : ∀ j, IsIntegral F (ξ j) := fun j => .of_finite F _
  have : ∏ j ∈ univ.filter fun j => aeval (ξ j) h = 0, minpoly F (ξ j) ∣ h :=
    Finset.prod_dvd_of_coprime (fun a _ b _ e => (minpoly.irreducible (hI a)).coprime_iff_not_dvd.2
      fun d => e (hi (eq_of_monic_of_associated (minpoly.monic (hI a)) (minpoly.monic (hI b))
        ((minpoly.irreducible (hI a)).associated_of_dvd (minpoly.irreducible (hI b)) d))))
      fun j hj => minpoly.dvd F _ (mem_filter.1 hj).2
  refine le_trans ?_ (natDegree_le_of_dvd this h0)
  rw [natDegree_prod_of_monic _ _ fun j _ => minpoly.monic (hI j), mul_comm]
  exact card_nsmul_le_sum _ _ _ fun j _ => hD j

section Roots
open Classical in
lemma Pr_sub (A : Finset K) (p : K → Prop) : Pr (fun ξ : A => p ξ.1) = ((A.filter p).card : ℚ) / A.card := by
  unfold Pr
  rw [Fintype.card_coe]
  congr 2
  refine card_bij (fun a _ => a.1) (fun a h => mem_filter.2 ⟨a.2, (mem_filter.1 h).2⟩)
    (fun _ _ _ _ e => Subtype.ext e) fun b hb => ⟨⟨b, (mem_filter.1 hb).1⟩, by simpa using UniformProbability.mf hb, rfl⟩

open Classical in
lemma roots_le (A : Finset K) {P : K[X]} (hP : P ≠ 0) :
    (A.filter fun a => P.eval a = 0).card ≤ P.natDegree :=
  card_le_degree_of_subset_roots fun a ha => by
    have := (mem_filter.1 ha).2; simpa [hP] using this

/-- the roots are shared among disjoint classes -/
lemma roots_shared (A : J → Finset K) (hA : Pairwise fun j j' => Disjoint (A j) (A j')) {N : ℕ}
    (hN : ∀ j, (A j).card = N) {P : K[X]} (hP : P ≠ 0) {δ : ℕ} (hd : P.natDegree ≤ δ) :
    ∑ j, Pr (fun ξ : A j => P.eval ξ.1 = 0) ≤ δ / (N : ℚ) := by
  classical
  simp only [Pr_sub _ fun a => P.eval a = 0, hN, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := (roots_le (univ.biUnion A) hP).trans hd
  rw [filter_biUnion, card_biUnion fun a _ b _ e =>
    disjoint_filter_filter (hA e)] at this
  exact_mod_cast this

lemma Pr_pow [Fintype K] {w : ℕ} {c : Fin w → K} (hc : c ≠ 0) :
    Pr (fun a : K => ∑ t : Fin w, a ^ (t : ℕ) * c t = 0) ≤ ((w - 1 : ℕ) : ℚ) / Fintype.card K := by
  classical
  obtain ⟨t0, h0⟩ := Function.ne_iff.1 hc
  have hP : (∑ t : Fin w, monomial (t : ℕ) (c t) : K[X]) ≠ 0 := fun e => h0 (by
    have := congrArg (coeff · t0) e
    simpa [coeff_monomial, Fin.val_inj] using this)
  have := (roots_le univ hP).trans (natDegree_sum_le_of_forall_le _ _ (n := w - 1) fun t _ =>
    (natDegree_monomial_le _).trans (by have := t.2; omega))
  unfold Pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  convert this using 3
  simp [eval_finsetSum, mul_comm]
end Roots

section Pack
variable {w : ℕ} (e : R → Fin w × C) (be : C → K)
/-- the packed row t -/
noncomputable def pk (b : R → F[X]) (t : Fin w) : K[X] :=
  ∑ i with (e i).1 = t, Polynomial.C (be (e i).2) * (b i).map (algebraMap F K)

lemma pk_deg {b : R → F[X]} {δ : ℕ} (h : ∀ i, (b i).natDegree ≤ δ) (t) : (pk e be b t).natDegree ≤ δ :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (h i))

lemma pk_eval (b : R → F[X]) (ξ a : K) : ∑ i, a ^ ((e i).1 : ℕ) * be (e i).2 * aeval ξ (b i) =
    ∑ t : Fin w, a ^ (t : ℕ) * (pk e be b t).eval ξ := by
  rw [← sum_fiberwise univ fun i => (e i).1]
  refine sum_congr rfl fun t _ => ?_
  rw [pk, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2, eval_mul, eval_C, eval_map_algebraMap, mul_assoc]

variable {e be}
lemma pk_ne (he : Function.Injective e) (hb : LinearIndependent F be) {b : R → F[X]} (h : b ≠ 0) :
    ∃ t, pk e be b t ≠ 0 := by
  by_contra! hz
  refine h ?_
  ext i n
  have := congrArg (coeff · n) (hz (e i).1)
  simp only [pk, finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at this
  have li := hb.comp (fun l : {l // (e l).1 = (e i).1} => (e l.1).2) fun a b h =>
    Subtype.ext (he (Prod.ext (a.2.trans b.2.symm) h))
  refine Fintype.linearIndependent_iff.1 li (fun l => (b l.1).coeff n) ?_ ⟨i, rfl⟩
  rw [sum_subtype (p := fun l => (e l).1 = (e i).1) _ (by simp)] at this
  rw [← this]
  exact sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]; rfl

lemma node_two [Fintype K] (A : Finset K) {b : R → F[X]} (t : Fin w) :
    Pr (fun o : A × K => ∑ i, o.2 ^ ((e i).1 : ℕ) * be (e i).2 * aeval o.1.1 (b i) = 0) ≤
      Pr (fun ξ : A => (pk e be b t).eval ξ.1 = 0) + ((w - 1 : ℕ) : ℚ) / Fintype.card K :=
  Pr_step _ _ (by positivity) fun ξ h => by
    simp only [pk_eval]
    exact Pr_pow fun z => h (congrFun z t)

/-- two coins a node, disjoint classes -/
theorem gen_two [Fintype K] (he : Function.Injective e) (hb : LinearIndependent F be)
    (hp : 0 < Fintype.card J) (A : J → Finset K) (hA : Pairwise fun j j' => Disjoint (A j) (A j'))
    {N D : ℕ} (hN : ∀ j, (A j).card = N) (hS : ∀ ξ : J → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) (δmax : ℕ) :
    SGen F (fun (ω : ∀ j, A j × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ ((e i).1 : ℕ) * be (e i).2) D δmax 0
      (fun δ om => (δ / (Fintype.card J * N : ℚ) + ((w - 1 : ℕ) : ℚ) / Fintype.card K + om) ^
        Fintype.card J) := by
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).1.2)).le, fun _ _ _ => by positivity,
    fun δ _ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t, ht⟩ := pk_ne he hb b0
  refine prod_mom (O := fun j => A j × K)
    (fun j o => ∑ i, o.2 ^ ((e i).1 : ℕ) * be (e i).2 * aeval o.1.1 (b i) = 0) h0 hp ?_
  refine (sum_le_sum fun j _ => node_two (A j) t).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add, ← mul_div_assoc _ (δ : ℚ),
    mul_div_mul_left _ _ (by positivity)]
  exact add_le_add (roots_shared A hA hN ht (pk_deg e be hd t)) le_rfl

lemma kron {H δ : ℕ} (hH : δ < H) {c : Fin w → K[X]} (hd : ∀ t, (c t).natDegree ≤ δ)
    (hz : ∑ t : Fin w, X ^ (H * t) * c t = 0) (i : Fin w) : c i = 0 := by
  ext j
  by_cases hj : δ < j
  · exact coeff_eq_zero_of_natDegree_lt ((hd i).trans_lt hj)
  have := congrArg (coeff · (H * i + j)) hz
  simp only [finsetSum_coeff, coeff_X_pow_mul', coeff_zero] at this
  rw [sum_eq_single i (fun l _ hl => ?_) (by simp)] at this
  · simpa using this
  · split_ifs with c
    · refine coeff_eq_zero_of_natDegree_lt ((hd l).trans_lt ?_)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with g | g
      · have := Nat.mul_le_mul_left H (Nat.succ_le_of_lt g)
        rw [Nat.mul_succ] at this; omega
      · have := Nat.mul_le_mul_left H (Nat.succ_le_of_lt g)
        rw [Nat.mul_succ] at this; omega
    · rfl

theorem gen_one (he : Function.Injective e) (hb : LinearIndependent F be)
    (hp : 0 < Fintype.card J) (A : J → Finset K) (hA : Pairwise fun j j' => Disjoint (A j) (A j'))
    {N D : ℕ} (hN : ∀ j, (A j).card = N) (hS : ∀ ξ : J → K, (∀ j, ξ j ∈ A j) → Sep F ξ D)
    {δmax H : ℕ} (hH : δmax < H) :
    SGen F (fun (ω : ∀ j, A j) j => (ω j).1)
      (fun ω j i => ((ω j).1 ^ H) ^ ((e i).1 : ℕ) * be (e i).2) D δmax 0
      (fun δ om => ((δ + H * (w - 1) : ℕ) / (Fintype.card J * N : ℚ) + om) ^ Fintype.card J) := by
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).2)).le, fun _ _ _ => by positivity,
    fun δ hδ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t, ht⟩ := pk_ne he hb b0
  refine prod_mom (O := fun j => A j)
    (fun j o => ∑ i, (o.1 ^ H) ^ ((e i).1 : ℕ) * be (e i).2 * aeval o.1 (b i) = 0) h0 hp ?_
  rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  refine le_trans (le_of_eq ?_) (roots_shared A hA hN (P := ∑ t : Fin w, X ^ (H * t) * pk e be b t)
    (fun z => ht (kron (by omega) (pk_deg e be hd) z t)) ?_)
  · simp only [pk_eval, eval_finsetSum, eval_mul, eval_pow, eval_X, pow_mul]
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    have := Nat.mul_le_mul_left H (show (i : ℕ) ≤ w - 1 by have := i.2; omega)
    have := pk_deg e be hd i
    rw [natDegree_X_pow]; omega

lemma Pr_pair {O : Type} [Fintype O] (ev : O → O → Prop) {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ o, Pr (ev · o) ≤ c) {a b : J} (hab : a ≠ b) : Pr (fun ω : J → O => ev (ω a) (ω b)) ≤ c := by
  rw [← Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.piSplitAt a fun _ => O).symm)]
  refine (Pr_step (fun _ => False) _ hc fun g _ => ?_).trans (by rw [Pr_false (by simp), zero_add])
  simpa [hab.symm] using h (g ⟨b, hab.symm⟩)

/-- iid nodes of degree D -/
theorem gen_iid [Fintype K] (he : Function.Injective e) (hb : LinearIndependent F be)
    (hp : 0 < Fintype.card J) (Ks : Finset K) {D : ℕ} (hD : ∀ ξ ∈ Ks, (minpoly F ξ).natDegree = D)
    (δmax : ℕ) :
    SGen F (fun (ω : J → Ks × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ ((e i).1 : ℕ) * be (e i).2) D δmax
      ((Fintype.card J).choose 2 * (D / (Ks.card : ℚ)))
      (fun δ om => (δ / (Ks.card : ℚ) + ((w - 1 : ℕ) : ℚ) / Fintype.card K + om) ^ Fintype.card J) := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  have rt : ∀ P : K[X], P ≠ 0 → ∀ δ : ℕ, P.natDegree ≤ δ →
      Pr (fun ξ : Ks => P.eval ξ.1 = 0) ≤ δ / (Ks.card : ℚ) := fun P hP δ hd => by
    simpa using roots_shared (J := Unit) (fun _ => Ks) (Subsingleton.pairwise) (fun _ => rfl) hP hd
  refine ⟨?_, fun _ _ _ => by positivity, fun δ _ b b0 hd om h0 _ => ?_⟩
  · refine (union (powersetCard 2 (univ : Finset J))
      (fun S ω => ∀ a ∈ S, ∀ b ∈ S, minpoly F (ω a).1.1 = minpoly F (ω b).1.1)
      (fun _ => D / (Ks.card : ℚ)) (fun S hS => ?_) _ fun ω h => ?_).trans (by simp)
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
      refine (Pr_mono fun ω h => h a (by simp) b (by simp)).trans (Pr_pair
        (fun o o' : Ks × K => minpoly F o.1.1 = minpoly F o'.1.1) (by positivity) (fun o => ?_) hab)
      refine (Pr_step (fun ξ : Ks => ((minpoly F o.1.1).map (algebraMap F K)).eval ξ.1 = 0) _ le_rfl
        fun ξ hξ => (Pr_false fun _ z => hξ ?_).le).trans ?_
      · rw [← show minpoly F ξ.1 = _ from z, eval_map_algebraMap, minpoly.aeval]
      · rw [add_zero]
        exact rt _ (Polynomial.map_ne_zero (minpoly.ne_zero (.of_finite F _))) _
          (natDegree_map_le.trans (hD _ o.1.2).le)
    · by_contra hn
      refine h (sep_of (fun j => (hD _ (ω j).1.2).ge) fun a b z => by_contra fun hab => hn
        ⟨{a, b}, by simp [card_pair hab], ?_⟩)
      have z' : minpoly F (ω a).1.1 = minpoly F (ω b).1.1 := z
      simp [z']
  obtain ⟨t, ht⟩ := pk_ne he hb b0
  refine prod_mom (O := fun _ => Ks × K)
    (fun j o => ∑ i, o.2 ^ ((e i).1 : ℕ) * be (e i).2 * aeval o.1.1 (b i) = 0) h0 hp ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((node_two Ks t).trans
    (add_le_add (rt _ ht _ (pk_deg e be hd t)) le_rfl)) (by positivity)
end Pack

section Trace
variable [Fintype K] {V : Type} [AddCommGroup V] [Fintype V]
open Classical in
/-- the class of node j: the bits τ of the trace spell lab j -/
noncomputable def cl (K : Type) [Field K] [Algebra F K] [Fintype K] (τ : F →+ V) (lab : J → V)
    (j : J) : Finset K := univ.filter fun ξ => τ (Algebra.trace F K ξ) = lab j

variable {τ : F →+ V} {lab : J → V}
lemma mem_cl {j} {ξ : K} : ξ ∈ cl K τ lab j ↔ τ (Algebra.trace F K ξ) = lab j := by simp [cl]

lemma cl_disj (hl : Function.Injective lab) :
    Pairwise fun j j' => Disjoint (cl K τ lab j) (cl K τ lab j') := fun _ _ e =>
  disjoint_left.2 fun _ h h' => e (hl ((mem_cl.1 h).symm.trans (mem_cl.1 h')))

lemma cl_card [Finite F] (hτ : Function.Surjective τ) (j) :
    (cl K τ lab j).card = Fintype.card K / Fintype.card V := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  let f : K →+ V := τ.comp (Algebra.trace F K).toAddMonoidHom
  have hf : Function.Surjective f := hτ.comp (Algebra.trace_surjective F K)
  have h1 := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp)
  rw [sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf (lab j)),
    sum_const, card_univ, card_univ, smul_eq_mul] at h1
  rw [h1, Nat.mul_div_cancel_left _ Fintype.card_pos]
  unfold cl; congr

open IntermediateField in
lemma full_of_trace [CharP F 2] {c : ℕ} (hK : finrank F K = 2 ^ c) {ξ : K}
    (h : Algebra.trace F K ξ ≠ 0) :
    (minpoly F ξ).natDegree = 2 ^ c ∧ Algebra.trace F K ξ = -(minpoly F ξ).nextCoeff := by
  have : Module.Finite F K := Module.Finite.of_finite
  have h1 := trace_eq_finrank_mul_minpoly_nextCoeff F ξ
  have h2 := finrank_mul_finrank F F⟮ξ⟯ K
  rw [adjoin.finrank (.of_finite F ξ), hK] at h2
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h2)
  rcases k with _ | k
  · rw [hk] at h1 h2; simpa using And.intro h2 h1
  · refine absurd ?_ h
    rw [h1, hk, pow_succ, Nat.cast_mul, CharP.cast_eq_zero F 2]; simp

lemma cl_sep [CharP F 2] {c : ℕ} (hK : finrank F K = 2 ^ c) (hl : Function.Injective lab)
    (h0 : ∀ j, lab j ≠ 0) (ξ : J → K) (h : ∀ j, ξ j ∈ cl K τ lab j) : Sep F ξ (2 ^ c) := by
  have : Module.Finite F K := Module.Finite.of_finite
  have k := fun j => full_of_trace hK (ξ := ξ j) fun z => h0 j (by rw [← mem_cl.1 (h j), z, map_zero])
  refine sep_of (fun j => (k j).1.ge) fun a b z => hl ?_
  have z' : minpoly F (ξ a) = minpoly F (ξ b) := z
  rw [← mem_cl.1 (h a), ← mem_cl.1 (h b), (k a).2, (k b).2, z']

variable [Finite F] [CharP F 2] {w c : ℕ} {e : R → Fin w × C} {be : C → K}
/-- two coins a node on trace classes -/
theorem gen_two_trace (he : Function.Injective e) (hb : LinearIndependent F be)
    (hp : 0 < Fintype.card J) (hK : finrank F K = 2 ^ c) (hτ : Function.Surjective τ)
    (hl : Function.Injective lab) (h0 : ∀ j, lab j ≠ 0) (δmax : ℕ) :
    SGen F (fun (ω : ∀ j, cl K τ lab j × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ ((e i).1 : ℕ) * be (e i).2) (2 ^ c) δmax 0
      (fun δ om => (δ / (Fintype.card J * (Fintype.card K / Fintype.card V : ℕ) : ℚ) +
        ((w - 1 : ℕ) : ℚ) / Fintype.card K + om) ^ Fintype.card J) :=
  gen_two he hb hp _ (cl_disj hl) (cl_card hτ) (cl_sep hK hl h0) δmax

/-- one coin a node on trace classes -/
theorem gen_one_trace (he : Function.Injective e) (hb : LinearIndependent F be)
    (hp : 0 < Fintype.card J) (hK : finrank F K = 2 ^ c) (hτ : Function.Surjective τ)
    (hl : Function.Injective lab) (h0 : ∀ j, lab j ≠ 0) {δmax H : ℕ} (hH : δmax < H) :
    SGen F (fun (ω : ∀ j, cl K τ lab j) j => (ω j).1)
      (fun ω j i => ((ω j).1 ^ H) ^ ((e i).1 : ℕ) * be (e i).2) (2 ^ c) δmax 0
      (fun δ om => ((δ + H * (w - 1) : ℕ) /
        (Fintype.card J * (Fintype.card K / Fintype.card V : ℕ) : ℚ) + om) ^ Fintype.card J) :=
  gen_one he hb hp _ (cl_disj hl) (cl_card hτ) (cl_sep hK hl h0) hH
end Trace

section Coins
variable {A A' G C' : Type} [AddCommGroup A] [Module F A] [AddCommGroup A'] [Module F A']
  [AddCommGroup G] [Module F G]

/-- a ↦ Σ_j Tr(g_j a_j) -/
noncomputable def trc (F : Type) [Field F] [Algebra F K] (g : J → K) : (J → K) →ₗ[F] F :=
  ∑ j, Algebra.traceForm F K (g j) ∘ₗ LinearMap.proj j
lemma trc_apply (g a : J → K) : trc F g a = ∑ j, Algebra.trace F K (g j * a j) := by
  simp [trc, Algebra.traceForm_apply]

theorem trc_bij [Finite F] [Finite K] : Function.Bijective (trc F : (J → K) → _) := by
  have : Module.Finite F K := Module.Finite.of_finite
  have h := ((Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)).bijective
  have := (LinearMap.lsum F (fun _ : J => K) F (M := F)).bijective.comp
    (Function.Bijective.piMap fun _ : J => h)
  convert this using 1
  funext g; refine LinearMap.ext fun a => ?_
  simp [trc_apply, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply]

/-- a ↦ Σ_j g_j a_j (mask coordinates) -/
noncomputable def dot (g : J → F) : (J → F) →ₗ[F] F := ∑ j, g j • LinearMap.proj j
lemma dot_apply (g a : J → F) : dot g a = ∑ j, g j * a j := by simp [dot]
theorem dot_bij [Finite F] : Function.Bijective (dot : (J → F) → _) := by
  convert trc_bij (F := F) (K := F) (J := J) using 1
  funext g; refine LinearMap.ext fun a => ?_
  simp [dot_apply, trc_apply]

theorem bij_comp {c : C → A' →ₗ[F] G} (h : Function.Bijective c) (L : A ≃ₗ[F] A') :
    Function.Bijective fun g => c g ∘ₗ L.toLinearMap :=
  (LinearEquiv.congrLeft G F L.symm).bijective.comp h

theorem bij_prod {c : C → A →ₗ[F] G} {c' : C' → A' →ₗ[F] G} (h : Function.Bijective c)
    (h' : Function.Bijective c') : Function.Bijective fun g : C × C' => (c g.1).coprod (c' g.2) :=
  (LinearMap.coprodEquiv F).bijective.comp (h.prodMap h')

theorem bij_pi {H : Type} {c : C → A →ₗ[F] F} (h : Function.Bijective c) :
    Function.Bijective fun g : H → C => (LinearMap.pi fun l => c (g l) : A →ₗ[F] H → F) := by
  refine ⟨fun g g' z => funext fun l => h.1 (LinearMap.ext fun a => ?_), fun γ => ?_⟩
  · exact congrFun (LinearMap.congr_fun z a) l
  · choose g hg using fun l => h.2 (LinearMap.proj l ∘ₗ γ)
    exact ⟨g, by ext a l; simp [hg]⟩

variable {B J2 J3 : Type} [AddCommGroup B] [Module F B] [Fintype J2] [DecidableEq J2] [Fintype J3]
  [DecidableEq J3] {η : ℕ}
/-- γ from explicit coins: per row l, g ∈ K^J, g' ∈ K^J2 (L = coordinates of the claim ring),
g'' ∈ F^J3 -/
noncomputable def gam (L : B ≃ₗ[F] (J2 → K)) (g : Fin η → ((J → K) × (J2 → K)) × (J3 → F)) :
    (((J → K) × B) × (J3 → F)) →ₗ[F] (Fin η → F) :=
  LinearMap.pi fun l => ((trc F (g l).1.1).coprod (trc F (g l).1.2 ∘ₗ L.toLinearMap)).coprod (dot (g l).2)

theorem gam_apply (L : B ≃ₗ[F] (J2 → K)) (g : Fin η → ((J → K) × (J2 → K)) × (J3 → F)) (a) (l) :
    gam L g a l = ∑ j, Algebra.trace F K ((g l).1.1 j * a.1.1 j) +
      ∑ j, Algebra.trace F K ((g l).1.2 j * L a.1.2 j) + ∑ j, (g l).2 j * a.2 j := by
  simp [gam, trc_apply, dot_apply]

theorem gam_bij [Finite F] [Finite K] (L : B ≃ₗ[F] (J2 → K)) :
    Function.Bijective (gam (J := J) (J3 := J3) (η := η) L) :=
  by
  have := bij_pi (H := Fin η) (bij_prod (bij_prod (trc_bij (F := F) (J := J) (K := K))
    (bij_comp trc_bij L)) (dot_bij (F := F) (J := J3)))
  exact this

/-- uniform coins give a uniform γ -/
theorem Pr_gam [Fintype F] [Fintype K] [Finite B] (L : B ≃ₗ[F] (J2 → K))
    (p : ((((J → K) × B) × (J3 → F)) →ₗ[F] (Fin η → F)) → Prop) :
    Pr (fun g => p (gam L g)) = Pr p := Pr_bij (gam_bij L) p
end Coins

lemma Ex_bij {α β : Type*} [Fintype α] [Fintype β] {f : α → β} (hf : Function.Bijective f)
    (g : β → ℚ) : Ex (fun a => g (f a)) = Ex g := by
  unfold Ex; rw [Fintype.card_of_bijective hf, hf.sum_comp]

/-- re-coding the coins by a bijection, and weakening the bounds -/
theorem SGen.transfer {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {ξ : Ω → J → K} {φ : Ω → J → R → K}
    {D δmax : ℕ} {e0 e0' : ℚ} {Em Em' : ℕ → ℚ → ℚ} (h : SGen F ξ φ D δmax e0 Em) {f : Ω' → Ω}
    (hf : Function.Bijective f) (h0 : e0 ≤ e0') (h1 : ∀ δ om, 0 ≤ om → 0 ≤ Em' δ om)
    (h2 : ∀ δ ≤ δmax, ∀ om, 0 ≤ om → om ≤ 1 → Em δ om ≤ Em' δ om) :
    SGen F (fun ω => ξ (f ω)) (fun ω => φ (f ω)) D δmax e0' Em' :=
  ⟨(Pr_bij hf fun ω => ¬ Sep F (ξ ω) D).le.trans (h.sep.trans h0), h1, fun δ a b c d om e g =>
    (Ex_bij hf fun ω => om ^ miss (ξ ω) (φ ω) b).le.trans ((h.mom δ a b c d om e g).trans (h2 δ a om e g))⟩
end SampledLists
