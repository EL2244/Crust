import Mathlib
open Finset Polynomial
namespace LineDecoding
variable {L : Type*} [Field L] [DecidableEq L]

/-- U has degree < k and is within s of the word F + a G on E. -/
def Near (k s : ℕ) (E : Finset L) (F G : L → L) (a : L) (U : L[X]) : Prop :=
  U.degree < k ∧ (E.filter fun x => U.eval x ≠ F x + a * G x).card ≤ s

omit [DecidableEq L] in
theorem deg_lin {k : ℕ} {f g : L[X]} (hf : f.degree < k) (hg : g.degree < k) (a b : L) :
    (C a * f + C b * g).degree < k := by
  rw [← mem_degreeLT] at *
  rw [C_mul', C_mul']
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hg)

/-- Two good alphas fix (f,g), 2s-close to (F,G); every good alpha then decodes to f + alpha g. -/
theorem two_good (k s : ℕ) (E : Finset L) (F G : L → L) (hE : k + 3 * s ≤ E.card)
    (a b : L) (hab : a ≠ b) (U V : L[X]) (hU : Near k s E F G a U) (hV : Near k s E F G b V) :
    ∃ f g : L[X], f.degree < k ∧ g.degree < k ∧
      (E.filter fun x => f.eval x ≠ F x ∨ g.eval x ≠ G x).card ≤ 2 * s ∧
      ∀ c W, Near k s E F G c W → W = f + C c * g := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  obtain ⟨f, hf⟩ : ∃ f, f = C (-b / (a - b)) * U + C (a / (a - b)) * V := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = C (1 / (a - b)) * U + C (-1 / (a - b)) * V := ⟨_, rfl⟩
  have df : f.degree < k := hf ▸ deg_lin hU.1 hV.1 _ _
  have dg : g.degree < k := hg ▸ deg_lin hU.1 hV.1 _ _
  have h2 : (E.filter fun x => f.eval x ≠ F x ∨ g.eval x ≠ G x).card ≤ 2 * s := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
      (le_trans (add_le_add hU.2 hV.2) (by omega)))
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    have h1 : U.eval x = F x + a * G x := by by_contra h; exact hc (Or.inl ⟨hx.1, h⟩)
    have h3 : V.eval x = F x + b * G x := by by_contra h; exact hc (Or.inr ⟨hx.1, h⟩)
    rcases hx.2 with h | h <;> apply h
    · simp only [hf, eval_add, eval_mul, eval_C, h1, h3]; field_simp; ring
    · simp only [hg, eval_add, eval_mul, eval_C, h1, h3]; field_simp; ring
  refine ⟨f, g, df, dg, h2, fun c W hW => ?_⟩
  have dd : (f + C c * g).degree < k := by
    have := deg_lin df dg 1 c
    simpa using this
  obtain ⟨B, hB⟩ : ∃ B, B = (E.filter fun x => f.eval x ≠ F x ∨ g.eval x ≠ G x) ∪
    (E.filter fun x => W.eval x ≠ F x + c * G x) := ⟨_, rfl⟩
  have hc : B.card ≤ 2 * s + s := hB ▸ (card_union_le _ _).trans (add_le_add h2 hW.2)
  have hk : k ≤ (E \ B).card := by have := le_card_sdiff B E; omega
  have hk' : (k : WithBot ℕ) ≤ ((E \ B).card : ℕ) := by exact_mod_cast hk
  refine eq_of_degrees_lt_of_eval_finset_eq (E \ B) (hW.1.trans_le hk') (dd.trans_le hk') ?_
  intro x hx
  rw [mem_sdiff, hB, mem_union, mem_filter, mem_filter] at hx
  have h1 : f.eval x = F x := by by_contra h; exact hx.2 (Or.inl ⟨hx.1, Or.inl h⟩)
  have h3 : g.eval x = G x := by by_contra h; exact hx.2 (Or.inl ⟨hx.1, Or.inr h⟩)
  have h4 : W.eval x = F x + c * G x := by by_contra h; exact hx.2 (Or.inr ⟨hx.1, h⟩)
  simp [h1, h3, h4]

omit [DecidableEq L] in
/-- The pair is unique: it does not depend on which two good alphas are used. -/
theorem pair_unique (a b : L) (hab : a ≠ b) (f g f' g' : L[X])
    (h1 : f + C a * g = f' + C a * g') (h2 : f + C b * g = f' + C b * g') : f = f' ∧ g = g' := by
  have hC : (C a - C b : L[X]) ≠ 0 := sub_ne_zero.mpr fun h => hab (C_injective h)
  have hg : g = g' := mul_left_cancel₀ hC (by linear_combination h1 - h2)
  subst hg
  exact ⟨add_right_cancel h1, rfl⟩

/-- The verifier's check C(u) = a (P(a) - sum_{j<D-1} a^j u_{m j}) on wires u. -/
def Check {σ : Type*} (D : ℕ) (Cn : MvPolynomial σ L) (P : L[X]) (m : ℕ → σ) (a : L) (u : σ → L) : Prop :=
  MvPolynomial.eval u Cn = a * (P.eval a - ∑ j ∈ range (D - 1), a ^ j * u (m j))

open Classical in
theorem check_count [Fintype L] {σ : Type*} (D : ℕ) (Cn : MvPolynomial σ L) (hC : Cn.totalDegree ≤ D)
    (P : L[X]) (hP : P.natDegree < D) (m : ℕ → σ) (f g : σ → L) (hf : MvPolynomial.eval f Cn ≠ 0) :
    (univ.filter fun a => Check D Cn P m a fun i => f i + a * g i).card ≤ D := by
  have hl : ∀ i, (C (f i) + X * C (g i) : L[X]).natDegree ≤ 1 := fun i => by compute_degree
  let p : L[X] := MvPolynomial.aeval (fun i => (C (f i) + X * C (g i) : L[X])) Cn -
    X * (P - ∑ j ∈ range (D - 1), X ^ j * (C (f (m j)) + X * C (g (m j))))
  have e1 : ∀ a, (MvPolynomial.aeval (fun i => (C (f i) + X * C (g i) : L[X])) Cn).eval a
      = MvPolynomial.eval (fun i => f i + a * g i) Cn := by
    intro a
    clear hC hf p
    induction Cn using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, eval_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, eval_mul, hp, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, eval_add, eval_mul, eval_C, eval_C, eval_X]
  have hev : ∀ a, p.eval a = MvPolynomial.eval (fun i => f i + a * g i) Cn -
      a * (P.eval a - ∑ j ∈ range (D - 1), a ^ j * (f (m j) + a * g (m j))) := by
    intro a
    simp only [p, eval_sub, e1, eval_mul, eval_X, eval_finsetSum, eval_pow, eval_add, eval_C]
  have hp : p ≠ 0 := by
    intro h
    have := hev 0
    rw [h] at this
    simp at this
    exact hf this.symm
  have hd : p.natDegree ≤ D := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simpa using MvPolynomial.aeval_natDegree_le Cn hC _ hl
    · refine natDegree_mul_le.trans ?_
      have : (P - ∑ j ∈ range (D - 1), X ^ j * (C (f (m j)) + X * C (g (m j)))).natDegree ≤ D - 1 := by
        refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
        apply natDegree_sum_le_of_forall_le
        intro j hj
        have := mem_range.mp hj
        have h1 := hl (m j)
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]; omega
      rw [natDegree_X]; omega
  refine le_trans (card_le_degree_of_subset_roots ?_) hd
  intro a ha
  have : Check D Cn P m a fun i => f i + a * g i := by simpa using ha
  rw [mem_roots hp, IsRoot, hev, sub_eq_zero]
  exact this

open Classical in
/-- The alpha round. Wires are coefficients. Either at most one alpha is good, or a pair (f,g) that depends only on
(E,F,G) is 2s-close and gives every near u, and for every later (C,P) violated by f at most D alphas admit a near u that passes. -/
theorem alpha_round [Fintype L] (k s : ℕ) (E : Finset L) (F G : L → L) (hE : k + 3 * s ≤ E.card) :
    (univ.filter fun a => ∃ U, Near k s E F G a U).card ≤ 1 ∨
    ∃ f g : L[X], f.degree < k ∧ g.degree < k ∧
      (E.filter fun x => f.eval x ≠ F x ∨ g.eval x ≠ G x).card ≤ 2 * s ∧
      (∀ c W, Near k s E F G c W → W = f + C c * g) ∧
      ∀ (D : ℕ) (Cn : MvPolynomial ℕ L) (P : L[X]) (m : ℕ → ℕ), Cn.totalDegree ≤ D → P.natDegree < D →
        MvPolynomial.eval f.coeff Cn ≠ 0 →
        (univ.filter fun a => ∃ U, Near k s E F G a U ∧ Check D Cn P m a U.coeff).card ≤ D := by
  rw [or_iff_not_imp_left, not_le, one_lt_card]
  rintro ⟨a, ha, b, hb, hab⟩
  obtain ⟨U, hU⟩ := (mem_filter.mp ha).2
  obtain ⟨V, hV⟩ := (mem_filter.mp hb).2
  obtain ⟨f, g, h1, h2, h3, h4⟩ := two_good k s E F G hE a b hab U V hU hV
  refine ⟨f, g, h1, h2, h3, h4, fun D Cn P m hC hP hf => ?_⟩
  refine le_trans (card_le_card ?_) (check_count D Cn hC P hP m f.coeff g.coeff hf)
  intro c hc
  obtain ⟨W, hW, hk⟩ := (mem_filter.mp hc).2
  have : W.coeff = fun i => f.coeff i + c * g.coeff i := by
    funext i; rw [h4 c W hW]; simp
  exact mem_filter.mpr ⟨mem_univ _, this ▸ hk⟩

theorem amgm (t : ℕ) (ht : 0 < t) (z : Fin t → ℝ) (hz : ∀ i, 0 ≤ z i) (A : ℝ) (hA : ∑ i, z i ≤ A) :
    ∏ i, z i ≤ (A / t) ^ t := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (t : ℝ)⁻¹) z
    (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => hz i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz i), ← mul_sum] at h
  have h0 : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ (t : ℝ)⁻¹) ^ t := (Real.rpow_inv_natCast_pow h0 ht.ne').symm
    _ ≤ (A / t) ^ t := by
      apply pow_le_pow_left₀ (Real.rpow_nonneg h0 _)
      refine h.trans ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hA (by positivity)

/-- Stratified positions: one position per disjoint stratum; at most (A/t)^t tuples lie in S, |S| ≤ A. -/
theorem strat {P : Type*} [DecidableEq P] (t : ℕ) (ht : 0 < t) (St : Fin t → Finset P)
    (hd : ∀ i j, i ≠ j → Disjoint (St i) (St j)) (S : Finset P) (A : ℕ) (hS : S.card ≤ A) :
    (((Fintype.piFinset St).filter fun x => ∀ i, x i ∈ S).card : ℝ) ≤ ((A : ℝ) / t) ^ t := by
  have e : ((Fintype.piFinset St).filter fun x => ∀ i, x i ∈ S) = Fintype.piFinset fun i => St i ∩ S := by
    ext x; simp [Fintype.mem_piFinset, forall_and]
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  apply amgm t ht _ (fun _ => Nat.cast_nonneg _)
  have : ∑ i, (St i ∩ S).card ≤ A := by
    rw [← card_biUnion]
    · exact (card_le_card (biUnion_subset.mpr fun i _ => inter_subset_right)).trans hS
    · intro i _ j _ hij
      exact (hd i j hij).mono inter_subset_left inter_subset_left
  exact_mod_cast this

/-- Equal strata of size n (N = t n): fraction at most (A/N)^t. -/
theorem strat_equal {P : Type*} [DecidableEq P] (t n : ℕ) (ht : 0 < t) (hn : 0 < n) (St : Fin t → Finset P)
    (hd : ∀ i j, i ≠ j → Disjoint (St i) (St j)) (hc : ∀ i, (St i).card = n) (S : Finset P) (A : ℕ)
    (hS : S.card ≤ A) :
    (((Fintype.piFinset St).filter fun x => ∀ i, x i ∈ S).card : ℝ)
      ≤ ((A : ℝ) / (t * n)) ^ t * (Fintype.piFinset St).card := by
  refine (strat t ht St hd S A hS).trans (le_of_eq ?_)
  have h1 : (0 : ℝ) < t := by exact_mod_cast ht
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Fintype.card_piFinset, hc, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [← mul_pow]; congr 1; field_simp

open Classical in
/-- Assembly for one slot, with the decoding conclusion as the hypothesis pin. There is an extracted object o,
a function of (E,F,G) only, such that for every later (C,P) not satisfied by it, outside ≤ D alphas every
u of degree < k passing the check matches the columns on at most ((k+3s)/t)^t position tuples. -/
theorem slot_assembly [Fintype L] (k s : ℕ) (E : Finset L) (F G : L → L)
    (pin : ∀ a (U : L[X]), U.degree < k → k + 3 * s ≤ (E.filter fun x => U.eval x = F x + a * G x).card →
      Near k s E F G a U)
    (t : ℕ) (ht : 0 < t) (St : Fin t → Finset L) (hd : ∀ i j, i ≠ j → Disjoint (St i) (St j)) :
    ∃ o : Option L[X], (∀ f ∈ o, f.degree < k ∧ (E.filter fun x => f.eval x ≠ F x).card ≤ 2 * s) ∧
      ∀ (D : ℕ) (Cn : MvPolynomial ℕ L) (P : L[X]) (m : ℕ → ℕ), Cn.totalDegree ≤ D → P.natDegree < D →
        (∀ f ∈ o, MvPolynomial.eval f.coeff Cn ≠ 0) →
        ∃ B : Finset L, B.card ≤ D ∧ ∀ a ∉ B, ∀ U : L[X], U.degree < k → Check D Cn P m a U.coeff →
          (((Fintype.piFinset St).filter fun x =>
            ∀ i, x i ∈ E.filter fun z => U.eval z = F z + a * G z).card : ℝ) ≤ (((k + 3 * s : ℕ) : ℝ) / t) ^ t := by
  have key : ∀ a (U : L[X]), U.degree < k → ¬ Near k s E F G a U →
      (((Fintype.piFinset St).filter fun x =>
        ∀ i, x i ∈ E.filter fun z => U.eval z = F z + a * G z).card : ℝ) ≤ (((k + 3 * s : ℕ) : ℝ) / t) ^ t := by
    intro a U hU hn
    have := strat t ht St hd (E.filter fun z => U.eval z = F z + a * G z) (k + 3 * s)
      (le_of_not_ge fun h => hn (pin a U hU h))
    convert this
  by_cases hE : k + 3 * s ≤ E.card
  · rcases alpha_round k s E F G hE with h | ⟨f, g, h1, _, h3, _, h4⟩
    · refine ⟨none, by simp, fun D Cn P m _ hP _ => ⟨_, h.trans (by omega), fun a ha U hU _ => ?_⟩⟩
      exact key a U hU fun hn => ha (mem_filter.mpr ⟨mem_univ _, U, hn⟩)
    · refine ⟨some f, ?_, fun D Cn P m hC hP hf => ⟨_, h4 D Cn P m hC hP (hf f rfl), fun a ha U hU hk => ?_⟩⟩
      · intro f' hf'
        cases hf'
        exact ⟨h1, (card_le_card (monotone_filter_right _ fun x _ hx => Or.inl hx)).trans h3⟩
      · exact key a U hU fun hn => ha (mem_filter.mpr ⟨mem_univ _, U, hn, hk⟩)
  · refine ⟨none, by simp, fun D Cn P m _ _ _ => ⟨∅, by simp, fun a _ U _ _ => ?_⟩⟩
    have := strat t ht St hd (E.filter fun z => U.eval z = F z + a * G z) (k + 3 * s)
      ((card_filter_le _ _).trans (by omega))
    convert this
end LineDecoding
#print axioms LineDecoding.slot_assembly
#print axioms LineDecoding.two_good
#print axioms LineDecoding.pair_unique
#print axioms LineDecoding.check_count
#print axioms LineDecoding.alpha_round
#print axioms LineDecoding.strat
#print axioms LineDecoding.strat_equal
