import Mathlib
/-! Probability by counting, public-coin protocols, doomed states, and the basic bad-coin counts. -/
open Finset Polynomial
namespace AesProofSig

open Classical in
/-- Fraction of the coins in C on which P holds. -/
noncomputable def pr {C : Type*} [Fintype C] (P : C → Prop) : ℚ :=
  ((univ.filter P).card : ℚ) / Fintype.card C

section pr
variable {C D : Type*} [Fintype C] [Fintype D]
lemma pr_nonneg (P : C → Prop) : 0 ≤ pr P := by unfold pr; positivity
lemma pr_le_one (P : C → Prop) : pr P ≤ 1 := by
  unfold pr
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
lemma pr_mono {P Q : C → Prop} (h : ∀ c, P c → Q c) : pr P ≤ pr Q := by
  unfold pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun c hc => by simp only [mem_filter, mem_univ, true_and] at *; exact h c hc
lemma pr_le_of_card {P : C → Prop} {n : ℕ} (h : ∀ S : Finset C, (∀ c ∈ S, P c) → S.card ≤ n) :
    pr P ≤ n / Fintype.card C := by
  unfold pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast h _ fun c hc => by simpa using hc
lemma pr_false {P : C → Prop} (h : ∀ c, ¬ P c) : pr P = 0 := by
  unfold pr; simp [h]
lemma pr_equiv (e : C ≃ D) (P : D → Prop) : pr (fun c => P (e c)) = pr P := by
  classical
  unfold pr
  rw [Fintype.card_congr e]
  congr 2
  exact card_bijective e e.bijective (by simp)
open Classical in
lemma pr_eq_sum (P : C → Prop) : pr P = (∑ c, if P c then (1:ℚ) else 0) / Fintype.card C := by
  unfold pr; simp
lemma pr_prod (Q : C → D → Prop) :
    pr (fun p : C × D => Q p.1 p.2) = (∑ c, pr (Q c)) / Fintype.card C := by
  simp only [pr_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]
  push_cast; rw [div_div, mul_comm]
lemma avg_le {P : C → Prop} {f : C → ℚ} {e : ℚ} (he : 0 ≤ e) (h1 : ∀ c, f c ≤ 1)
    (h : ∀ c, ¬ P c → f c ≤ e) : (∑ c, f c) / Fintype.card C ≤ pr P + e := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card C) with h0 | h0
  · rw [h0]; have := pr_nonneg P; simp; linarith
  have hc : (0:ℚ) < Fintype.card C := by exact_mod_cast h0
  have : ∑ c, f c ≤ ∑ c, ((if P c then (1:ℚ) else 0) + e) := sum_le_sum fun c _ => by
    by_cases p : P c
    · simp only [p, if_true]; linarith [h1 c]
    · simp only [p, if_false]; linarith [h c p]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  rw [pr_eq_sum, div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
  convert this using 2
  ring
lemma pr_prod_le {P : C → Prop} {Q : C → D → Prop} {e : ℚ} (he : 0 ≤ e)
    (h : ∀ c, ¬ P c → pr (Q c) ≤ e) : pr (fun p : C × D => Q p.1 p.2) ≤ pr P + e := by
  rw [pr_prod]; exact avg_le he (fun c => pr_le_one _) h
lemma pr_union {ι : Type*} (s : Finset ι) (P : ι → C → Prop) {e : ℚ} (h : ∀ i ∈ s, pr (P i) ≤ e) :
    pr (fun c => ∃ i ∈ s, P i c) ≤ s.card * e := by
  classical
  have : pr (fun c => ∃ i ∈ s, P i c) ≤ ∑ i ∈ s, pr (P i) := by
    unfold pr
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (univ.filter fun c => ∃ i ∈ s, P i c) ⊆ s.biUnion fun i => univ.filter (P i) := by
      intro c; simp
    have h2 := (card_le_card this).trans card_biUnion_le
    have h3 : ((univ.filter fun c => ∃ i ∈ s, P i c).card : ℚ) ≤ ∑ i ∈ s, ((univ.filter (P i)).card : ℚ) := by
      exact_mod_cast h2
    convert h3
  exact this.trans ((sum_le_sum h).trans (by simp))
/-- A surjective additive map sends uniform coins to uniform values. -/
theorem pr_surj [AddCommGroup C] [AddCommGroup D] (f : C →+ D) (hf : Function.Surjective f) (y : D) :
    pr (fun c => f c = y) = 1 / Fintype.card D := by
  classical
  have key : ∀ y', pr (fun c => f c = y') = pr (fun c => f c = y) := fun y' => by
    obtain ⟨a, ha⟩ := hf (y - y')
    rw [← pr_equiv (Equiv.addRight a) (fun c => f c = y)]
    congr 1; funext c; simp only [Equiv.coe_addRight, map_add, ha]
    exact propext ⟨fun h => by rw [h]; abel, fun h => by
      have : f c = y - (y - y') := eq_sub_of_add_eq h
      rw [this]; abel⟩
  have hc : (Fintype.card C : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (Fintype.card D : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have tot : ∑ y', pr (fun c => f c = y') = 1 := by
    simp only [pr_eq_sum, ← sum_div]
    rw [sum_comm]; simp [hc]
  simp only [key, sum_const, card_univ, nsmul_eq_mul] at tot
  field_simp; linarith
end pr

attribute [irreducible] pr

/-- A public-coin protocol: the prover sends a message, the verifier a uniform coin; at the end a
proposition says whether the prover won. -/
inductive Proto : Type 1
  | done (win : Prop) : Proto
  | round (M C : Type) [Fintype C] (next : M → C → Proto) : Proto

/-- Round-by-round soundness in its canonical form. A state is doomed for the error list es if,
whatever the prover sends, the next state is doomed except on a fraction (head of es) of the coins;
a final state is doomed if the prover has not won. -/
def Doomed : Proto → List ℚ → Prop
  | .done w, _ => ¬ w
  | @Proto.round _ _ _ _, [] => False
  | @Proto.round _ _ _ next, e :: es => ∀ m, pr (fun c => ¬ Doomed (next m c) es) ≤ e

/-- The prover has an answer that wins on all coins. -/
def Complete : Proto → Prop
  | .done w => w
  | @Proto.round _ _ _ next => ∃ m, ∀ c, Complete (next m c)

/-- Deterministic interactive provers and their winning probability. -/
def Strat : Proto → Type
  | .done _ => Unit
  | @Proto.round M C _ next => Σ m : M, ∀ c : C, Strat (next m c)
open Classical in
noncomputable def value : (p : Proto) → Strat p → ℚ
  | .done w, _ => if w then 1 else 0
  | @Proto.round _ C _ next, s => (∑ c, value (next s.1 c) (s.2 c)) / Fintype.card C

lemma value_le_one : ∀ (p : Proto) (s : Strat p), value p s ≤ 1
  | .done w, _ => by unfold value; split_ifs <;> norm_num
  | @Proto.round _ C _ next, s => by
    unfold value
    refine div_le_one_of_le₀ ((sum_le_sum fun c _ => value_le_one _ _).trans (by simp)) (by positivity)

/-- Sanity of the notion: from a doomed state an interactive prover wins with at most the sum. -/
theorem Doomed.value_le : ∀ (p : Proto) (es : List ℚ), (∀ e ∈ es, 0 ≤ e) → Doomed p es →
    ∀ s, value p s ≤ es.sum
  | .done w, es, h0, h, _ => by
    unfold value; rw [if_neg h]; exact List.sum_nonneg h0
  | @Proto.round _ _ _ _, [], _, h, _ => h.elim
  | @Proto.round _ C _ next, e :: es, h0, h, s => by
    have h1 : ∀ e ∈ es, 0 ≤ e := fun e he => h0 e (List.mem_cons_of_mem _ he)
    unfold value
    rw [List.sum_cons]
    refine (avg_le (P := fun c => ¬ Doomed (next s.1 c) es) (List.sum_nonneg h1)
      (fun c => value_le_one _ _) fun c hc => Doomed.value_le _ _ h1 (not_not.1 hc) _).trans ?_
    linarith [h s.1]

lemma Doomed.round {M C : Type} [Fintype C] {next : M → C → Proto} {e es} (bad : M → C → Prop)
    (h1 : ∀ m, pr (bad m) ≤ e) (h2 : ∀ m c, ¬ bad m c → Doomed (next m c) es) :
    Doomed (.round M C next) (e :: es) :=
  fun m => (pr_mono fun c hc => by_contra fun hb => hc (h2 m c hb)).trans (h1 m)

/-- Grinding: a coin that carries an extra uniform part which must hit one value (else the prover
loses) divides the round's error by the size of that part. -/
theorem Doomed.grind {M C G : Type} [Fintype C] [Fintype G] [DecidableEq G] (g0 : G)
    {next : M → C → Proto} {e es} (he : 0 ≤ e) (h : Doomed (.round M C next) (e :: es)) :
    Doomed (.round M (G × C) fun m c => if c.1 = g0 then next m c.2 else .done False)
      (e / Fintype.card G :: es) := by
  intro m
  rw [pr_prod (fun g c => ¬ Doomed (if g = g0 then next m c else .done False) es)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_eq_single g0 (fun g _ hg => pr_false fun c => by simp [hg, Doomed]) (by simp)]
  simpa using h m

section counts
variable {L : Type} [Field L] [Fintype L]

theorem few_roots {L : Type*} [Field L] (G : L[X]) (hG : G ≠ 0) (n : ℕ) (hn : G.natDegree ≤ n)
    (S : Finset L) (hS : ∀ r ∈ S, G.eval r = 0) : S.card ≤ n := by
  classical
  have hsub : S ⊆ G.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, mem_roots hG, IsRoot.def]
    exact hS r hr
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hn))

theorem pr_roots (G : L[X]) (hG : G ≠ 0) (n : ℕ) (hn : G.natDegree ≤ n) :
    pr (fun r => G.eval r = 0) ≤ n / Fintype.card L := pr_le_of_card (few_roots G hG n hn)

theorem pr_quad (a b c : L) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    pr (fun r => a + b * r + c * r ^ 2 = 0) ≤ 2 / Fintype.card L := by
  have hne : (C c * X ^ 2 + C b * X + C a : L[X]) ≠ 0 := by
    intro h0
    have c0 : a = 0 := by simpa using congrArg (fun p => coeff p 0) h0
    have c1 : b = 0 := by simpa [coeff_X, coeff_C] using congrArg (fun p => coeff p 1) h0
    have c2 : c = 0 := by simpa [coeff_X, coeff_C] using congrArg (fun p => coeff p 2) h0
    tauto
  refine (pr_mono fun r hr => ?_).trans (pr_roots _ hne 2 natDegree_quadratic_le)
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination hr

theorem pr_lin (a b : L) (h : ¬ (a = 0 ∧ b = 0)) :
    pr (fun r => a + b * r = 0) ≤ 1 / Fintype.card L := by
  have := pr_le_of_card (P := fun r => a + b * r = 0) (n := 1) fun S hS => card_le_one.2 fun x hx y hy => by
    have hb : b ≠ 0 := fun hb => h ⟨by simpa [hb] using hS x hx, hb⟩
    exact mul_left_cancel₀ hb (by linear_combination hS x hx - hS y hy)
  simpa using this

/-- A nonzero affine function of the joint coin (delta, theta) vanishes on 1/|L| of the coins. -/
theorem pr_affine {T : Type} [Fintype T] [DecidableEq T] (a b : L) (e : T → L)
    (h : ¬ (a = 0 ∧ b = 0 ∧ ∀ t, e t = 0)) :
    pr (fun c : L × (T → L) => a + b * c.1 + ∑ t, c.2 t * e t = 0) ≤ 1 / Fintype.card L := by
  by_cases hz : b = 0 ∧ ∀ t, e t = 0
  · rw [pr_false fun c hc => h ⟨by simpa [hz.1, hz.2] using hc, hz⟩]; positivity
  let f : L × (T → L) →+ L := AddMonoidHom.mk' (fun c => b * c.1 + ∑ t, c.2 t * e t) fun x y => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]; ring
  have hf : Function.Surjective f := fun y => by
    by_cases hb : b = 0
    · obtain ⟨t, ht⟩ : ∃ t, e t ≠ 0 := by by_contra hh; push Not at hh; exact hz ⟨hb, hh⟩
      refine ⟨(0, Pi.single t (y / e t)), ?_⟩
      simp only [f, AddMonoidHom.mk'_apply]
      rw [sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)]; simp [ht]
    · exact ⟨(y / b, 0), by simp [f]; field_simp⟩
  refine (pr_mono fun c hc => ?_).trans (pr_surj f hf (-a)).le
  simp only [f, AddMonoidHom.mk'_apply]; linear_combination hc

abbrev Cube (n : ℕ) := Fin n → Bool
/-- The multilinear indicator eq(tau, b). -/
def eqv {L : Type*} [CommRing L] {n : ℕ} (τ : Fin n → L) (b : Cube n) : L :=
  ∏ i, if b i then τ i else 1 - τ i
lemma sum_cube {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Cube (n + 1) → α) :
    ∑ b, f b = ∑ b : Cube n, (f (Fin.cons false b) + f (Fin.cons true b)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_add_distrib, add_comm]; rfl
lemma eqv_f {L : Type*} [CommRing L] {n : ℕ} (τ : Fin (n + 1) → L) (b : Cube n) :
    eqv τ (Fin.cons false b) = (1 - τ 0) * eqv (Fin.tail τ) b := by
  simp [eqv, Fin.prod_univ_succ, Fin.tail]
lemma eqv_t {L : Type*} [CommRing L] {n : ℕ} (τ : Fin (n + 1) → L) (b : Cube n) :
    eqv τ (Fin.cons true b) = τ 0 * eqv (Fin.tail τ) b := by
  simp [eqv, Fin.prod_univ_succ, Fin.tail]

lemma sum_cube0 {α : Type*} [AddCommMonoid α] (f : Cube 0 → α) : ∑ b, f b = f default :=
  Fintype.sum_subsingleton _ _
lemma eqv0 {L : Type*} [CommRing L] (τ : Fin 0 → L) (b : Cube 0) : eqv τ b = 1 := by simp [eqv]

/-- A nonzero table has a multilinear extension that vanishes on at most n/|L| of the points. -/
theorem pr_mle : ∀ (n : ℕ) (v : Cube n → L), v ≠ 0 →
    pr (fun τ : Fin n → L => ∑ b, eqv τ b * v b = 0) ≤ n / Fintype.card L
  | 0, v, hv => by
    rw [pr_false]; · simp
    intro τ h; apply hv; funext b
    rw [Fintype.sum_subsingleton _ b] at h
    simpa [eqv] using h
  | n + 1, v, hv => by
    obtain ⟨b0, hb0⟩ := Function.ne_iff.1 hv
    rw [← pr_equiv (Fin.consEquiv fun _ => L)]
    have h1 := pr_lin (v (Fin.cons false (Fin.tail b0)))
      (v (Fin.cons true (Fin.tail b0)) - v (Fin.cons false (Fin.tail b0))) (by
        rintro ⟨h1, h2⟩; apply hb0
        rw [← Fin.cons_self_tail b0]
        cases b0 0
        · exact h1
        · rw [h1, sub_zero] at h2; exact h2)
    have h2 := pr_prod_le (e := n / Fintype.card L) (P := fun r : L => v (Fin.cons false (Fin.tail b0)) +
      (v (Fin.cons true (Fin.tail b0)) - v (Fin.cons false (Fin.tail b0))) * r = 0)
      (Q := fun (r : L) (τ : Fin n → L) => ∑ b, eqv τ b *
        (v (Fin.cons false b) + (v (Fin.cons true b) - v (Fin.cons false b)) * r) = 0) (by positivity)
      fun r hr => pr_mle n _ (Function.ne_iff.2 ⟨Fin.tail b0, hr⟩)
    refine (pr_mono fun c hc => ?_).trans (h2.trans ?_)
    · rw [sum_cube] at hc
      rw [← hc]; refine sum_congr rfl fun b _ => ?_
      simp only [eqv_f, eqv_t, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]; ring
    · push_cast; rw [add_div]; linarith

/-- The tau round: (a + m)/|L|, 7/|L| for a = 2, m = 5. -/
theorem pr_tau (a m : ℕ) (v : Cube a → Cube m → L) (hv : v ≠ 0) :
    pr (fun τ : (Fin m → L) × (Fin a → L) => ∑ t, eqv τ.2 t * ∑ b, eqv τ.1 b * v t b = 0)
      ≤ (a + m : ℕ) / Fintype.card L := by
  obtain ⟨t0, ht0⟩ := Function.ne_iff.1 hv
  refine (pr_prod_le (e := a / Fintype.card L) (P := fun τ : Fin m → L => ∑ b, eqv τ b * v t0 b = 0)
    (Q := fun (τ1 : Fin m → L) (τ2 : Fin a → L) => ∑ t, eqv τ2 t * ∑ b, eqv τ1 b * v t b = 0) (by positivity)
    fun τ h => pr_mle a _ (Function.ne_iff.2 ⟨t0, h⟩)).trans ?_
  have := pr_mle m (v t0) ht0
  push_cast; rw [add_div]; linarith
end counts
end AesProofSig
#print axioms AesProofSig.Doomed.value_le
#print axioms AesProofSig.Doomed.grind
#print axioms AesProofSig.pr_affine
#print axioms AesProofSig.pr_tau
#print axioms AesProofSig.pr_surj
