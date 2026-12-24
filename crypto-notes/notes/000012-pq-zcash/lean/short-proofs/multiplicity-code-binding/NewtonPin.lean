import Mathlib
/-! Newton-chained pin: the counting step on an ideal fresh tree oracle. -/
open Polynomial Finset
namespace NewtonChainPin
variable {F : Type*} [Field F]

/-- one Newton step: u ↦ (u - u(a)) / (X - a). -/
noncomputable def step (u : F[X]) (a : F) : F[X] := (u - C (u.eval a)) /ₘ (X - C a)

/-- chained values y_j = u_{j-1}(a_j). -/
noncomputable def vals : (t : ℕ) → F[X] → (Fin t → F) → (Fin t → F)
  | 0, _, a => a
  | t+1, u, a => Fin.cons (u.eval (a 0)) (vals t (step u (a 0)) (Fin.tail a))

/-- last quotient u_t. -/
noncomputable def quot : (t : ℕ) → F[X] → (Fin t → F) → F[X]
  | 0, u, _ => u
  | t+1, u, a => quot t (step u (a 0)) (Fin.tail a)

/-- Newton form y_1 + (X-a_1)(y_2 + ... (X-a_t) q). -/
noncomputable def form : (t : ℕ) → (Fin t → F) → (Fin t → F) → F[X] → F[X]
  | 0, _, _, q => q
  | t+1, a, y, q => C (y 0) + (X - C (a 0)) * form t (Fin.tail a) (Fin.tail y) q

lemma step_spec (u : F[X]) (a : F) : C (u.eval a) + (X - C a) * step u a = u := by
  have : (X - C a) * step u a = u - C (u.eval a) := by
    unfold step
    exact mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot])
  rw [this]; ring

lemma step_form (a y : F) (q : F[X]) : step (C y + (X - C a) * q) a = q := by
  have h := step_spec (C y + (X - C a) * q) a
  have e : (C y + (X - C a) * q).eval a = y := by simp
  rw [e] at h
  exact mul_left_cancel₀ (X_sub_C_ne_zero a) (add_left_cancel h)

/-- Completeness of the z check: u is its Newton form. -/
theorem form_vals : ∀ (t : ℕ) (u : F[X]) (a : Fin t → F), form t a (vals t u a) (quot t u a) = u
  | 0, _, _ => rfl
  | t+1, u, a => by
    simp only [form, vals, quot, Fin.cons_zero, Fin.tail_cons]
    rw [form_vals t, step_spec]

/-- The Newton form is unique for any quotient. -/
theorem form_unique : ∀ (t : ℕ) (a y : Fin t → F) (q : F[X]),
    vals t (form t a y q) a = y ∧ quot t (form t a y q) a = q
  | 0, _, _, _ => ⟨Subsingleton.elim _ _, rfl⟩
  | t+1, a, y, q => by
    obtain ⟨h1, h2⟩ := form_unique t (Fin.tail a) (Fin.tail y) q
    simp only [form, vals, quot, step_form, h1, h2]
    simp

lemma form_sub : ∀ (t : ℕ) (a y : Fin t → F) (q q' : F[X]),
    form t a y q - form t a y q' = (∏ j, (X - C (a j))) * (q - q')
  | 0, _, _, _, _ => by simp [form]
  | t+1, a, y, q, q' => by
    have := form_sub t (Fin.tail a) (Fin.tail y) q q'
    simp only [form, Fin.prod_univ_succ]
    simp only [Fin.tail] at this ⊢
    linear_combination (X - C (a 0)) * this

/-- Equal chained values: u - u' = ∏(X - a_j) · (u_t - u'_t). -/
theorem sub_eq_of_vals_eq {t : ℕ} {u u' : F[X]} {a : Fin t → F} (h : vals t u a = vals t u' a) :
    u - u' = (∏ j, (X - C (a j))) * (quot t u a - quot t u' a) := by
  rw [← form_sub t a (vals t u a)]
  conv_rhs => rw [form_vals, h, form_vals]

lemma quot_deg {t : ℕ} {u u' : F[X]} {a : Fin t → F} (hne : u ≠ u')
    (h : vals t u a = vals t u' a) :
    quot t u a ≠ quot t u' a ∧ (u - u').natDegree = t + (quot t u a - quot t u' a).natDegree := by
  have e := sub_eq_of_vals_eq h
  have hq : quot t u a - quot t u' a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e; exact hne (sub_eq_zero.1 e)
  refine ⟨sub_ne_zero.1 hq, ?_⟩
  have hm : (∏ j, (X - C (a j))).Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  rw [e, natDegree_mul hm.ne_zero hq, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp

lemma natDegree_form_le : ∀ (t : ℕ) (a y : Fin t → F) (q : F[X]),
    (form t a y q).natDegree ≤ t + q.natDegree
  | 0, _, _, _ => by simp [form]
  | t+1, a, y, q => by
    have h := natDegree_form_le t (Fin.tail a) (Fin.tail y) q
    simp only [form]
    rw [natDegree_C_add]
    have := natDegree_mul_le (p := X - C (a 0)) (q := form t (Fin.tail a) (Fin.tail y) q)
    rw [natDegree_X_sub_C] at this
    omega

variable [Fintype F] [DecidableEq F]

lemma card_agree_le {u u' : F[X]} (h : u ≠ u') :
    #{x : F | u.eval x = u'.eval x} ≤ (u - u').natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  simp only [Finset.filter_val, Multiset.mem_filter] at hx
  rw [mem_roots (sub_ne_zero.2 h)]
  simp [hx.2]

/-- z check soundness: wrong values y (any quotient q) pass at most max(deg u, t + deg q) points z.
With deg u ≤ k'-1 and deg q ≤ k'-1-t this is k'-1. -/
theorem zcheck (t : ℕ) (u q : F[X]) (a y : Fin t → F) (h : y ≠ vals t u a) :
    #{z : F | u.eval z = (form t a y q).eval z} ≤ max u.natDegree (t + q.natDegree) := by
  have hne : u ≠ form t a y q := by
    intro e; apply h; rw [e]; exact (form_unique t a y q).1.symm
  refine (card_agree_le hne).trans ((natDegree_sub_le _ _).trans ?_)
  exact max_le_max le_rfl (natDegree_form_le _ _ _ _)

/-- The count: at most d(d-1)...(d-t+1) tuples, d = deg(u-u'). -/
theorem card_collide : ∀ (t : ℕ) (u u' : F[X]), u ≠ u' →
    #{a : Fin t → F | vals t u a = vals t u' a} ≤ (u - u').natDegree.descFactorial t
  | 0, u, u', _ => by simpa using card_filter_le (univ : Finset (Fin 0 → F)) _
  | t+1, u, u', hne => by
    set d := (u - u').natDegree with hd
    rw [card_eq_sum_card_fiberwise (f := fun a => a 0) (t := {x : F | u.eval x = u'.eval x})]
    · have hb : ∀ x ∈ ({x : F | u.eval x = u'.eval x} : Finset F),
          #{a ∈ ({a : Fin (t+1) → F | vals (t+1) u a = vals (t+1) u' a} : Finset _) | a 0 = x}
            ≤ (d - 1).descFactorial t := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        have h1 : vals 1 u (fun _ => x) = vals 1 u' (fun _ => x) := by
          simp only [vals, hx]
        obtain ⟨q1, q2⟩ := quot_deg hne h1
        simp only [quot] at q1 q2
        have ih := card_collide t _ _ q1
        have : (step u x - step u' x).natDegree = d - 1 := by omega
        rw [this] at ih
        refine le_trans ?_ ih
        apply card_le_card_of_injOn (fun a => Fin.tail a)
        · intro a ha
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
          have := congrArg Fin.tail ha.1
          simpa [vals, ha.2] using this
        · intro a ha b hb hab
          simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
          rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, ha.2, hb.2]
          exact congrArg _ hab
      refine (sum_le_card_nsmul _ _ _ hb).trans ?_
      have hc := card_agree_le hne
      rw [← hd] at hc
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0] at hc; simp [Nat.le_zero.1 hc]
      · obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        rw [he] at hc ⊢
        rw [Nat.succ_descFactorial_succ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hc
    · intro a ha
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      simpa [vals] using congrFun ha 0

omit [Fintype F] in
lemma deg_sub_le {k : ℕ} {u u' : F[X]} (hu : u.degree < k) (hu' : u'.degree < k) :
    (u - u').natDegree ≤ k - 1 := by
  by_cases h : u - u' = 0
  · simp [h]
  · have : (u - u').degree < k := (degree_sub_le _ _).trans_lt (max_lt hu hu')
    have := (natDegree_lt_iff_degree_lt h).2 this
    omega

/-- **Newton-chained pin, pair form.** Distinct u,u' of degree < k: equal chained values on at most
∏_{j=1..t}(k-j) ≤ (k-1)^t of the |F|^t point tuples. -/
theorem pin_pair (k t : ℕ) (u u' : F[X]) (hu : u.degree < k) (hu' : u'.degree < k) (hne : u ≠ u') :
    #{a : Fin t → F | vals t u a = vals t u' a} ≤ (k - 1).descFactorial t ∧
    (#{a : Fin t → F | vals t u a = vals t u' a} : ℝ) / Fintype.card (Fin t → F)
      ≤ (((k - 1 : ℕ) : ℝ) / Fintype.card F) ^ t := by
  have h1 := (card_collide t u u' hne).trans (Nat.descFactorial_le t (deg_sub_le hu hu'))
  refine ⟨h1, ?_⟩
  have h2 := h1.trans (Nat.descFactorial_le_pow _ _)
  rw [div_pow, Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  exact_mod_cast h2

/-! ### The chain: o calls, r points per call; each call is indexed by the values sent so far -/

lemma card_eval {Y O : Type} [Fintype Y] [DecidableEq Y] [Fintype O] (y : Y) (P : O → Prop)
    [DecidablePred P] :
    #{G : Y → O | P (G y)} * Fintype.card O = #{x | P x} * Fintype.card (Y → O) := by
  have e := Equiv.funSplitAt y O
  have h1 : #{G : Y → O | P (G y)} = #{x | P x} * Fintype.card ({j // j ≠ y} → O) := by
    rw [← card_univ, ← card_product]
    apply card_bij (fun G _ => Equiv.funSplitAt y O G)
    · intro G hG; simpa using hG
    · intro a _ b _ h; exact (Equiv.funSplitAt y O).injective h
    · intro b hb
      refine ⟨(Equiv.funSplitAt y O).symm b, ?_, by simp⟩
      simpa using hb
  rw [h1, Fintype.card_congr (Equiv.funSplitAt y O), Fintype.card_prod]; ring

/-- Tree oracle: a call answers in Ω, and the next call is selected by the values absorbed. A uniform
element is a random oracle on the fresh cells below one commit cell. -/
def Orc' (Ω Y : Type) : ℕ → Type
  | 0 => Unit
  | o+1 => Ω × (Y → Orc' Ω Y o)

instance instFin' (Ω Y : Type) [Fintype Ω] [Fintype Y] [DecidableEq Y] :
    (o : ℕ) → Fintype (Orc' Ω Y o)
  | 0 => inferInstanceAs (Fintype Unit)
  | o+1 => letI := instFin' Ω Y o
      inferInstanceAs (Fintype (Ω × (Y → Orc' Ω Y o)))

section parsed
variable {K Ω : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω] {r : ℕ}
  (parse : Ω → Option (Fin r → K))

/-- u sends the value blocks ys along its own chain, no answer being rejected. -/
def Sends : (o : ℕ) → Orc' Ω (Fin r → K) o → K[X] → List (Fin r → K) → Prop
  | 0, _, _, ys => ys = []
  | o+1, H, u, ys => ∃ a, parse H.1 = some a ∧ ∃ zs, ys = vals r u a :: zs ∧
      Sends o (H.2 (vals r u a)) (quot r u a) zs

open Classical in
theorem parsed_pair (φ : ℕ) (hφ : ∀ a, #{ω | parse ω = some a} ≤ φ) :
    ∀ (o : ℕ) (u u' : K[X]), u ≠ u' →
    #{H : Orc' Ω (Fin r → K) o | ∃ ys, Sends parse o H u ys ∧ Sends parse o H u' ys}
        * Fintype.card Ω ^ o
      ≤ (u - u').natDegree.descFactorial (r * o) * φ ^ o * Fintype.card (Orc' Ω (Fin r → K) o)
  | 0, u, u', _ => by simpa using card_filter_le (univ : Finset (Orc' Ω (Fin r → K) 0)) _
  | o+1, u, u', hne => by
    set d := (u - u').natDegree with hd
    have hpos : 0 < Fintype.card (Orc' Ω (Fin r → K) o) := by
      apply Fintype.card_pos_iff.2
      clear hd
      induction o with
      | zero => exact ⟨()⟩
      | succ n ih => exact ⟨(Classical.arbitrary Ω, fun _ => ih.some)⟩
    have hc : Fintype.card (Orc' Ω (Fin r → K) (o+1))
        = Fintype.card Ω * Fintype.card ((Fin r → K) → Orc' Ω (Fin r → K) o) := by
      change Fintype.card (Ω × ((Fin r → K) → Orc' Ω (Fin r → K) o)) = _
      rw [Fintype.card_prod]
    set N := Fintype.card ((Fin r → K) → Orc' Ω (Fin r → K) o)
    let Gd : (Fin r → K) → Finset ((Fin r → K) → Orc' Ω (Fin r → K) o) := fun a =>
      {G | ∃ ys, Sends parse o (G (vals r u a)) (quot r u a) ys ∧
        Sends parse o (G (vals r u a)) (quot r u' a) ys}
    have hs : #{H : Orc' Ω (Fin r → K) (o+1) |
          ∃ ys, Sends parse (o+1) H u ys ∧ Sends parse (o+1) H u' ys}
        ≤ ∑ a ∈ ({a : Fin r → K | vals r u a = vals r u' a} : Finset _),
          #(({ω | parse ω = some a} : Finset Ω) ×ˢ Gd a) := by
      refine le_trans ?_ card_biUnion_le
      apply card_le_card_of_injOn (fun H : Orc' Ω (Fin r → K) (o+1) => (H.1, H.2))
      · intro H hH
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hH
        obtain ⟨ys, ⟨a, ha, zs, e1, h1⟩, ⟨a', ha', zs', e2, h2⟩⟩ := hH
        obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
        obtain ⟨e3, rfl⟩ := List.cons.inj (e1.symm.trans e2)
        rw [← e3] at h2
        simp only [mem_coe, mem_biUnion, mem_product, mem_filter, mem_univ, true_and, Gd]
        exact ⟨a, e3, ha, zs, h1, h2⟩
      · intro a _ b _ h
        exact h
    have hb : ∀ a ∈ ({a : Fin r → K | vals r u a = vals r u' a} : Finset _),
        #(({ω | parse ω = some a} : Finset Ω) ×ˢ Gd a) * Fintype.card Ω ^ o
          ≤ φ * ((d - r).descFactorial (r * o) * φ ^ o * N) := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      obtain ⟨q1, q2⟩ := quot_deg hne ha
      have ih := parsed_pair φ hφ o _ _ q1
      have e : (quot r u a - quot r u' a).natDegree = d - r := by omega
      rw [e] at ih
      have h3 := card_eval (vals r u a) (fun x : Orc' Ω (Fin r → K) o =>
        ∃ ys, Sends parse o x (quot r u a) ys ∧ Sends parse o x (quot r u' a) ys)
      rw [card_product, mul_assoc]
      apply Nat.mul_le_mul (hφ a)
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc _ = (_ * Fintype.card (Orc' Ω (Fin r → K) o)) * Fintype.card Ω ^ o := mul_right_comm _ _ _
        _ = _ := by rw [h3]
        _ = (_ * Fintype.card Ω ^ o) * N := mul_right_comm _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ ih
        _ = _ := mul_right_comm _ _ _
    have h4 := sum_le_card_nsmul _ _ _ hb
    rw [← sum_mul, smul_eq_mul] at h4
    have h5 := card_collide r u u' hne
    have h6 : d.descFactorial (r * (o+1)) = (d - r).descFactorial (r * o) * d.descFactorial r := by
      rw [← Nat.descFactorial_mul_descFactorial (k := r) (m := r * (o+1)) (by nlinarith)]
      congr 2; rw [mul_add]; omega
    rw [hc, h6, pow_succ, ← mul_assoc]
    calc _ ≤ (d.descFactorial r * (φ * ((d - r).descFactorial (r * o) * φ ^ o * N)))
            * Fintype.card Ω := by
          apply Nat.mul_le_mul_right
          exact (Nat.mul_le_mul_right _ hs).trans (h4.trans (Nat.mul_le_mul_right _ h5))
      _ = _ := by ring

open Classical in
/-- **List form, parsed answers.** Each r-tuple of points is parsed from at most φ answers
(φ/|Ω| = 2^(-rw)); rejection allowed. Pr[two members send the same values]
≤ C(|L|,2) ∏_{j≤ro}(k-j) (φ/|Ω|)^o. -/
theorem pin_list_parsed (φ : ℕ) (hφ : ∀ a, #{ω | parse ω = some a} ≤ φ) (k o : ℕ)
    (L : Finset K[X]) (hL : ∀ u ∈ L, u.degree < k) :
    #{H : Orc' Ω (Fin r → K) o | ∃ u ∈ L, ∃ u' ∈ L, u ≠ u' ∧
        ∃ ys, Sends parse o H u ys ∧ Sends parse o H u' ys} * Fintype.card Ω ^ o
      ≤ (#L).choose 2 *
        ((k - 1).descFactorial (r * o) * φ ^ o * Fintype.card (Orc' Ω (Fin r → K) o)) := by
  have hsub : ({H : Orc' Ω (Fin r → K) o | ∃ u ∈ L, ∃ u' ∈ L, u ≠ u' ∧
        ∃ ys, Sends parse o H u ys ∧ Sends parse o H u' ys} : Finset _)
      ⊆ (powersetCard 2 L).biUnion
        (fun s => {H : Orc' Ω (Fin r → K) o | ∃ ys, ∀ u ∈ s, Sends parse o H u ys}) := by
    intro H hH
    simp only [mem_filter, mem_univ, true_and] at hH
    obtain ⟨u, hu, u', hu', hne, ys, h, h'⟩ := hH
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    refine ⟨{u, u'}, ⟨?_, card_pair hne⟩, ys, ?_⟩
    · intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption
    · simp [h, h']
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul, ← card_powersetCard, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro s hs
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hs
  obtain ⟨u, u', hne, rfl⟩ := card_eq_two.1 h2
  have hd := Nat.descFactorial_le (r * o) (deg_sub_le (hL u (h1 (by simp))) (hL u' (h1 (by simp))))
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    ((parsed_pair parse φ hφ o u u' hne).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)))
  intro H hH
  simp only [mem_filter, mem_univ, true_and] at hH ⊢
  obtain ⟨ys, h⟩ := hH
  exact ⟨ys, h u (by simp), h u' (by simp)⟩

/-- non-vacuity: X and 0 do collide when the single point is 0. -/
example : ∃ ys, Sends (K := K) (r := 1) some 1 (0, fun _ => ()) X ys ∧
    Sends (K := K) (r := 1) some 1 (0, fun _ => ()) 0 ys :=
  ⟨_, ⟨0, rfl, [], rfl, rfl⟩, ⟨0, rfl, [], by simp [vals], rfl⟩⟩
end parsed

omit [Fintype F] [DecidableEq F] in
/-- exact criterion: equal chained values iff ∏(X - a_j) divides u - u'. -/
theorem vals_eq_iff {t : ℕ} (u u' : F[X]) (a : Fin t → F) :
    vals t u a = vals t u' a ↔ (∏ j, (X - C (a j))) ∣ u - u' := by
  refine ⟨fun h => ⟨_, sub_eq_of_vals_eq h⟩, fun ⟨q, hq⟩ => ?_⟩
  have h := form_sub t a (vals t u' a) (quot t u' a + q) (quot t u' a)
  rw [form_vals, add_sub_cancel_left, ← hq, sub_left_inj] at h
  rw [← h]
  exact (form_unique _ _ _ _).1

open Classical in
/-- **Round-by-round form, one round.** The tuples a at which some value vector y keeps more
than T members of L number at most C(|L|,2) ∏(k-j) / C(T+1,2). -/
theorem pin_round_by_round (k t T : ℕ) (L : Finset F[X]) (hL : ∀ u ∈ L, u.degree < k) :
    #{a : Fin t → F | ∃ y, T < #{u ∈ L | vals t u a = y}} * (T + 1).choose 2
      ≤ (#L).choose 2 * (k - 1).descFactorial t := by
  let R : (Fin t → F) → Finset F[X] → Prop := fun a s => ∀ u ∈ s, ∀ u' ∈ s, vals t u a = vals t u' a
  rw [← card_powersetCard 2 L]
  apply card_mul_le_card_mul R
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨y, hy⟩ := ha
    refine (Nat.choose_le_choose 2 hy).trans ?_
    rw [← card_powersetCard]
    apply card_le_card
    intro s hs
    rw [mem_powersetCard] at hs
    simp only [mem_bipartiteAbove, mem_powersetCard]
    refine ⟨⟨hs.1.trans (filter_subset _ _), hs.2⟩, fun u hu u' hu' => ?_⟩
    rw [(mem_filter.1 (hs.1 hu)).2, (mem_filter.1 (hs.1 hu')).2]
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hs
    obtain ⟨u, u', hne, rfl⟩ := card_eq_two.1 h2
    refine le_trans (card_le_card ?_)
      (pin_pair k t u u' (hL u (h1 (by simp))) (hL u' (h1 (by simp))) hne).1
    intro a ha
    simp only [mem_bipartiteBelow, mem_filter, mem_univ, true_and] at ha ⊢
    exact ha.2 u (by simp) u' (by simp)

/-- non-vacuity and tightness: u = X(X-1), u' = 0, k = 3, t = 2 collide on exactly 2 = 2·1 tuples,
over every finite field. -/
example : #{a : Fin 2 → F | vals 2 (X * (X - C 1) : F[X]) a = vals 2 0 a} = 2 := by
  apply le_antisymm
  · have hne : (X * (X - C 1) : F[X]) ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)
    refine (pin_pair 3 2 _ _ ?_ (by rw [degree_zero]; exact WithBot.bot_lt_coe 3) hne).1
    rw [degree_mul, degree_X, degree_X_sub_C]; decide
  · have : ({![0, 1], ![1, 0]} : Finset (Fin 2 → F)) ⊆
        ({a : Fin 2 → F | vals 2 (X * (X - C 1) : F[X]) a = vals 2 0 a} : Finset _) := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      simp only [mem_filter, mem_univ, true_and, vals_eq_iff]
      rcases ha with rfl | rfl
      · simp
      · simp [mul_comm]
    refine le_trans (le_of_eq (card_pair ?_).symm) (card_le_card this)
    intro h; simpa using congrFun h 0

set_option exponentiation.threshold 600 in
/-- the rate arithmetic: at k' = 4481, four points per call give > 463 bits
(F = F_(65521^8)). -/
example : (4480 : ℕ) ^ 4 * 2 ^ 463 ≤ (65521 ^ 8) ^ 4 := by norm_num

#print axioms pin_pair
#print axioms pin_list_parsed
#print axioms pin_round_by_round
#print axioms zcheck
#print axioms form_vals
#print axioms form_unique
#print axioms vals_eq_iff
end NewtonChainPin
