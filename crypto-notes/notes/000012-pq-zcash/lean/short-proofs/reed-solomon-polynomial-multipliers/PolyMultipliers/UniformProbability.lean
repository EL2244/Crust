import PolyMultipliers.TestDefinitions
/-! Elementary facts on uniform probabilities and on degrees. -/
open Polynomial Finset
open scoped Classical
namespace PolyMultLevels
section
variable {α β : Type} [Fintype α] [Fintype β]

lemma Pr_nonneg (E : α → Prop) : 0 ≤ Pr E := by unfold Pr; positivity

lemma Pr_mono {E F : α → Prop} (h : ∀ a, E a → F a) : Pr E ≤ Pr F := by
  unfold Pr
  gcongr
  exact h _

lemma Pr_le_one (E : α → Prop) : Pr E ≤ 1 := by
  unfold Pr
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)

lemma Pr_false {E : α → Prop} (h : ∀ a, ¬ E a) : Pr E = 0 := by
  unfold Pr
  rw [filter_false_of_mem fun a _ => h a]; simp

lemma Pr_congr {E F : α → Prop} (h : ∀ a, E a ↔ F a) : Pr E = Pr F := by
  rw [show E = F from funext fun a => propext (h a)]

lemma Pr_le_of_card {E : α → Prop} {n : ℕ} (h : #{a | E a} ≤ n) : Pr E ≤ n / Fintype.card α := by
  unfold Pr; gcongr

lemma Pr_eq_sum (E : α → Prop) : Pr E = (∑ a, if E a then (1 : ℝ) else 0) / Fintype.card α := by
  unfold Pr; simp

lemma Pr_equiv (e : α ≃ β) (E : β → Prop) : Pr (fun a => E (e a)) = Pr E := by
  rw [Pr_eq_sum, Pr_eq_sum, Fintype.card_congr e, e.sum_comp fun b => if E b then (1 : ℝ) else 0]

lemma Pr_prod (E : α × β → Prop) :
    Pr E = (∑ a, Pr fun b => E (a, b)) / Fintype.card α := by
  simp only [Pr_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]
  push_cast
  rw [div_div, mul_comm]

/-- conditioning on the first coordinate -/
lemma Pr_prod_le {E : α × β → Prop} {Bad : α → Prop} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : ∀ a, Bad a → Pr (fun b => E (a, b)) ≤ p) (h2 : ∀ a, ¬ Bad a → Pr (fun b => E (a, b)) ≤ q) :
    Pr E ≤ Pr Bad * p + q := by
  rw [Pr_prod]
  rcases isEmpty_or_nonempty α with h | h
  · simp only [univ_eq_empty, sum_empty, zero_div]
    have := Pr_nonneg Bad
    positivity
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc, Pr_eq_sum Bad]
  calc _ ≤ ∑ a, ((if Bad a then (1 : ℝ) else 0) * p + q) := by
        refine sum_le_sum fun a _ => ?_
        split_ifs with hb
        · linarith [h1 a hb]
        · linarith [h2 a hb]
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]; field_simp

lemma Pr_prod_le' {E : α × β → Prop} {q : ℝ} (hq : 0 ≤ q) (h : ∀ a, Pr (fun b => E (a, b)) ≤ q) :
    Pr E ≤ q := by
  have := Pr_prod_le (E := E) (Bad := fun _ => False) le_rfl hq (fun _ h => h.elim) fun a _ => h a
  simpa using this

lemma Pr_or_le (E F : α → Prop) : Pr (fun a => E a ∨ F a) ≤ Pr E + Pr F := by
  simp only [Pr_eq_sum, ← add_div, ← sum_add_distrib]
  gcongr with a
  by_cases h1 : E a <;> by_cases h2 : F a <;> simp [h1, h2]

/-- independent events -/
lemma Pr_pi {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)] (E : ∀ i, A i → Prop) :
    Pr (fun x : ∀ i, A i => ∀ i, E i (x i)) = ∏ i, Pr (E i) := by
  unfold Pr
  rw [prod_div_distrib, Fintype.card_pi, ← Nat.cast_prod, ← Fintype.card_piFinset]
  push_cast
  congr 3
  ext x; simp

/-- Markov's inequality for a count of events -/
lemma Pr_count {τ : Type} (Ts : Finset τ) (Ev : τ → α → Prop) {Bad : α → Prop} {c : ℕ} (hc : 0 < c)
    (h : ∀ a, Bad a → c ≤ #{t ∈ Ts | Ev t a}) : Pr Bad ≤ (∑ t ∈ Ts, Pr (Ev t)) / c := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  simp only [Pr_eq_sum, ← sum_div]
  rw [div_right_comm, sum_comm]
  gcongr
  rw [le_div_iff₀ hc', sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_boole]
  split_ifs with hb
  · rw [one_mul]; exact_mod_cast h a hb
  · simp
end

section
variable {E : Type} [Field E]
lemma deg_lt_iff (P : E[X]) (n : ℕ) : P.degree < (n : ℕ) ↔ P = 0 ∨ P.natDegree < n := by
  by_cases h : P = 0
  · simp [h]
  · simp [h, natDegree_lt_iff_degree_lt h]

lemma deg_mul_lt {D P : E[X]} {d n m : ℕ} (hD : D.natDegree ≤ d) (hP : P.degree < (n : ℕ))
    (h : n + d ≤ m) : (D * P).degree < (m : ℕ) := by
  rw [deg_lt_iff] at hP ⊢
  rcases hP with rfl | hP
  · simp
  · right
    have := natDegree_mul_le (p := D) (q := P)
    omega

lemma deg_add_lt {P Q : E[X]} {n : ℕ} (hP : P.degree < (n : ℕ)) (hQ : Q.degree < (n : ℕ)) :
    (P + Q).degree < (n : ℕ) := lt_of_le_of_lt (degree_add_le _ _) (max_lt hP hQ)

lemma deg_sub_lt {P Q : E[X]} {n : ℕ} (hP : P.degree < (n : ℕ)) (hQ : Q.degree < (n : ℕ)) :
    (P - Q).degree < (n : ℕ) := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hP hQ)

lemma deg_sum_lt {ι : Type} (t : Finset ι) {P : ι → E[X]} {n : ℕ}
    (h : ∀ i ∈ t, (P i).degree < (n : ℕ)) : (∑ i ∈ t, P i).degree < (n : ℕ) :=
  mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => mem_degreeLT.2 (h i hi))

lemma deg_lt_mono {P : E[X]} {n m : ℕ} (hP : P.degree < (n : ℕ)) (h : n ≤ m) :
    P.degree < (m : ℕ) := lt_of_lt_of_le hP (by exact_mod_cast h)

variable {B : Type} [Field B] [Algebra B E] {Dom : Finset B}
@[simp] lemma ev_add (P Q : E[X]) (x : Dom) : ev (P + Q) x = ev P x + ev Q x := eval_add
@[simp] lemma ev_sub (P Q : E[X]) (x : Dom) : ev (P - Q) x = ev P x - ev Q x := eval_sub _ _ _
@[simp] lemma ev_mul (P Q : E[X]) (x : Dom) : ev (P * Q) x = ev P x * ev Q x := eval_mul
@[simp] lemma ev_C (a : E) (x : Dom) : ev (C a) x = a := eval_C
@[simp] lemma ev_zero (x : Dom) : ev (0 : E[X]) x = 0 := eval_zero
@[simp] lemma ev_one (x : Dom) : ev (1 : E[X]) x = 1 := eval_one
@[simp] lemma ev_neg (P : E[X]) (x : Dom) : ev (-P) x = -ev P x := eval_neg _ _
@[simp] lemma ev_pow (P : E[X]) (n : ℕ) (x : Dom) : ev (P ^ n) x = ev P x ^ n := eval_pow _
@[simp] lemma ev_smul (a : E) (P : E[X]) (x : Dom) : ev (a • P) x = a * ev P x := by
  simp [ev]
lemma ev_X (x : Dom) : ev (X : E[X]) x = algebraMap B E x := eval_X
lemma ev_sum {ι : Type} (t : Finset ι) (P : ι → E[X]) (x : Dom) :
    ev (∑ i ∈ t, P i) x = ∑ i ∈ t, ev (P i) x := eval_finsetSum _ _ _
lemma ev_prod {ι : Type} (t : Finset ι) (P : ι → E[X]) (x : Dom) :
    ev (∏ i ∈ t, P i) x = ∏ i ∈ t, ev (P i) x := eval_prod _ _ _
lemma ev_map {K : Type} [Field K] [Algebra B K] [Algebra K E] [IsScalarTower B K E] (P : K[X])
    (x : Dom) : ev (P.map (algebraMap K E)) x = algebraMap K E (ev P x) := by
  rw [ev, ev, IsScalarTower.algebraMap_apply B K E, eval_map, eval₂_hom]

/-- a polynomial of degree below `|S|` that vanishes on `S` is zero -/
lemma eq_zero_of_ev {S : Finset Dom} {P : E[X]} (hd : P.degree < (#S : ℕ))
    (h : ∀ x ∈ S, ev P x = 0) : P = 0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero S
    (((algebraMap B E).injective.comp Subtype.val_injective).injOn) hd h

variable {M : Type} {k : ℕ} {S : Finset Dom} {V : M → Dom → E}
/-- uniqueness of the fraction -/
theorem Frac.cross {d d' : ℕ} {D D' : E[X]} {P P' : M → E[X]} (h : Frac k d S V D P)
    (h' : Frac k d' S V D' P') (hS : k + d + d' ≤ #S) (c : M) : D * P' c = D' * P c := by
  rw [← sub_eq_zero]
  refine eq_zero_of_ev (S := S) (deg_sub_lt (deg_mul_lt h.degD (h'.degP c) (by omega))
    (deg_mul_lt h'.degD (h.degP c) (by omega))) fun x hx => ?_
  simp only [ev_sub, ev_mul, ← h.eq c x hx, ← h'.eq c x hx]; ring

lemma Frac.mono {d d' : ℕ} {D : E[X]} {P : M → E[X]} (h : Frac k d S V D P) (hd : d ≤ d') :
    Frac k d' S V D P :=
  ⟨h.ne, h.degD.trans hd, fun c => deg_lt_mono (h.degP c) (by omega), h.eq⟩
end
end PolyMultLevels
