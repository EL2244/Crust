import LayoutProtocol.ProtocolDefs
/-! Uniform probabilities and degrees. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer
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
end

lemma union_le {Ω β : Type} [Fintype Ω] (L : Finset β) (ev : β → Ω → Prop) {c : β → ℝ}
    (h : ∀ b ∈ L, Pr (ev b) ≤ c b) {p : Ω → Prop} (hp : ∀ o, p o → ∃ b ∈ L, ev b o) : Pr p ≤ ∑ b ∈ L, c b := by
  have := Pr_count L ev (Bad := p) one_pos fun o ho => by
    obtain ⟨b, h1, h2⟩ := hp o ho
    exact card_pos.2 ⟨b, mem_filter.2 ⟨h1, h2⟩⟩
  exact this.trans (by simpa using sum_le_sum h)

lemma Q_gt {B : Type} [Field B] [Fintype B] : (1 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.one_lt_card

lemma off_iff {α : Type} [Fintype α] {ε : ℝ} {P : α → Prop} : Off ε P ↔ Pr (fun a => ¬ P a) ≤ ε :=
  ⟨fun ⟨_, h1, h2⟩ => (Pr_mono fun a h => by_contra fun h' => h (h2 a h')).trans h1,
    fun h => ⟨_, h, fun _ h => not_not.1 h⟩⟩

lemma Off.mono {α : Type} [Fintype α] {ε ε' : ℝ} {P P' : α → Prop} (h : Off ε P) (he : ε ≤ ε')
    (hp : ∀ a, P a → P' a) : Off ε' P' :=
  let ⟨b, h1, h2⟩ := h; ⟨b, h1.trans he, fun a ha => hp a (h2 a ha)⟩

theorem Pr_kills {B : Type} [Field B] [Fintype B] {A : Type} [AddCommGroup A] [Module B A] [Finite A] (V : Submodule B A) :
    Pr (fun γ : A →ₗ[B] B => ∀ a ∈ V, γ a = 0) = 1 / (Fintype.card B : ℝ) ^ finrank B V := by
  have : Module.Finite B V := Module.Finite.of_finite
  let r : (A →ₗ[B] B) →+ (V →ₗ[B] B) := (LinearMap.lcomp B _ V.subtype).toAddMonoidHom
  have hr : Function.Surjective r := fun f => LinearMap.exists_extend f
  have c1 : Nat.card (V →ₗ[B] B) = Fintype.card B ^ finrank B V := by
    rw [← Nat.card_congr ((finBasis B V).constr B (M' := B)).toEquiv]; simp
  have c2 := AddSubgroup.card_mul_index r.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hr, AddSubgroup.card_top, c1] at c2
  have c3 : Nat.card r.ker = #{γ : A →ₗ[B] B | ∀ a ∈ V, γ a = 0} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_)
    simp [r, LinearMap.ext_iff]
  have hG : 0 < Fintype.card B := Fintype.card_pos
  unfold Pr
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_pos.ne') (by positivity), one_mul]
  norm_cast
  rw [← Nat.card_eq_fintype_card (α := A →ₗ[B] B), ← c2, c3]

end ClaimLayer
