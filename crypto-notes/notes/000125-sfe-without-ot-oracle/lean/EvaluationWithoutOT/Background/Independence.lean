import EvaluationWithoutOT.Background.Cells

/-! # More about independent cells, mixtures, and events that are independent given a third -/

noncomputable section
namespace EvaluationWithoutOT
open Finset

variable {ι κ V Ω α β γ : Type}

/-! ## Independent cells -/

namespace IndepCells
variable {μ ν : Law (ι → V)}

/-- Two independent tables may be combined cell by cell. -/
theorem combine {μ : Law (ι → α)} {ν : Law (ι → β)} (hμ : IndepCells μ) (hν : IndepCells ν) (f : ι → α → β → γ) :
    IndepCells (μ.bind fun x => ν.map fun y i => f i (x i) (y i)) := by
  intro T _ φ
  simp only [Law.ex_bind, Law.ex_map]
  rw [← hμ T fun x => ν.ex fun y => φ fun i => f i (x i) (y i)]
  refine Law.ex_congr _ fun x => ?_
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun x' => ?_
  rw [← hν T fun y => φ fun i => f i (T.piecewise x' x i) (y i)]
  refine Law.ex_congr _ fun y => Law.ex_congr _ fun y' => congrArg φ (funext fun i => ?_)
  by_cases hi : i ∈ T <;> simp [hi]

/-- The probability of an event is determined by the laws of the cells that it looks at. -/
theorem pr_eq_of_same_cells (hμ : IndepCells μ) (hν : IndepCells ν) {T : Set ι}
    (same : ∀ i ∈ T, μ.map (· i) = ν.map (· i)) {E : (ι → V) → Prop} (dep : DependsOn E T) : μ.pr E = ν.pr E := by
  have restricted := (hμ.comp (e := fun i : T => i.1) Subtype.val_injective).ext (hν.comp Subtype.val_injective)
    fun i => by simpa using same i i.2
  obtain ⟨F, rfl⟩ := dependsOn_iff_exists_comp.1 dep
  exact congrArg (·.pr F) restricted

/-- Let the event `G` fix the value of a uniform cell, and let `E` hold whenever that value is changed to one in `free`.
Then `E` is at least `#free` times as likely as `G`. -/
theorem card_mul_pr_le [DecidableEq ι] (h : IndepCells μ) {i : ι} {values free : Finset V} (some : values.Nonempty)
    (uniform : μ.map (· i) = unifOn values some) (sub : free ⊆ values) {E G : (ι → V) → Prop} {m : V}
    (change : ∀ x, G x → x i = m ∧ ∀ m' ∈ free, E (Function.update x i m')) : free.card * μ.pr G ≤ μ.pr E := by
  classical
  -- Draw the cell `i` after all the others, and count its values.
  have count (E : (ι → V) → Prop) :
      μ.pr E = μ.ex fun x => ((values.filter fun m => E (Function.update x i m)).card : ℝ) / values.card := by
    rw [Law.pr_eq, ← h {i}]
    refine Law.ex_congr _ fun x => ?_
    rw [← pr_unifOn values some, ← uniform, Law.pr_map, ← Law.pr_eq]
    refine Law.pr_congr _ fun y => Eq.to_iff (congrArg E (funext fun a => ?_))
    by_cases e : a = i <;> simp [e]
  rw [count G, count E, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun x => ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  obtain none | ⟨m₀, hit⟩ := (values.filter fun m => G (Function.update x i m)).eq_empty_or_nonempty
  · simp [none]
  have single : (values.filter fun m => G (Function.update x i m)).card ≤ ({m} : Finset V).card :=
    card_le_card fun m' hm => by simpa using (change _ (mem_filter.1 hm).2).1
  have many : free.card ≤ (values.filter fun m => E (Function.update x i m)).card :=
    card_le_card fun m' hm => mem_filter.2 ⟨sub hm, by simpa using (change _ (mem_filter.1 hit).2).2 m' hm⟩
  exact_mod_cast (Nat.mul_le_mul many single).trans (Nat.mul_one _).le

end IndepCells

/-! ## Mixtures -/

/-- A law that differs from `a` with probability at most `p` is a mixture, with the weight `1 - p` on `a`. -/
theorem exists_mixture (μ : Law α) (a : α) {p : ℝ} (h : μ.pr (· ≠ a) ≤ p) :
    ∃ ν : Law α, ∀ φ, p * ν.ex φ + (1 - p) * φ a = μ.ex φ := by
  classical
  have nonneg := μ.pr_nonneg (· ≠ a)
  obtain ⟨r, r0, r1, hr⟩ : ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ p * r = μ.pr (· ≠ a) := by
    rcases (nonneg.trans h).eq_or_lt with rfl | pos
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨μ.pr (· ≠ a) / p, by positivity, (div_le_one pos).2 h, by field_simp⟩
  refine ⟨(coin r).bind fun b => if b then μ.cond (· ≠ a) else .pure a, fun φ => ?_⟩
  have e := μ.pr_mul_ex_cond (· ≠ a) fun b => φ b - φ a
  rw [μ.ex_congr (ψ := fun b => φ b - φ a) fun b => by by_cases e : b = a <;> simp [e]] at e
  simp only [Law.ex_sub, Law.ex_const, ← hr] at e
  simp only [Law.ex_bind, ex_coin r0 r1, ite_true, Bool.false_eq_true, ite_false, Law.ex_pure]
  linear_combination e

/-- Mixtures of close laws are close. -/
theorem close_bind_on_support (μ : Law Ω) {f g : Ω → Law α} {ε : Ω → ℝ} (h : ∀ ω ∈ μ.support, Close (ε ω) (f ω) (g ω)) :
    Close (μ.ex ε) (μ.bind f) (μ.bind g) :=
  close_of_pr_le fun E => by
    rw [Law.pr_bind, Law.pr_bind, ← Law.ex_add]
    exact μ.ex_mono_support fun ω hω => (h ω hω).pr_le E

/-! ## Independence given an event -/

/-- The events `A` and `B` are independent given the event `P`. -/
def IndepOn (μ : Law Ω) (P A B : Ω → Prop) : Prop :=
  (μ.pr fun ω => P ω ∧ A ω ∧ B ω) * μ.pr P = (μ.pr fun ω => P ω ∧ A ω) * μ.pr fun ω => P ω ∧ B ω

variable {μ : Law Ω} {P A B : Ω → Prop}

theorem IndepOn.symm (h : IndepOn μ P A B) : IndepOn μ P B A := by
  rw [IndepOn, μ.pr_congr fun ω => and_congr_right' (and_comm (a := B ω)), h, mul_comm]

/-- An event that `P` decides is independent of every other event given `P`. -/
theorem IndepOn.of_constant {c : Prop} (h : ∀ ω, P ω → (A ω ↔ c)) : IndepOn μ P A B := by
  rw [IndepOn, μ.pr_congr fun ω => and_congr_right fun hP => and_congr_left' (c := B ω) (h ω hP),
    μ.pr_congr fun ω => and_congr_right (h ω)]
  by_cases hc : c <;> simp [hc, mul_comm]

/-- Suppose that on `P`, whatever the value of `X`, all possible values of `Y` are equally likely. Then an event about
`X` and an event about `Y` are independent given `P`. -/
theorem IndepOn.of_equally_likely (X : Ω → α) (Y : Ω → β) (c : α → ℝ)
    (even : ∀ x y, P x → P y → (μ.pr fun ω => P ω ∧ X ω = X x ∧ Y ω = Y y) = c (X x))
    (hA : ∀ x y, P x → P y → X x = X y → A x → A y) (hB : ∀ x y, P x → P y → Y x = Y y → B x → B y) :
    IndepOn μ P A B := by
  classical
  obtain ⟨on, mem_on⟩ : ∃ on : (Ω → Prop) → Finset Ω, ∀ E ω, ω ∈ on E ↔ ω ∈ μ.support ∧ P ω ∧ E ω :=
    ⟨fun E => μ.support.filter fun ω => P ω ∧ E ω, fun _ _ => mem_filter⟩
  -- Each of the four probabilities is a number of values of `Y`, times a sum over values of `X`.
  have count (A B : Ω → Prop) (hA : ∀ x y, P x → P y → X x = X y → A x → A y)
      (hB : ∀ x y, P x → P y → Y x = Y y → B x → B y) :
      (μ.pr fun ω => P ω ∧ A ω ∧ B ω) = ((on B).image Y).card * ∑ a ∈ (on A).image X, c a := by
    calc _ = ∑ v ∈ (on A).image X ×ˢ (on B).image Y, μ.ex fun ω => if P ω ∧ (X ω, Y ω) = v then 1 else 0 := by
          rw [← Law.ex_sum, Law.pr_eq]
          refine μ.ex_congr_support fun ω hω => ?_
          by_cases hP : P ω
          · simp only [hP, true_and, sum_ite_eq, mem_product, mem_image, mem_on]
            refine if_congr ⟨fun h => ⟨⟨ω, ⟨hω, hP, h.1⟩, rfl⟩, ω, ⟨hω, hP, h.2⟩, rfl⟩, ?_⟩ rfl rfl
            exact fun ⟨⟨x, hx, ex⟩, y, hy, ey⟩ => ⟨hA x ω hx.2.1 hP ex hx.2.2, hB y ω hy.2.1 hP ey hy.2.2⟩
          · simp [hP]
      _ = ∑ v ∈ (on A).image X ×ˢ (on B).image Y, c v.1 := by
          refine sum_congr rfl fun ⟨a, b⟩ h => ?_
          simp only [mem_product, mem_image, mem_on] at h
          obtain ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩ := h
          rw [← even x y hx.2.1 hy.2.1, ← Law.pr_eq]
          exact μ.pr_congr fun ω => by rw [Prod.mk.injEq]
      _ = _ := by simp only [sum_product, sum_const, nsmul_eq_mul, mul_sum]
  have onlyA := count A (fun _ => True) hA (by simp)
  have onlyB := count (fun _ => True) B (by simp) hB
  have neither := count (fun _ => True) (fun _ => True) (by simp) (by simp)
  simp only [and_true, true_and] at onlyA onlyB neither
  rw [IndepOn, count A B hA hB, onlyA, onlyB, neither]
  ring

end EvaluationWithoutOT
