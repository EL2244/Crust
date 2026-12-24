import Shared.Probability.Basic

/-!
# Notation for finite probability

`𝐄 x : α, φ x` and `Pr[x : α | p x]` are the expectation and the probability over a uniform `x`. With `x ∼ μ` in place
of `x : α`, the variable is drawn from the law `μ`. The indicator of a proposition is `𝟙[p]`.
-/

noncomputable section
namespace FunctionInversion
open Finset

scoped macro "𝐄 " x:ident " : " α:term ", " φ:term:67 : term => `(Law.ex (unif $α) fun $x => $φ)
scoped macro "𝐄 " x:ident " ∼ " μ:term ", " φ:term:67 : term => `(Law.ex $μ fun $x => $φ)
scoped macro "Pr[" x:ident " : " α:term " | " p:term "]" : term => `(Law.pr (unif $α) fun $x => $p)
scoped macro "Pr[" x:ident " ∼ " μ:term " | " p:term "]" : term => `(Law.pr $μ fun $x => $p)

variable {α β : Type}

/-! ## Indicators -/

open Classical in
/-- The indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

@[inherit_doc] scoped notation "𝟙[" p "]" => ind p

section
variable {p q r : Prop}

theorem ind_pos (h : p) : 𝟙[p] = 1 := by simp [ind, h]
theorem ind_neg (h : ¬p) : 𝟙[p] = 0 := by simp [ind, h]
@[simp] theorem ind_true : 𝟙[True] = 1 := ind_pos trivial
@[simp] theorem ind_false : 𝟙[False] = 0 := ind_neg id
theorem ind_eq_ite (p : Prop) [Decidable p] : 𝟙[p] = if p then 1 else 0 := by by_cases h : p <;> simp [h]
theorem ind_nonneg (p : Prop) : 0 ≤ 𝟙[p] := by by_cases h : p <;> simp [h]
theorem ind_not (p : Prop) : 𝟙[¬p] = 1 - 𝟙[p] := by by_cases h : p <;> simp [h]
theorem ind_and (p q : Prop) : 𝟙[p ∧ q] = 𝟙[p] * 𝟙[q] := by by_cases h : p <;> simp [h]

theorem ind_mul_le {a c : ℝ} (nonneg : 0 ≤ c) (h : p → a ≤ c) : 𝟙[p] * a ≤ c := by
  by_cases hp : p <;> simp [hp, h, nonneg]

theorem ind_le {c : ℝ} (nonneg : 0 ≤ c) (h : p → 1 ≤ c) : 𝟙[p] ≤ c := by
  simpa only [mul_one] using ind_mul_le nonneg h

theorem ind_mono (h : p → q) : 𝟙[p] ≤ 𝟙[q] := ind_le (ind_nonneg q) fun hp => (ind_pos (h hp)).ge

theorem ind_le_add (h : r → p ∨ q) : 𝟙[r] ≤ 𝟙[p] + 𝟙[q] :=
  (ind_mono h).trans (by by_cases hp : p <;> simp [hp, ind_nonneg])

end

positivity_lemma ind_nonneg

theorem ex_ind (μ : Law α) (p : α → Prop) : 𝐄 a ∼ μ, 𝟙[p a] = μ.pr p := rfl

theorem sum_ind (s : Finset α) (p : α → Prop) [DecidablePred p] : ∑ a ∈ s, 𝟙[p a] = #(s.filter p) := by
  simp only [ind_eq_ite, sum_boole]

theorem sum_ind_mul [Fintype α] (s : Finset α) (φ : α → ℝ) : ∑ a, 𝟙[a ∈ s] * φ a = ∑ a ∈ s, φ a := by
  classical
  simp [ind_eq_ite]

theorem sum_ind_mem [Fintype α] (s : Finset α) : ∑ a, 𝟙[a ∈ s] = #s := by
  simpa using sum_ind_mul s fun _ => 1

/-- The expected size of a random set. -/
theorem sum_pr_mem [Fintype β] (μ : Law α) (S : α → Finset β) : ∑ z, Pr[a ∼ μ | z ∈ S a] = 𝐄 a ∼ μ, (#(S a) : ℝ) := by
  simp only [← ex_ind, ← Law.ex_sum, sum_ind_mem]

theorem sum_le_mul {s : Finset α} {φ : α → ℝ} {n c : ℝ} (card : #s ≤ n) (nonneg : 0 ≤ c) (h : ∀ a ∈ s, φ a ≤ c) :
    ∑ a ∈ s, φ a ≤ n * c := by
  grw [sum_le_card_nsmul s φ c h, nsmul_eq_mul, card]

/-! ## Changing the coins -/

/-- An involution preserves the uniform law. -/
theorem ex_involution [Finite α] [Nonempty α] (e : α → α) (h : Function.Involutive e) (φ : α → ℝ) :
    𝐄 a : α, φ (e a) = 𝐄 a : α, φ a :=
  ex_unif_equiv h.toPerm φ

/-- A uniform function stays uniform when one value is drawn again. -/
theorem ex_update [Finite α] [DecidableEq α] [Finite β] [Nonempty β] (x : α) (φ : (α → β) → ℝ) :
    𝐄 g : α → β, 𝐄 y : β, φ (Function.update g x y) = 𝐄 g : α → β, φ g := by
  rw [unif_fun]
  exact (Law.ex_pi_update _ x φ).symm

/-! ## Processes -/

/-- The list of the first `n` outcomes of a process, latest first. After the outcomes `l`, the next is drawn from
`next l`. -/
def process (next : List α → Law α) : ℕ → Law (List α)
  | 0 => .pure []
  | n + 1 => (process next n).bind fun l => (next l).map (· :: l)

/-- A list of `n` independent samples. -/
abbrev samples (μ : Law α) (n : ℕ) : Law (List α) := process (fun _ => μ) n

variable {next : List α → Law α}

@[simp] theorem ex_process_zero (φ : List α → ℝ) : (process next 0).ex φ = φ [] := rfl

theorem ex_process_succ (n : ℕ) (φ : List α → ℝ) :
    (process next (n + 1)).ex φ = 𝐄 l ∼ process next n, 𝐄 a ∼ next l, φ (a :: l) := rfl

theorem length_of_mem_process {n : ℕ} {l : List α} (h : l ∈ (process next n).support) : l.length = n := by
  induction n generalizing l with
  | zero => simpa [process] using h
  | succ n ih =>
    simp only [process, Law.mem_support_bind, Law.mem_support_map] at h
    obtain ⟨l, hl, a, -, rfl⟩ := h
    rw [List.length_cons, ih hl]

/-- Linearity of expectation along a process. -/
theorem ex_process_sum (φ : α → ℝ) (n : ℕ) :
    𝐄 l ∼ process next n, (l.map φ).sum = ∑ i ∈ range n, 𝐄 l ∼ process next i, (next l).ex φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ex_process_succ, List.map_cons, List.sum_cons, Law.ex_add, Law.ex_const]
    rw [sum_range_succ, ← ih, add_comm]

theorem ex_samples_sum (μ : Law α) (φ : α → ℝ) (n : ℕ) : 𝐄 l ∼ samples μ n, (l.map φ).sum = n * μ.ex φ := by
  simp [ex_process_sum]

end FunctionInversion
