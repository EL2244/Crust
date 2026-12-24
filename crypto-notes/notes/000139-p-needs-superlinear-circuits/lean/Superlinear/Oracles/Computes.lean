import Superlinear.Oracles.Runs

/-! # Exact programs

Most tools of Section 17 compute a function exactly, perhaps only on inputs that keep a promise. For them we can forget
about kernels, and write programs forwards, one step at a time. A program starts with gates (`of_gates`) or with a tool
(`on`). Then `call` runs a tool on the input and the last result, and `map` applies gates to them. At the end, `finish`
checks that the result is the function that was wanted, and that the cost is within the budget.

The arguments called `circuit` are filled in by the tactic `gates`, which counts the gates. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {O : Oracle} {α β γ δ : Type} [Strings α] [Strings β] [Strings γ] [Strings δ] {N N' c c' s : ℕ}

/-- Some program of cost `c`, with the oracle `O` and in batches of `N`, has the single output `f x` on every input `x`
that keeps the promise `P`. -/
def ComputesOn (O : Oracle) (N : ℕ) (P : α → Prop) (f : α → β) (c : ℕ) : Prop :=
  ∃ F : α → β → ℝ, Runs O N F c ∧ ∀ x, P x → ∀ y, F x y = 𝟙[y = f x]

/-- Some program of cost `c` computes `f` on all inputs. -/
abbrev Computes (O : Oracle) (N : ℕ) (f : α → β) (c : ℕ) : Prop := ComputesOn O N (fun _ => True) f c

namespace ComputesOn
variable {P : α → Prop} {Q : γ → Prop} {f f' : α → β} {g : γ → δ}

/-- The last step in writing a program: it computes the right function and is cheap enough. -/
theorem finish (h : ComputesOn O N P f c) (eq : ∀ x, P x → f' x = f x) (le : c ≤ c') :
    ComputesOn O N P f' c' := by
  obtain ⟨F, runs, value⟩ := h
  exact ⟨F, runs.le le, fun x hx y => by rw [value x hx, eq x hx]⟩

theorem le (h : ComputesOn O N P f c) (le : c ≤ c') : ComputesOn O N P f c' := h.finish (fun _ _ => rfl) le

/-- A circuit is a program. -/
theorem of_gates (f : α → β) (circuit : HasCirc f s := by gates) : ComputesOn O N P f (s + 3 * len β + 2) :=
  ⟨_, .of_gates circuit, fun _ _ _ => rfl⟩

/-- Runs a tool on an argument that gates compute from the input. -/
theorem on (tool : ComputesOn O N Q g c) (P : α → Prop) (argument : α → γ)
    (valid : ∀ x, P x → Q (argument x) := by exact fun _ _ => by simp) (circuit : HasCirc argument s := by gates) :
    ComputesOn O N P (fun x => g (argument x)) (c + s) := by
  obtain ⟨F, runs, value⟩ := tool
  exact ⟨_, runs.pre argument circuit, fun x hx => value _ (valid x hx)⟩

/-- Runs a tool on an argument that gates compute from the input and the last result. -/
theorem call (h : ComputesOn O N P f c) (tool : ComputesOn O N Q g c') (argument : α × β → γ)
    (valid : ∀ x, P x → Q (argument (x, f x)) := by exact fun _ _ => by simp)
    (circuit : HasCirc argument s := by gates) :
    ComputesOn O N P (fun x => g (argument (x, f x))) (c + (c' + s)) := by
  have := @Fintype.ofFinite β (finite_strings β)
  obtain ⟨F, runs, value⟩ := h
  obtain ⟨G, runs', value'⟩ := tool
  refine ⟨_, runs.bind (runs'.pre argument circuit), fun x hx y => ?_⟩
  simp only [value x hx, sum_ind_eq, value' _ (valid x hx)]

/-- Applies gates to the input and the last result. -/
theorem map (h : ComputesOn O N P f c) (φ : α × β → γ) (circuit : HasCirc φ s := by gates) :
    ComputesOn O N P (fun x => φ (x, f x)) (c + (s + 3 * len γ + 2)) :=
  h.call (of_gates (P := fun _ => True) φ circuit) (fun p => p) (fun _ _ => trivial) Circ.id

/-- Two programs on the same input. -/
theorem pair {g : α → γ} (hf : ComputesOn O N P f c) (hg : ComputesOn O N P g c') :
    ComputesOn O N P (fun x => (f x, g x)) (c + c' + 3 * (len β + len γ) + 2) := by
  obtain ⟨F, runs, value⟩ := hf
  obtain ⟨G, runs', value'⟩ := hg
  exact ⟨_, runs.pair runs', fun x hx y => by rw [value x hx, value' x hx, ← ind_and, Prod.ext_iff]⟩

/-- The same program for each entry of an array. These copies count towards the batch, so fewer arrays are needed. -/
theorem batch (h : ComputesOn O N P f c) (Λ : Type) [Fintype Λ] [Nonempty Λ] (batch : N ∣ N' * Fintype.card Λ) :
    ComputesOn O N' (fun x : Λ → α => ∀ l, P (x l)) (fun x l => f (x l)) (Fintype.card Λ * c) := by
  obtain ⟨F, runs, value⟩ := h
  exact ⟨_, runs.each Λ batch, fun x hx y => by simp only [tensor, value _ (hx _), prod_ind, funext_iff]⟩

/-- The same program for each entry of an array, with the batch unchanged. -/
theorem each (h : ComputesOn O N P f c) (Λ : Type) [Fintype Λ] [Nonempty Λ] :
    ComputesOn O N (fun x : Λ → α => ∀ l, P (x l)) (fun x l => f (x l)) (Fintype.card Λ * c) :=
  h.batch Λ (dvd_mul_right _ _)

end ComputesOn

end Superlinear.Recursion
