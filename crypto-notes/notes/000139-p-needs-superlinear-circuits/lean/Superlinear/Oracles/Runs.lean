import Superlinear.Oracles.Fourier

/-! # Programs with an oracle (Sections 17.1 and 17.4)

A recursive call is represented by an oracle. The paper builds its oracle circuits by the rules of Lemma 17.2, and calls
a kernel *derivable* if the rules (a) to (f) build it. Here the rules, including (g), are the definition of a *program*:
`Runs O N F c` says that they build the kernel `F` from the oracle `O` at the cost `c`. `Batches.lean` shows that
programs give oracle circuits.

Three things make the bookkeeping lighter than in the paper.

* **One cost.** The paper has three parameters: circuit size, oracle size and norm exponent. We add them up. A gate
  costs 1, and a call and a unit of the norm exponent have prices. The norm exponent mostly counts guessed bits.
* **One oracle.** The paper has an oracle for each level. Ours answers a question at all levels at once
  (`Oracle.extend`), so programs need not know about levels.
* **Batches are implicit.** A predictor may become cheap only for a huge number of arrays, so an oracle handles a whole
  batch. We still write a program for one array. Its cost is promised only if a multiple of `N` copies run side by side.

| Rule of Lemma 17.2 | Here |
|-|-|
| (a) no oracle gates | `Runs.of_signedSum`, `Runs.of_gates` |
| (b) substitution | `Runs.substitute`, `Runs.pre` |
| (c) composition | `Runs.bind` |
| (d) product | `Runs.pair`, `Runs.each` |
| (e) multiplication by a signed sum | `Runs.of_bounded` and `Runs.mul` |
| (f) sum and average | `Runs.guess`, `Runs.average` |
| (g) Fourier transforms | `Runs.fourier` |
| (h) permuting | `Runs.oracle`, and `Permutes.of_words` in `Levels/Transfer.lean` for longer words | -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset

/-- A kernel that programs may call, together with the prices in which their cost is measured. -/
structure Oracle : Type 1 where
  /-- The questions. -/
  In : Type
  /-- The answers. -/
  Out : Type
  [input : Strings In]
  [output : Strings Out]
  [inputs : Fintype In]
  [outputs : Fintype Out]
  /-- The weight of an answer to a question. -/
  kernel : In → Out → ℝ
  /-- The cost of one call. -/
  price : ℕ
  /-- The cost of a guessed bit, that is, of a factor 2 in the norm of a program. Such a factor doubles the error that
  is made in removing the oracle, and has to be made up for by one more bit of accuracy. -/
  guessPrice : ℕ
  /-- The oracle magnifies no error. This holds for every partial function. -/
  norm : NormLE kernel 1
  /-- There is a *trivial pair*: a question and an answer that can be given to a call that is not needed. -/
  accepts : ∃ x y, kernel x y = 1
  /-- The price of a call covers a few gates for each bit of its question and answer. -/
  short : 3 * (len In + len Out) + 2 ≤ price

attribute [instance] Oracle.input Oracle.output Oracle.inputs Oracle.outputs

/-- The oracle that does nothing. The recursion starts with it. -/
def Oracle.none (guessPrice : ℕ) : Oracle where
  In := Unit
  Out := Unit
  kernel _ _ := 1
  price := 2
  guessPrice := guessPrice
  norm := .of_sum fun _ => by simp
  accepts := ⟨(), (), rfl⟩
  short := by simp

/-- `Runs O N F c`: in batches of `N`, the kernel `F` can be built with the oracle `O` at the cost `c` for each copy. -/
inductive Runs (O : Oracle) : ℕ → ∀ {α β : Type} [Strings α] [Strings β], (α → β → ℝ) → ℕ → Prop
  /-- One call. -/
  | oracle : Runs O 1 O.kernel O.price
  /-- A signed sum of size `s` and norm `2 ^ M`. It also pays in advance for a later sum over its output. -/
  | signedSum {α β : Type} [Strings α] [Strings β] {F : α → β → ℝ} {s M : ℕ} :
    IsSignedSum (fun p : α × β => F p.1 p.2) s → NormLE F (2 ^ M) → Runs O 1 F (s + len β + 2 + O.guessPrice * M)
  /-- Gates prepare the input, and the output is rewired. -/
  | substitute {α β α' β' : Type} [Strings α] [Strings β] [Strings α'] [Strings β'] {F : α → β → ℝ}
    {f : α' → α} {g : β' → β} {N c s : ℕ} :
    Runs O N F c → HasCirc f s → HasCirc g 0 → Function.Injective g → Runs O N (fun x y => F (f x) (g y)) (c + s)
  /-- One program after another. The second reads the input and the output of the first. -/
  | bind {α β γ : Type} [Strings α] [Strings β] [Strings γ] [Fintype β] {F : α → β → ℝ} {H : α × β → γ → ℝ}
    {N c c' : ℕ} :
    Runs O N F c → Runs O N H c' → Runs O N (fun x z => ∑ y, F x y * H (x, y) z) (c + c')
  /-- The squared Fourier coefficients of a program without output. Nothing is paid for guessing the output `y`. -/
  | fourier {α β : Type} [Strings α] [Strings β] [Fintype β] {Φ : α × β → Unit → ℝ} {N c : ℕ} :
    Runs O N Φ c → Runs O N (fun x y => coefficient (fun z => Φ (x, z) ()) y ^ 2) (2 * c + 7 * len β + 4)
  /-- Copies side by side count towards the batch. -/
  | together {α β : Type} [Strings α] [Strings β] {F : α → β → ℝ} {N c : ℕ} (Λ : Type) [Fintype Λ] [Nonempty Λ] :
    Runs O (N * Fintype.card Λ) F c → Runs O N (tensor Λ F) (Fintype.card Λ * c)
  /-- Conversely, a program for many copies is a program for one copy in larger batches. -/
  | apart {α β : Type} [Strings α] [Strings β] {F : α → β → ℝ} {N c : ℕ} (Λ : Type) [Fintype Λ] :
    Runs O N (tensor Λ F) (Fintype.card Λ * c) → Runs O (N * Fintype.card Λ) F c
  /-- A larger batch, or a larger cost. -/
  | mono {α β : Type} [Strings α] [Strings β] {F : α → β → ℝ} {N N' c c' : ℕ} :
    Runs O N F c → N ∣ N' → c ≤ c' → Runs O N' F c'

theorem finite_strings (α : Type) [Strings α] : Finite α := Finite.of_injective _ (Faithful.inj (α := α))

/-! ## Derived rules -/

namespace Runs
variable {O : Oracle} {α β γ : Type} [Strings α] [Strings β] [Strings γ] {F G : α → β → ℝ} {N N' c c' s M : ℕ}

/-- The last step in writing a program: it has the right values and is cheap enough. -/
theorem finish (h : Runs O N F c) (eq : ∀ x y, G x y = F x y) (le : c ≤ c') : Runs O N G c' := by
  obtain rfl : G = F := funext fun x => funext (eq x)
  exact h.mono dvd_rfl le

theorem le (h : Runs O N F c) (le : c ≤ c') : Runs O N F c' := h.mono dvd_rfl le

/-- Gates prepare the input. -/
theorem pre (h : Runs O N F c) (f : γ → α) (circuit : HasCirc f s := by gates) :
    Runs O N (fun x => F (f x)) (c + s) :=
  h.substitute circuit Circ.id Function.injective_id

/-- One copy for each element of `Λ`, if all copies together fill whole batches. -/
theorem each (h : Runs O N F c) (Λ : Type) [Fintype Λ] [Nonempty Λ] (batch : N ∣ N' * Fintype.card Λ) :
    Runs O N' (tensor Λ F) (Fintype.card Λ * c) := (h.mono batch le_rfl).together Λ

/-- A signed sum calls no oracle, so it runs in batches of any size. -/
theorem of_signedSum (h : IsSignedSum (fun p : α × β => F p.1 p.2) s) (norm : NormLE F (2 ^ M)) :
    Runs O N F (s + len β + 2 + O.guessPrice * M) := (signedSum h norm).mono (one_dvd _) le_rfl

/-- A circuit is a program: compute the value, and compare it with the output. -/
theorem of_gates {f : α → β} (h : HasCirc f s) : Runs O N (fun x y => 𝟙[y = f x]) (s + 3 * len β + 2) :=
  (of_signedSum (s := s + 2 * len β) (M := 0) (.test (by gates))
    ((NormLE.of_unique fun _ _ _ h h' => h.trans h'.symm).mono (by simp))).le (by omega)

/-- A signed sum of absolute value at most `2 ^ M` is a program without output. -/
theorem of_bounded {w : α → ℝ} (h : IsSignedSum w s) (bounded : ∀ x, |w x| ≤ 2 ^ M) :
    Runs O N (fun x (_ : Unit) => w x) (s + 2 + O.guessPrice * M) :=
  (of_signedSum (h.comp (Circ.fst Circ.id)) (.of_sum fun x => by simpa using bounded x)).le (by simp)

/-- Multiplying by a program without output. -/
theorem mul {w : α → ℝ} (hw : Runs O N (fun x (_ : Unit) => w x) c) (h : Runs O N F c') :
    Runs O N (fun x y => w x * F x y) (c + c') :=
  (hw.bind (h.pre fun p : α × Unit => p.1)).finish (fun x y => by simp) le_rfl

/-- Guessing a string `g`, with a bounded weight `w`. Each bit of `g` may double the norm. -/
theorem guess [Fintype γ] {w : α × γ → ℝ} {H : α × γ → β → ℝ} (h : Runs O N H c) (hw : IsSignedSum w s)
    (bounded : ∀ p, |w p| ≤ 1) :
    Runs O N (fun x y => ∑ g, w (x, g) * H (x, g) y) (s + len γ + 2 + O.guessPrice * len γ + c) :=
  (of_signedSum (F := fun x g => w (x, g)) hw
    (.of_sum fun x => (sum_le_sum fun g _ => bounded (x, g)).trans (by simp [card_strings]))).bind h

/-- Drawing coins. Unlike guessed bits they leave the norm as it is, so they cost only a few gates each. -/
theorem average [Fintype γ] {H : α × γ → β → ℝ} (h : Runs O N H c) :
    Runs O N (fun x y => (unif γ).ex fun r => H (x, r) y) (8 * len γ + 2 + c) := by
  have coins : Runs O N (fun (_ : α) (_ : γ) => ((1 : ℕ) : ℝ) / 2 ^ len γ) _ :=
    of_signedSum (M := 0) (.const (k := len γ) Nat.one_le_two_pow le_rfl) (.of_sum fun x => by simp [card_strings])
  refine (coins.bind h).finish (fun x y => ?_) (by omega)
  rw [ex_unif, card_strings, ← mul_sum]
  push_cast
  ring

/-- Two programs on the same input. -/
theorem pair {H : α → γ → ℝ} (hF : Runs O N F c) (hH : Runs O N H c') :
    Runs O N (fun x (y : β × γ) => F x y.1 * H x y.2) (c + c' + 3 * (len β + len γ) + 2) := by
  have := @Fintype.ofFinite β (finite_strings β)
  have := @Fintype.ofFinite γ (finite_strings γ)
  have both : HasCirc (fun p : (α × β) × γ => (p.1.2, p.2)) 0 := by gates
  refine (hF.bind ((hH.pre fun p : α × β => p.1).bind (of_gates both))).finish (fun x y => ?_) (by lengths; omega)
  rw [← sum_ind_eq' y fun y => F x y.1 * H x y.2, Fintype.sum_prod_type]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Programs carry over to another oracle `O'` that answers the old questions, in batches of `n`, at twice the price. -/
theorem change_oracle {O' : Oracle} {n : ℕ} (includes : Runs O' n O.kernel (2 * O.price))
    (same : O'.guessPrice = O.guessPrice) (h : Runs O N F c) : Runs O' (n * N) F (2 * c) := by
  induction h with
  | oracle => rwa [mul_one]
  | signedSum h norm => exact (of_signedSum h norm).le (by rw [same]; omega)
  | substitute _ hf hg injective ih => exact (ih.substitute hf hg injective).le (by omega)
  | bind _ _ ih ih' => exact (ih.bind ih').le (by omega)
  | fourier _ ih => exact ih.fourier.le (by omega)
  | together Λ _ ih => exact (ih.each Λ (by rw [mul_assoc])).le (le_of_eq (by ring))
  | apart Λ _ ih => rw [← mul_assoc]; exact apart Λ (ih.le (le_of_eq (by ring)))
  | mono _ batch le ih => exact ih.mono (Nat.mul_dvd_mul_left n batch) (by omega)

end Runs

end Superlinear.Recursion
