import Superlinear.Oracles.Kernels

/-! # Errors that stay small inside any oracle circuit

We will replace all calls of an oracle circuit at once by one signed sum. Since answers are fed back into questions, it
is not enough for the error to have a small norm. It has to be a *mixture*: a combination, with small coefficients, of
products that have one kernel for each call. The norm bound of an oracle circuit applies to each of these products.

The paper has no name for this, because it does compaction inside a given oracle circuit. Its error in Step 4 of
Lemma 19.1 is a mixture. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {α β Λ R ι : Type} {S : Finset Λ} {a ε δ : ℝ}

/-- `D` is a function of a question and an answer `q l` for each call `l`. `Mixture S D ε` says that it is a combination
of products of kernels of norm at most 1, one for each call in `S`, and that the absolute values of the coefficients add
up to at most `ε`. We call `ε` the weight of the mixture. -/
inductive Mixture (S : Finset Λ) : ((Λ → α × β) → ℝ) → ℝ → Prop
  | product {D : (Λ → α × β) → ℝ} {ε : ℝ} (c : ℝ) (K : Λ → α → β → ℝ) : (∀ l, NormLE (K l) 1) → |c| ≤ ε →
    (∀ q, D q = c * ∏ l ∈ S, K l (q l).1 (q l).2) → Mixture S D ε
  | add {D D₁ D₂ : (Λ → α × β) → ℝ} {ε ε₁ ε₂ : ℝ} : Mixture S D₁ ε₁ → Mixture S D₂ ε₂ → ε₁ + ε₂ ≤ ε →
    (∀ q, D q = D₁ q + D₂ q) → Mixture S D ε

/-- The contents of the slots `R`, after the calls in `S` have been sent there. The slot `r` listens to the call
`source r`, if there is one. A slot that receives nothing holds `idle`. -/
def inSlots [DecidableEq Λ] (S : Finset Λ) (source : R → Option Λ) (idle : ι) (q : Λ → ι) (r : R) : ι :=
  (source r).elim idle fun l => if l ∈ S then q l else idle

/-- If each call in `S` arrives at exactly one slot, a product over the slots has a factor for each of these calls, and
a constant factor for each idle slot. -/
theorem prod_inSlots [DecidableEq Λ] [Fintype R] [DecidableEq R] {source : R → Option Λ} {slot : Λ → R}
    (placed : ∀ l ∈ S, ∀ r, source r = some l ↔ slot l = r) (f : R → ι → ℝ) (idle : ι) (q : Λ → ι) :
    ∏ r, f r (inSlots S source idle q r) = (∏ r ∈ (S.image slot)ᶜ, f r idle) * ∏ l ∈ S, f (slot l) (q l) := by
  have back (l : Λ) (hl : l ∈ S) : source (slot l) = some l := (placed l hl _).2 rfl
  rw [← prod_compl_mul_prod (S.image slot),
    prod_image fun l hl l' hl' same => Option.some.inj (by rw [← back l hl, ← back l' hl', same])]
  congr 1
  · refine prod_congr rfl fun r hr => congrArg _ ?_
    rcases h : source r with _ | l
    · rw [inSlots, h]; rfl
    · rw [inSlots, h]
      exact ite_eq_right fun hl => mem_compl.1 hr (mem_image.2 ⟨l, hl, (placed l hl r).1 h⟩)
  · exact prod_congr rfl fun l hl => by simp [inSlots, back l hl, hl]

namespace Mixture
variable {D D' : (Λ → α × β) → ℝ}

theorem zero (ε0 : 0 ≤ ε) (eq : ∀ q, D q = 0) : Mixture S D ε :=
  product 0 (fun _ _ _ => 0) (fun _ _ _ => by simp) (by simpa) (by simpa)

/-- An equal function, and a larger weight. -/
theorem finish (h : Mixture S D ε) (eq : ∀ q, D' q = D q) (le : ε ≤ δ) : Mixture S D' δ :=
  h.add (zero (D := fun _ => 0) le_rfl fun _ => rfl) (by simpa) (by simpa)

theorem smul (h : Mixture S D ε) {c : ℝ} (small : |c| ≤ a) : Mixture S (fun q => c * D q) (a * ε) := by
  induction h with
  | product c' K unit small' eq =>
    exact product (c * c') K unit
      ((abs_mul _ _).trans_le (mul_le_mul small small' (abs_nonneg _) ((abs_nonneg _).trans small)))
      fun q => by rw [eq, mul_assoc]
  | add _ _ le eq ih ih' =>
    exact ih.add ih' (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left le ((abs_nonneg _).trans small))
      fun q => by rw [eq, mul_add]

theorem sum [Fintype ι] {D : ι → (Λ → α × β) → ℝ} (h : ∀ i, Mixture S (D i) ε) :
    Mixture S (fun q => ∑ i, D i q) (Fintype.card ι * ε) := by
  classical
  rw [← card_univ]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => exact zero (by simp) (by simp)
  | insert i T hi ih =>
    exact (h i).add ih (by rw [card_insert_of_notMem hi]; push_cast; linarith) fun q => sum_insert hi

/-- A product of kernels is as small as the product of their norms. -/
theorem of_norms (S : Finset Λ) {K : Λ → α → β → ℝ} {c : Λ → ℝ} (pos : ∀ l, 0 < c l) (h : ∀ l, NormLE (K l) (c l)) :
    Mixture S (fun q => ∏ l ∈ S, K l (q l).1 (q l).2) (∏ l ∈ S, c l) := by
  refine product (∏ l ∈ S, c l) (fun l x y => (c l)⁻¹ * K l x y) (fun l => ?_)
    (abs_of_pos (prod_pos fun l _ => pos l)).le fun q => ?_
  · have inv := inv_pos.2 (pos l)
    exact ((h l).smul (fun _ _ => (abs_of_pos inv).le) inv.le).mono (inv_mul_cancel₀ (pos l).ne').le
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun l _ => (mul_inv_cancel_left₀ (pos l).ne' _).symm

/-- Mixtures on complementary sets of calls can be multiplied. -/
theorem mul [Fintype Λ] [DecidableEq Λ] (h : Mixture Sᶜ D ε) (h' : Mixture S D' δ) (δ0 : 0 ≤ δ) :
    Mixture univ (fun q => D q * D' q) (ε * δ) := by
  induction h with
  | add _ _ le eq ih ih' => exact ih.add ih' (by rw [← add_mul]; gcongr) fun q => by rw [eq, add_mul]
  | product c K unit small eq =>
    suffices Mixture univ (fun q => (∏ l ∈ Sᶜ, K l (q l).1 (q l).2) * D' q) δ from
      (this.smul small).finish (fun q => by rw [eq, mul_assoc]) le_rfl
    clear δ0
    induction h' with
    | add _ _ le eq ih ih' => exact ih.add ih' le fun q => by rw [eq, mul_add]
    | product c' K' unit' small' eq' =>
      refine product c' (fun l => if l ∈ S then K' l else K l)
        (fun l => by split_ifs; exacts [unit' l, unit l]) small' fun q => ?_
      rw [eq', mul_left_comm, ← prod_compl_mul_prod S]
      exact congrArg _ (congrArg₂ _ (prod_congr rfl fun l hl => by rw [ite_eq_right (mem_compl.1 hl)])
        (prod_congr rfl fun l hl => by rw [ite_eq_left hl]))

/-- A mixture on the slots becomes a mixture on the calls that are sent to them. The idle slots only contribute constant
factors of absolute value at most 1. -/
protected theorem inSlots [DecidableEq Λ] [Fintype R] {D : (R → α × β) → ℝ} (h : Mixture univ D ε)
    {source : R → Option Λ} {slot : Λ → R} (placed : ∀ l ∈ S, ∀ r, source r = some l ↔ slot l = r) (idle : α × β) :
    Mixture S (fun q => D (inSlots S source idle q)) ε := by
  classical
  induction h with
  | add _ _ le eq ih ih' => exact ih.add ih' le fun q => eq _
  | product c K unit small eq =>
    refine product (c * ∏ r ∈ (S.image slot)ᶜ, K r idle.1 idle.2) (fun l => K (slot l)) (fun l => unit _) ?_
      fun q => ?_
    · rw [abs_mul, abs_prod]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (prod_le_one₀ (fun _ _ => abs_nonneg _) fun r _ => (unit r).abs_le _ _)).trans small
    · rw [eq, prod_inSlots placed fun r (p : α × β) => K r p.1 p.2, mul_assoc]

end Mixture

end Superlinear.Recursion
