import Superlinear.Oracles.Batches
import Superlinear.Oracles.Mixtures

/-! # What it means to remove an oracle (Section 19.1)

A program that guesses many bits magnifies errors exponentially. No cheap signed sum simulates a single call of the
oracle accurately enough for that. But many calls can be *pooled*: one signed sum simulates them all, with an error that
is exponentially small in their total price.

The paper takes an oracle circuit and removes its oracles from the top level down. We go from the bottom up, and keep
the invariant that calls of the oracle can be pooled (`Oracle.Removable`). This file shows that the property passes from
an oracle to all its programs. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {O : Oracle} {α β : Type} [Strings α] [Strings β] {F : α → β → ℝ} {H c scale : ℕ}

/-- A signed sum `Φ` of the given size does the calls `Λ` of `F` to `E` bits of accuracy. It is given an input and an
output `q l` for each call, and approximates the product of their weights. The error is a mixture, so it stays small in
whatever way the calls are connected. -/
def Simulates (F : α → β → ℝ) (Λ : Type) [Fintype Λ] (size E : ℕ) : Prop :=
  ∃ Φ : (Λ → α × β) → ℝ, IsSignedSum Φ size ∧ Mixture univ (fun q => Φ q - ∏ l, F (q l).1 (q l).2) (1 / 2 ^ E)

/-- Calls of `F` at the price `c` can be pooled. For every large `E`, calls with a total price of `H * E` are simulated
to `E` bits of accuracy by `scale * E` gates. So a unit of price costs `scale / H` gates, and each `H` units come with a
bit of accuracy. The paper has the same letter `H` in Lemma 19.2. -/
def Pooled (F : α → β → ℝ) (c H scale : ℕ) : Prop :=
  ∃ E₀, ∀ E ≥ E₀, ∀ (Λ : Type) [Fintype Λ], Fintype.card Λ * c ≤ H * E → Simulates F Λ (scale * E) E

/-- The oracle can be removed from its programs, with `scale / O.guessPrice` gates for each unit of their cost. -/
structure Oracle.Removable (O : Oracle) (scale : ℕ) : Prop where
  /-- The price of a guessed bit buys a bit of accuracy, which makes up for it. -/
  pooled : Pooled O.kernel O.price O.guessPrice scale
  /-- Guessed bits are not free. -/
  pos : 0 < O.guessPrice
  /-- A unit of cost is worth at least one gate. -/
  le : O.guessPrice ≤ scale

theorem Simulates.mono {Λ : Type} [Fintype Λ] {s s' E E' : ℕ} (h : Simulates F Λ s E) (size : s ≤ s')
    (accuracy : E' ≤ E) : Simulates F Λ s' E' :=
  h.imp fun _ h => ⟨h.1.mono size, h.2.finish (fun _ => rfl) (half_pow_le accuracy)⟩

/-- A factor can be moved from the price to the scale. -/
theorem Pooled.cheaper {k : ℕ} (h : Pooled F (k * c) H scale) (pos : 0 < k) : Pooled F c H (k * scale) := by
  obtain ⟨E₀, h⟩ := h
  refine ⟨E₀, fun E large Λ _ budget => ?_⟩
  have more : E ≤ k * E := Nat.le_mul_of_pos_left _ pos
  exact (h (k * E) (by omega) Λ (by linarith [Nat.mul_le_mul_left k budget])).mono (by linarith) more

/-- To simulate copies of an oracle circuit, simulate all their calls together. Each copy uses up as many bits of
accuracy as its norm exponent. -/
theorem OracleCircuit.simulates (P : OracleCircuit O F c) {Λ : Type} [Fintype Λ] {s E : ℕ}
    (calls : Simulates O.kernel (Λ × P.Call) s (E + P.exponent * Fintype.card Λ)) :
    Simulates F Λ (s + 2 * (Fintype.card Λ * c) + 2) E := by
  classical
  obtain ⟨Φ, cheap, error⟩ := calls
  obtain ⟨core, cheapCore, values⟩ := P.multilinear.prod Λ
  dsimp only at values
  -- By the norm bound, the circuits turn each product in a mixture into a product of kernels of bounded norm.
  have magnified {D : (Λ × P.Call → O.In × O.Out) → ℝ} {ε : ℝ} (mixture : Mixture univ D ε) :
      Mixture univ (fun p => ∑ q, core (p, q) * D q) (ε * 2 ^ (P.exponent * Fintype.card Λ)) := by
    induction mixture with
    | add _ _ le eq ih ih' =>
      exact ih.add ih' (by rw [← add_mul]; gcongr) fun p => by simp only [eq, mul_add, sum_add_distrib]
    | product a K unit small eq =>
      have bounded := Mixture.of_norms univ (fun _ : Λ => by positivity) fun l => P.norm_le _ fun i => unit (l, i)
      refine (bounded.smul small).finish (fun p => ?_) (by rw [prod_const, card_univ, pow_mul])
      rw [values K p, mul_sum]
      exact sum_congr rfl fun q _ => by rw [eq, mul_left_comm]
  -- Put `Φ` in place of the product over the calls.
  refine ⟨fun p => ∑ q, core (p, q) * Φ q, ?size, (magnified error).finish (fun p => ?value) ?accuracy⟩
  case size =>
    refine (cheapCore.mul (cheap.comp (Circ.snd Circ.id))).sum.mono ?_
    have short : len O.In + len O.Out ≤ O.price := by have := O.short; omega
    have small : P.size + 2 ≤ c := by have := P.size_le; omega
    lengths
    linarith [Nat.mul_le_mul_left (Fintype.card Λ * Fintype.card P.Call) short,
      Nat.mul_le_mul_left (Fintype.card Λ) small, Nat.mul_le_mul_left (Fintype.card Λ) P.calls_le]
  case value =>
    simp only [P.correct, mul_sub, sum_sub_distrib]
    rw [values (fun _ => O.kernel) p]
  case accuracy => rw [mul_comm, two_pow_mul_half_pow]

/-- **If calls of the oracle can be pooled, so can runs of any program**, with its cost as their price. -/
theorem Runs.pooled (h : Runs O 1 F c) (removable : O.Removable scale) : Pooled F c O.guessPrice (10 * scale) := by
  obtain ⟨P⟩ := h.single_circuit
  obtain ⟨E₀, pooled⟩ := removable.pooled
  refine ⟨E₀ + 1, fun E large Λ _ budget => ?_⟩
  -- The cost of the runs covers their guessed bits and their calls.
  have guesses : P.exponent * Fintype.card Λ ≤ 2 * E :=
    Nat.le_of_mul_le_mul_left (by linarith [Nat.mul_le_mul_left (Fintype.card Λ) P.exponent_le]) removable.pos
  have calls : Fintype.card (Λ × P.Call) * O.price ≤ O.guessPrice * (3 * E) := by
    lengths
    linarith [Nat.mul_le_mul_left (Fintype.card Λ) P.calls_le, Nat.zero_le (O.guessPrice * E)]
  -- So it is enough to pool the calls at three times the accuracy.
  have simulated := pooled (3 * E) (by omega) (Λ × P.Call) calls
  refine (P.simulates (E := E) (simulated.mono le_rfl (by omega))).mono ?_ le_rfl
  linarith [Nat.mul_le_mul_right E removable.le, Nat.mul_pos removable.pos (by omega : 0 < E)]

end Superlinear.Recursion
