import Superlinear.Halving.Steps
import Superlinear.Sums.Counters
import Superlinear.Networks.Normalization

/-! # It is enough to treat tensors with values 0, 1 and -1 (Lemma 10.9)

Degree reduction is approximate, and the huge values that the saving steps give the tensors would magnify its error.
So first every node guesses the position of a binary digit, and keeps only this digit of its value. The guesses are a
few auxiliary bits, and their sum is an exponent that only moves the scale. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-- Let the tensors have fewer than `2 ^ b` binary digits. If the network of their single digits is easy, then so is
the network itself. -/
theorem Network.easy_of_digits {t : Budget} {k n b height g : ℕ} {Δ : Type} [Bits Δ] {A : Translations (Word k) Δ}
    {N : Network (Word k) Δ} (few : Fintype.card N.Node ≤ n) (values : ∀ u δ z, HasHeight height (N.tensor u δ z))
    (short : height < 2 ^ b) (affords : t.Affords k n) (counters : t.unit * 2 ^ b ≤ 2 ^ t.w)
    (easy : Easy t (A.withArray _) g (fun _ => True) ((N.digits b).contraction (A.withArray _))) :
    Easy t A (g + 16 * b + 60) (fun _ => True) (N.contraction A) := by
  have nodes : Fintype.card N.Node * 2 ^ k ≤ t.unit := (Nat.mul_le_mul_right _ few).trans affords.nodes
  have guesses := Nat.mul_le_mul_left b nodes
  -- Each site adds up the guesses of its nodes, and the total over all sites fits into a counter.
  have adder : HasCirc (fun x : Δ × (Word k → N.Node → Word b) => bin (2 * t.w) (∑ u, num (x.2 0 u))) _ :=
    Circ.bin_sum_num (Circ.entry (Circ.snd Circ.id) 0)
  have fits (ζ : Word k → N.Node → Word b) : ∑ a, ∑ u, num (ζ a u) < 2 ^ (2 * t.w) :=
    calc _ ≤ ∑ _a : Word k, ∑ _u : N.Node, 2 ^ b := sum_le_sum fun _ _ => sum_le_sum fun _ _ => (num_lt _).le
      _ = Fintype.card N.Node * 2 ^ k * 2 ^ b := by simp only [sum_const, card_univ, card_word, smul_eq_mul]; ring
      _ ≤ 2 ^ t.w := (Nat.mul_le_mul_right _ nodes).trans counters
      _ < _ := Nat.pow_lt_pow_right (by omega) (by have := t.w_pos; omega)
  -- Multiply by 2 to the power of this total,
  have scaled := easy.mul_two_pow (g' := 15 * b) affords.sites adder
    (by
      have := Nat.mul_le_mul_left b (Easy.counter_costs affords.sites).2.1
      rw [card_word] at this ⊢
      linarith)
    (fun x => fits fun a => ((A.withArray _).act a x).2 0)
    ((N.digits b).contraction_integer _ fun _ _ _ => hasHeight_signedDigit _ _)
  -- and sum over the guesses.
  refine (scaled.sum (g' := b) (by lengths; linarith)).weaken (by omega) fun δ _ => ⟨fun _ => trivial, ?_⟩
  simpa only [prod_act, arrays_act, zero_add] using N.contraction_digits A values short δ

end Superlinear
