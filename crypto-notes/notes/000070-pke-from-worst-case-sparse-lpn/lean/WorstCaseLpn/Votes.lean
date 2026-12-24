import WorstCaseLpn.Votes.Lines
import WorstCaseLpn.Votes.Parameters

/-! # Nearly unanimous votes (Sections 6 and 8.2)

A branching program can be evaluated by sums and nearly unanimous votes, once its seed has been encoded as a polynomial.

* `Votes/Gates`: how votes are counted, and how they make up a circuit.
* `Votes/Branching`: sums, and multiplications by single bits, run any branching program.
* `Votes/Extension`: the bits of the seed are values of a polynomial of low degree.
* `Votes/Lines`: votes along lines multiply by such a value.

In the paper, the public string determines the programs, and so the wiring. Here the programs are fixed, and they read the public
string like the seed, one bit at a time. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter Votes

/-- **An AND gate (Section 2.2).** Of the four voters `0`, `p`, `q` and `p + q + 1`, only one dissents from `p q`. This is the
idea on a small scale. The rest of the proof does not use it, since four copies do not remove enough noise. -/
theorem and_by_four_voters {X W : Type} [Bits X] (p q : X × W → F2) : Yields (Fin 4) 2 {p, q, 1} 1 {p * q} := by
  have table : ∀ a b : F2, Finset.card {t | 1 * ![0, a, b, a + b + 1] t ≠ a * b} < 2 := by decide
  have known := Submodule.subset_span (R := F2) (s := {p, q, 1})
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at known
  obtain ⟨has_p, has_q, has_one⟩ := known
  refine (Yields.sums (n := 0) subset_rfl).trans (n := 1) <|
    .vote (fun _ => 1) (fun t x => ![0, p x, q x, p x + q x + 1] t) (.const 1) (fun t => ?_) fun x => table (p x) (q x)
  fin_cases t
  exacts [Submodule.zero_mem _, has_p, has_q, Submodule.add_mem _ (Submodule.add_mem _ has_p has_q) has_one]

/-- **Lemma 6.2.** Over a field with `Q ≥ r` elements, and for seeds of up to `r ^ ℓ` bits, each state at each step of a
program takes `ℓ * Q ^ (ℓ + 2 r - 1)` votes. (The paper has `Q ≥ 2 r`, so that a gate's value is the majority of its voters.) -/
theorem compiles (K : Type) [Field K] [Fintype K] {r ℓ n : ℕ} (degree : 0 < r) (dimension : 0 < ℓ) (side : r ≤ Fintype.card K)
    (room : n ≤ r ^ ℓ) : Compiles ((Fin ℓ → K) × K) K r n (ℓ * Fintype.card K ^ (ℓ + 2 * r - 1)) := by
  classical
  obtain ⟨position, extend⟩ := exists_extension side room
  choose P low values using fun w : Str n => extend fun p => if w p = 1 then 1 else 0
  have read (w : Str n) (p : Fin n) : (if P w (position p) = 1 then 1 else 0) = w p := by
    rcases F2.eq_zero_or_one (w p) with bit | bit <;> simp [values, bit]
  refine compiles_of_seed_bits (encode := fun w => encoding (P w)) degree (card_inputs_le K degree dimension)
    (fun w => ⟨(0, P w 0), ite_eq_left rfl⟩) fun X _ p => ?_
  simpa only [read] using (costs_value (X := X) degree low (position p)).comp fun α => if α = 1 then (1 : F2) else 0

theorem Compiles.mono {I K : Type} [Fintype I] [Fintype K] {r n cost cost' : ℕ} (h : Compiles I K r n cost)
    (more : cost ≤ cost') : Compiles I K r n cost' :=
  let ⟨encode, nonzero, compile⟩ := h
  ⟨encode, nonzero, fun X _ m size B Z programs enough =>
    compile X m size B Z programs ((Nat.mul_le_mul_left _ more).trans enough)⟩

/-- **The choice of the code (Section 8.2).** For seeds of `T ^ a` bits, the encoding and the cost of a step are at most a fixed
power of `T`. The number `r` tends to infinity, and yet there are far more than `r ^ 2 * log T` voters. -/
theorem exists_code (a : ℕ) : ∃ c, ∀ D : ℕ, ∀ᶠ T : ℕ in atTop, ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (r : ℕ),
    Compiles I K r (T ^ a) (T ^ c) ∧ Fintype.card I ≤ T ^ c ∧ Fintype.card K ≤ T ^ c ∧
      D ≤ r ∧ D * r ^ 2 * Real.log T ≤ Fintype.card K := by
  refine ⟨7 * a + 19, fun D => ?_⟩
  filter_upwards [exists_degree (4 * D + 2)] with T ⟨r, large, small, log⟩
  obtain ⟨K, _, _, side, field, many⟩ := exists_field large log
  obtain ⟨ℓ, dimension, room, cheap⟩ := exists_dimension (by omega) small field a
  have degree : 0 < r := by omega
  have inputs := (card_inputs_le K degree dimension).trans cheap
  exact ⟨_, K, inferInstance, inferInstance, r, (compiles K degree dimension side room).mono cheap, inputs,
    (Fintype.card_le_of_surjective _ Prod.snd_surjective).trans inputs, by omega, many⟩

end WorstCaseLpn
