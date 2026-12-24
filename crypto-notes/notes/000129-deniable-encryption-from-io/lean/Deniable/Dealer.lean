import Deniable.Dealer.Hybrids

/-!
# Explainable sampling (Section 5.3)

A *dealer* is an obfuscated program that turns a party's randomness into a sample of `S`, on coins that the party does not see.
A second program works backwards, from any sample to randomness that explains it. The construction, in the folder `Dealer`, is
that of Sahai and Waters. The rest of the development uses only the structure below and the last theorem of this file.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography

variable {V O : ℕ → Type} [∀ n, Coded (V n)] [∀ n, Coded (O n)]

/-- The three algorithms of Lemma 5.3. Real randomness and the dealer's output look like a true sample and its explanation. -/
structure Dealer (S : ∀ n, V n → Law (O n)) (crs coins : Length) where
  setup : Sampler fun n => Str (crs n)
  sample : Algorithm (fun n => Str (crs n) × V n × Str (coins n)) O
  explain : Randomized (fun n => Str (crs n) × V n × O n) fun n => Str (coins n)
  explainable : ∀ v : ∀ n, V n,
    (fun n => do
      let crs ← setup n
      let ρ ← unif (Str (coins n))
      pure (crs, ρ, sample (crs, v n, ρ))) ≋
    (fun n => do
      let crs ← setup n
      let o ← S n (v n)
      let ρ ← explain (crs, v n, o)
      pure (crs, ρ, o))

/-- The construction, for an algorithm whose inputs and outputs are written as strings. -/
theorem Explain.exists_dealer (h : Assumptions) (S : ∀ n, V n → Law (O n)) (P : Shape)
    (input : Algorithm V fun n => Str (P.input n)) (write : Algorithm O fun n => Str (P.output n))
    (read : Algorithm (fun n => Str (P.output n)) O) (eq : ∀ n v, S n v = law fun r => read (P.S (input v, r)))
    (write_read : ∀ n (x : Str (P.input n) × _), write (read (P.S x)) = P.S x) :
    ∃ crs coins, Nonempty (Dealer S crs coins) := by
  obtain ⟨x, z, setup, X, Z, explainable⟩ := exists_explainable h P
  obtain ⟨a, ⟨crs⟩⟩ := writable (X := fun n => Str (x n) × Str (z n)) fun _ => 0
  obtain ⟨b, coins, uniform⟩ := exists_coding_unif P.Randomness
  refine ⟨a, b, ⟨⟨fun n => (setup n).map fun c => crs.write c, by polytime⟩,
    ⟨fun (c, v, ρ) => read (Z ((crs.read c).2, input v, coins.read ρ)), by simp only; ptime⟩,
    ⟨fun (c, v, o) => law fun ω => coins.write (X ((crs.read c).1, input v, write o, ω)), by simp only; ptime⟩, fun v => ?_⟩⟩
  refine (explainable fun n => input (v n)).reduce (fun n p => pure (crs.write p.1, coins.write p.2.1, read p.2.2)) (by advice) ?_ ?_
  · reorder [← uniform, Coding.read_write]
  · reorder [eq, write_read, Coding.read_write]

/-- **Lemma 5.3.** Every probabilistic polynomial-time algorithm has a dealer. -/
theorem Assumptions.dealer (h : Assumptions) (S : ∀ n, V n → Law (O n)) (input : Writable V)
    (time : PSample (ext enc V) fun p => S p.1 p.2 := by polytime) (codes : Recognized enc O := by polytime) :
    ∃ crs coins, Nonempty (Dealer S crs coins) := by
  obtain ⟨v, ⟨input⟩⟩ := input
  obtain ⟨a, ⟨coins⟩⟩ := exists_coins time input.bounded
  obtain ⟨b, hb, le⟩ := coins.run.time.size.exists_forall_le (input.bounded.prod (by ptime))
  obtain ⟨output, write, read, read_write⟩ := exists_write_read (P := fun n (o : O n) => ∃ x, coins.run x = o)
    ⟨b, hb, fun n _ ⟨x, eq⟩ => eq ▸ le ⟨n, x⟩⟩ (fun n => coins.run (input.read 0, 0)) (by ptime) codes
  have read_write (n) (x : V n × _) : read (write (coins.run x)) = coins.run x := read_write n _ ⟨x, rfl⟩
  refine Explain.exists_dealer h S ⟨v, output, a, ⟨fun n => v n + output n + a n + 3 * n, by ptime⟩, fun _ => rfl,
    ⟨fun p => write (coins.run (input.read p.1, p.2)), by ptime⟩⟩ input.write write read (fun n v => ?_) fun n x => ?_
  · simpa only [read_write, Coding.read_write] using coins.eq n v
  · simp only [read_write]

end Deniable
