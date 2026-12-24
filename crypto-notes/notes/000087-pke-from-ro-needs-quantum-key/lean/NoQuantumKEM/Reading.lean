import NoQuantumKEM.Reading.Heavy
import NoQuantumKEM.Reading.Simulation

/-!
# What Eve reads first

Lemma 9.3 of the paper. Before the walk, Eve makes classical queries of two kinds, until neither is called for. She
reads the points that Bob is likely to query, and she reads until the rest of the oracle looks uniform given the public
key. The steps are in the folder `Reading`:

* `Information`: a public key of `S` bits cannot single out a very rare set of oracles;
* `Heavy`: the queries of the first kind;
* `Betting`: the queries of the second kind, after which no shallow decision tree sees a bias;
* `Simulation`: then no quantum algorithm with few queries sees one.

The paper's trees are shallow with probability `1 - δ`, and always end at a leaf without heavy points. Ours are always
shallow, and end at such a leaf with probability `1 - δ`.
-/

namespace NoQuantumKEM

variable {X Y P : Register} [AddCommGroup Y] {pk : (X → Y) → Law P} {S n Q k : ℕ} {δ θ : ℝ}

/-- **Lemma 9.3.** -/
theorem exists_reading (reveals : RevealsAtMost pk S) {w : P → (X → Y) → X → ℝ}
    (weights : ∀ p, AreQueryWeights n (w p)) (hS : 1 ≤ S) (hQ : 1 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ)
    (hk : 6 * 2 ^ S / 2 ^ k ≤ δ) :
    ∃ (T : P → DecisionTree X Y) (depth : ℕ), (∀ p, (T p).AtMost depth) ∧
      depth ≤ 4 * S / δ ^ 2 * (2 ^ 26 * Q ^ 5 * k ^ 3 / δ ^ 3 + k * (2 * n / θ + 1)) ∧
      (joint pk).pr (fun ω => ¬IsLight (w ω.1) θ (leaf (T ω.1) ω.2)) ≤ δ ∧ LooksUniform pk T Q (4 * δ) := by
  -- In each round, a tree that sees a bias makes `biased` queries, and then `heavy` queries go to heavy points.
  let biased := ⌊2 ^ 26 * Q ^ 5 * k ^ 3 / δ ^ 3⌋₊
  let heavy := k * (⌊2 * n / θ⌋₊ + 1)
  let AfterRound (m : ℕ) (T : P → DecisionTree X Y) : Prop :=
    ∀ p, (T p).AtMost ((m + 1) * (biased + heavy)) ∧ unfinishedProb (w p) θ (T p) ≤ 1 / 2 ^ k
  have finishRound (m : ℕ) {T : P → DecisionTree X Y} (depth : ∀ p, (T p).AtMost (m * (biased + heavy) + biased)) :
      ∃ T', AfterRound m T' ∧ ∀ p, Refines (T' p) (T p) := by
    choose T' finer depth' light using fun p => exists_light (weights p) hθ (depth p) k
    exact ⟨T', fun p => ⟨(depth' p).mono (by rw [Nat.add_one_mul, Nat.add_assoc]), light p⟩, finer⟩
  obtain ⟨m, T, rounds, finished, fools⟩ := reveals.exists_foolsTrees (d := biased) hδ AfterRound
    ((finishRound 0 (T := fun _ => .ret ()) fun _ => by simp).imp fun _ => And.left)
    fun m T g finished depth => finishRound (m + 1) fun p => atMost_graft (finished p).1 (depth p)
  refine ⟨T, _, fun p => (finished p).1, ?_, ?_, fools.looksUniform reveals hQ hδ hδ1 hk⟩
  · have one_le : 1 ≤ S / δ ^ 2 :=
      (one_le_div (by positivity)).2 ((pow_le_one₀ hδ.le hδ1).trans (Nat.one_le_cast.2 hS))
    have all_rounds : m + 1 ≤ 4 * S / δ ^ 2 := by rw [mul_div_assoc] at rounds ⊢; linarith
    simp only [biased, heavy, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    refine mul_le_mul all_rounds ?_ (by positivity) (by positivity)
    gcongr <;> exact Nat.floor_le (by positivity)
  · calc _ ≤ (2 : ℝ) ^ S * (1 / 2 ^ k) :=
          reveals.pr_le (E := fun p H => ¬IsLight (w p) θ (leaf (T p) H)) fun p => (finished p).2
      _ = 6 * 2 ^ S / 2 ^ k / 6 := by ring
      _ ≤ δ := by linarith

end NoQuantumKEM
