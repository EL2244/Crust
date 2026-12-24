import MerklePuzzles.Cost.Calls
import MerklePuzzles.Merkle.Parities
import MerklePuzzles.Merkle.Run

/-!
# The cost of the parties (Definition 9.3)

A run costs as much as writing down an index and `T` values, since Bob finds his match by one batch of lookups. The two
outer layers multiply this by `n ^ o(1)`.
-/

noncomputable section
namespace MerklePuzzles.Merkle

variable [Scale] [Model] {A B Q R K : ℕ → Type} [∀ N, Stored (A N)] [∀ N, Stored (B N)] [∀ N, Stored (Q N)]
  [∀ N, Stored (R N)] [∀ N, Stored (K N)] [∀ N, Finite (A N)] [∀ N, Nonempty (A N)] [∀ N, Finite (B N)]
  [∀ N, Nonempty (B N)]

/-- Everything that the parties do in the exchange has the cost `n ^ (a + o(1))`. -/
structure Efficient (a : ℝ) (E : ∀ N, Exchange (A N) (B N) (Q N) (R N) (K N)) : Prop where
  aliceCoins : Drawable A a
  bobCoins : Drawable B a
  ask : Fast a fun N => (E N).ask
  answer : Fast a fun N => (E N).answer
  keep : Fast a fun N => (E N).keep
  reply : Sized R a

namespace Efficient
variable {a b : ℝ} {E : ∀ N, Exchange (A N) (B N) (Q N) (R N) (K N)} (h : Efficient a E)
include h

theorem mono (le : a ≤ b) : Efficient b E :=
  ⟨⟨h.aliceCoins.samples.mono le⟩, ⟨h.bobCoins.samples.mono le⟩, h.ask.mono le, h.answer.mono le, h.keep.mono le,
    h.reply.mono le⟩

/-- Coins, messages and keys are no longer than the cost. Instance search finds the sizes of tuples from these. -/
theorem sizes : 0 ≤ a ∧ Sized A a ∧ Sized B a ∧ Sized Q a ∧ Sized R a ∧ Sized K a :=
  ⟨h.ask.nonneg, h.ask.input, h.bobCoins.samples.output, h.ask.output, h.reply, h.keep.output⟩

/-- Simulating both parties. -/
theorem session : Fast a fun N c => ((E N).view c, (E N).key c) := by
  obtain ⟨_, _, _, _, _, _⟩ := h.sizes
  have question := h.ask.call fun N (c : A N × B N) => c.1
  have answer := h.answer.comp (question.step fun N c question => (question, c.2))
  exact (question.pair answer).step fun N _ (question, reply, key) => ((question, reply), key)

/-! ## A batch -/

variable (m : ℕ → ℕ) [Param m] [Small m]

/-- A batch of `n ^ o(1)` copies has the same exponent. -/
theorem batch : Efficient a fun N => (E N).batch (m N) := by
  obtain ⟨_, _, _, _, _, _⟩ := h.sizes
  have := h.aliceCoins
  have := h.bobCoins
  have answers := (h.answer.times m).call fun N (p : (Fin (m N) → Q N) × (Fin (m N) → B N)) t => (p.1 t, p.2 t)
  exact {
    aliceCoins := ⟨Samples.unif⟩
    bobCoins := ⟨Samples.unif⟩
    ask := h.ask.times m
    answer := answers.step fun N _ answers => (fun t => (answers t).1, fun t => (answers t).2)
    keep := (h.keep.times m).call fun N (p : (Fin (m N) → A N) × (Fin (m N) → R N)) t => (p.1 t, p.2 t)
    reply := Sized.infer }

/-! ## The three stages of the protocol -/

variable {ι : ℕ → Type} [∀ N, Fintype (ι N)] {code : ∀ N, K N → ι N → ZMod 2}

/-- Alice asks `m` questions. -/
theorem alice : Samples a fun N (_ : Unit) => ((E N).protocol (code N) (m N)).alice := by
  obtain ⟨_, _, _, _, _, _⟩ := h.sizes
  have := h.aliceCoins
  have questions := (h.ask.times m).call fun N (p : Unit × (Fin (m N) → A N)) => p.2
  exact Samples.map Samples.unif (questions.step fun N p questions => (questions, p.2))

variable [∀ N, Stored (ι N)] [∀ N, Numbered (ι N)] [Index ι] [Few ι]

set_option synthInstance.maxSize 400 in
/-- Bob answers them, and takes a parity of each key. -/
theorem bob (hcode : Local code) : Samples a fun N => ((E N).protocol (code N) (m N)).bob := by
  obtain ⟨_, _, _, _, _, _⟩ := h.sizes
  have := h.bobCoins
  have answers := (h.answer.times m).call
    fun N (p : (Fin (m N) → Q N) × ZMod 2 × (Fin (m N) → B N) × (Fin (m N) → ι N → ZMod 2)) t => (p.1 t, p.2.2.1 t)
  exact Samples.map Samples.unif <| answers.step fun N (_, b, _, ζ) answers =>
    (fun t => ((answers t).1, ζ t, b + ζ t ⬝ᵥ code N (answers t).2), decide (b = 1))

/-- Alice takes the same parities of her keys, and counts the votes. -/
theorem aliceBit (hcode : Local code) : Fast a fun N => ((E N).protocol (code N) (m N)).aliceBit := by
  obtain ⟨_, _, _, _, _, _⟩ := h.sizes
  have keys := (h.keep.times m).call
    fun N (p : (Fin (m N) → A N) × (Fin (m N) → R N × (ι N → ZMod 2) × ZMod 2)) t => (p.1 t, (p.2 t).1)
  exact keys.step fun N (_, replies) keys =>
    decide ((majority fun t => (replies t).2.2 - (replies t).2.1 ⬝ᵥ code N (keys t)) = 1)

end Efficient

/-! ## A run -/

variable {S J V : ℕ → Type} [∀ N, Stored (V N)] [∀ N, Numbered (V N)] [Index V] [Sized V 0]
  (T : ℕ → ℕ) [Param T] {a : ℝ} [grows : Grows T a]

/-- Bob looks up all his values in Alice's list at once, and takes the first that is there. -/
theorem fast_findMatch :
    Fast a fun N (y : (Fin (T N) → Option (V N)) × (Fin (T N) → Option (V N))) => findMatch y.1 y.2 := by
  have := grows.nonneg
  have places := Fast.first (a := a)
    (key := fun N (y : (Fin (T N) → Option (V N)) × (Fin (T N) → Option (V N))) => y.1) (query := fun N y => y.2)
    Fast.of_local Fast.of_local
  have chosen := (Fast.firstTrue T).comp (places.step fun N y places h => y.2 h ≠ none ∧ places h ≠ none)
  refine ((chosen.pair places).step fun N _ p => p.1.bind fun h => (p.2 h).map (·, h)).of_eq fun N y => ?_
  simp only [findMatch_eq, Ne, first_eq_none, not_forall_not]

variable [∀ N, Stored (S N)] [∀ N, Finite (S N)] [∀ N, Nonempty (S N)] [index : Drawable S a]
  [∀ N, Stored (J N)] [∀ N, Finite (J N)] [∀ N, Nonempty (J N)] [point : Drawable J 0]
  {Φ : ∀ N, S N → J N → Option (V N)}

/-- If one evaluation of `Φ` is local, then a run costs as much as an index and `T` values. -/
theorem efficient_run (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2) : Efficient a fun N => run (T N) (Φ N) := by
  have := grows.nonneg
  have : Sized S a := index.samples.output
  have : Sized J 0 := point.samples.output
  have found := (fast_findMatch (V := V) T).call
    fun N (p : (S N × (Fin (T N) → Option (V N))) × (Fin (T N) → J N)) => (p.1.2, fun h => Φ N p.1.1 (p.2 h))
  exact {
    aliceCoins := ⟨Samples.unif⟩
    bobCoins := ⟨Samples.unif⟩
    ask := Fast.of_local (f := fun N (p : S N × (Fin (T N) → J N)) => (p.1, fun i => Φ N p.1 (p.2 i)))
    answer := found.step fun N p found => (found.map (·.1), found.map (p.2 ·.2))
    keep := Fast.of_local (f := fun N (p : (S N × (Fin (T N) → J N)) × Option (Fin (T N))) => p.2.map p.1.2)
    reply := Sized.infer }

end MerklePuzzles.Merkle
