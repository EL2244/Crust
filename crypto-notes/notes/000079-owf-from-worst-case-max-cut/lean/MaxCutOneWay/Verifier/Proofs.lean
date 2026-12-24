import MerklePuzzles.Cost.Calls
import MerklePuzzles.Models.Codes
import MerklePuzzles.Models.Solvable

/-!
# Claims that have short proofs

A claim is provable at some cost if a deterministic verifier of that cost accepts a proof exactly when the claim is
true. A proof may be any table of numbers, and in the end it is written as a string of bits.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles Filter

variable [Scale] [Model] {X Y J : ℕ → Type} {a ρ : ℝ}

section
variable [∀ N, Stored (X N)] [∀ N, Stored (Y N)]

/-- The claim has proofs that take `n ^ (a + o(1))` to write down and to check. -/
def Provable (a : ℝ) (claim : ∀ N, X N → Prop) : Prop :=
  ∃ (Proof : ℕ → Type) (_ : ∀ N, Stored (Proof N)) (accepts : ∀ N, X N × Proof N → Bool),
    Sendable Proof a ∧ Fast a accepts ∧ ∀ N x, (∃ proof, accepts N (x, proof) = true) ↔ claim N x

variable {claim : ∀ N, X N → Prop} {claim' : ∀ N, Y N → Prop}

/-- A claim is provable if it amounts to `n ^ o(1)` provable claims. The prover sends a proof of each. -/
theorem Provable.of_questions [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [Few J] (h : Provable a claim)
    (input : Sized Y 0) (question : ∀ N, Y N → J N → X N) (asking : Local question)
    (iff : ∀ N y, (∀ j, claim N (question N y j)) ↔ claim' N y) : Provable a claim' := by
  classical
  obtain ⟨Proof, _, accepts, sendable, fast, correct⟩ := h
  have := sendable.sized
  have := fast.nonneg
  have := fast.input
  have dealing : Fast a fun N (p : Y N × (J N → Proof N)) j => (question N p.1 j, p.2 j) := Fast.of_local
  have checking := (dealing.each fast).step fun _ _ accepted => decide (∀ j, accepted j = true)
  refine ⟨fun N => J N → Proof N, inferInstance, _, .infer, checking, fun N y => ?_⟩
  simp only [← iff, ← correct, decide_eq_true_eq]
  exact (Classical.skolem (p := fun j proof => accepts N (question N y j, proof) = true)).symm

/-- The same for a single claim. -/
theorem Provable.of_question (h : Provable a claim) (input : Sized Y 0) (question : ∀ N, Y N → X N)
    (asking : Local question) (iff : ∀ N y, claim N (question N y) ↔ claim' N y) : Provable a claim' :=
  h.of_questions (J := fun _ => Unit) input (fun N y _ => question N y) (.table (asking.comp Local.id.fst))
    fun N y => (forall_const Unit).trans (iff N y)

end

/-! ## Verifiers that read bits -/

variable [∀ N, Written (X N)] [∀ N, Written (Y N)]

/-- A fast test of the bits of the input is an algorithm that tosses no coins. -/
theorem realized_of_test {test : ∀ N, X N → Bool} (h : Fast a fun N (x : Spelled (X N)) => test N x.val) :
    Realized a fun N x => .pure (test N x) := by
  have := h.input
  have := h.nonneg
  have noCoins : KnownLength (fun _ => 0) a := .infer
  have testing := h.call fun N (p : Spelled (X N) × BitString 0) => p.1
  have writing : Fast a fun _ (b : Bool) => wires b := Readable.write.fast h.output (KnownLength.sized .written)
  simpa only [law_const] using Realized.of_fast noCoins _ (writing.comp testing)

/-- Read the first half of a pair, and `m` bits of the second. -/
theorem local_prefix [Param fun N => Written.length (X N)] [Param fun N => Written.length (X N × Y N)] (m : ℕ → ℕ)
    [Param m] :
    Local fun N (p : Spelled (X N × Y N)) => (Spelled.mk p.val.1, fun i : Fin (m N) => bitAt (wires p.val.2) i) := by
  have := Local.spelling (X := fun N => X N × Y N)
  have bits : Local fun N (p : Spelled (X N × Y N)) => (wires p.val.1, fun i : Fin (m N) => bitAt (wires p.val.2) i) :=
    .formula (fun N p => (fun i : Fin (Written.length (X N)) => bitAt (wires p.val) i.val,
      fun i : Fin (m N) => bitAt (wires p.val) (Written.length (X N) + i.val))) (by simp [bitAt_prod])
  exact bits.recode fun _ _ => rfl

/-- A verifier on bits, for proofs of a length `l` that is about `n ^ ρ`. It reads as many bits as it needs. -/
theorem Provable.on_bits {claim : ∀ N, Spelled (X N) → Prop} (h : Provable a claim)
    (brief : KnownLength (fun N => Written.length (X N)) 0) {l : ℕ → ℕ} (length : KnownLength l ρ) (lt : a < ρ)
    (long : ∀ N, (scale N : ℝ) ^ ρ ≤ (2 * l N : ℕ)) :
    ∃ verifier : ∀ N, X N × BitString (l N) → Bool,
      KnownLength (fun N => Written.length (X N × BitString (l N))) ρ ∧
      (Realized ρ fun N input => .pure (verifier N input)) ∧
      ∀ᶠ N in atTop, ∀ x, (∃ proof, verifier N (x, proof) = true) ↔ claim N ⟨x⟩ := by
  obtain ⟨Proof, _, accepts, ⟨-, m, known, ⟨encode, decode, same, -, decoding⟩⟩, fast, correct⟩ := h
  have := fast.nonneg
  have input : KnownLength (fun N => Written.length (X N × BitString (l N))) ρ :=
    (brief.add (length.mul (KnownLength.infer (m := fun _ => 1) le_rfl))).mono
  refine ⟨fun N p => accepts N (⟨p.1⟩, decode N fun i => bitAt (wires p.2) i), input, realized_of_test ?cost, ?correct⟩
  case cost =>
    have := known.param
    have := brief.param
    have := input.param
    have reading := local_prefix (X := X) (Y := fun N => BitString (l N)) m
    exact (fast.mono lt.le).comp
      ((reading.fst.pair (decoding.comp reading.snd)).fast input.spelled (fast.input.mono lt.le))
  case correct =>
    -- At large lengths every proof fits, and the prover fills it up with zeros.
    have := known.grows
    filter_upwards [(Grows.infer (f := fun N => 2 * m N) (b := a)).le ρ lt] with N short x
    have fits : 2 * m N ≤ 2 * l N := Nat.cast_le.1 (short.trans (long N))
    rw [← correct]
    refine ⟨fun ⟨_, accepted⟩ => ⟨_, accepted⟩, fun ⟨proof, accepted⟩ => ⟨fun i => bitAt (encode N proof) i, ?_⟩⟩
    have back (i : Fin (m N)) : bitAt (wires fun i : Fin (l N) => bitAt (encode N proof) i) i = encode N proof i :=
      (bitAt_bitString (fun i : Fin (l N) => bitAt (encode N proof) i) ⟨i, by omega⟩).trans (bitAt_fin _ i)
    simpa only [back, same] using accepted

end MaxCutOneWay.Verifier
