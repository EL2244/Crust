import MerklePuzzles.Definitions.Construction.Implements
import MerklePuzzles.Models.BothModels
import MerklePuzzles.Models.Codes
import MerklePuzzles.Models.SamplingError

/-!
# From the analysis of a protocol to the statements

The protocol is analysed in an arbitrary model, with exact distributions on tables of field elements. Here its random
choices are made with fair coins (`Analysed.implement`), and its messages become strings of one length
(`Analysed.encoded`).
-/

noncomputable section
namespace MerklePuzzles
open Filter

variable [Scale] {First Secret Second : ℕ → Type} [∀ N, Stored (First N)] [∀ N, Stored (Secret N)]
  [∀ N, Stored (Second N)] {problems : Set (ℕ → Problem)} {a e t x τ μ E : ℝ}

attribute [local instance] circuitsAndPrograms

/-- What the analysis shows. The parties cost `n ^ (a + o(1))` and almost always agree. An eavesdropper of cost
`n ^ (e + o(1))` solves the problems at the cost `n ^ (t + o(1))`, wherever she has the advantage `n ^ (-x)`. -/
structure Analysed (P : ∀ N, Protocol (First N) (Secret N) (Second N)) (problems : Set (ℕ → Problem)) (a e x t : ℝ) :
    Prop where
  alice : Samples a fun N (_ : Unit) => (P N).alice
  bob : Samples a fun N => (P N).bob
  aliceBit : Fast a fun N => (P N).aliceBit
  messages : Sized (fun N => First N × Second N) a
  error : Negligible fun N => (P N).error
  cheaper : a ≤ e
  reduction : ∀ Q ∈ problems, ∀ model : Model, circuitsAndPrograms ≤ model → ∀ eve, Samples e eve → ∀ good ≤ atTop,
    (∀ᶠ N in good, (scale N : ℝ) ^ (-x) ≤ (P N).advantage (eve N)) → Solvable good t Q

namespace Analysed
variable {P : ∀ N, Protocol (First N) (Secret N) (Second N)} (h : Analysed P problems a e x t)
include h

/-- **An implementation with fair coins** has every security exponent below `e / a`, under hardness above `n ^ t`. -/
theorem implement [∀ N, Written (First N)] [∀ N, Written (Secret N)] [∀ N, Written (Second N)]
    (first : Readable First a) (secret : Readable Secret a) (second : Readable Second a)
    (lt : a < μ) (one : 1 ≤ E) (weaker : μ * E < e) (faster : t < τ) (pos : 0 < x) :
    ∃ real, Implements scale real P ∧ HasGap scale real problems τ μ E := by
  have nonneg := h.alice.nonneg
  obtain ⟨alice, ε, realAlice, small, closeAlice⟩ := h.alice.realized
  obtain ⟨bob, δ, realBob, small', closeBob⟩ := h.bob.realized
  obtain ⟨x', pos', absorbs⟩ := (small.add small').exists_room (nonneg.trans_lt lt) pos
  let real (N : ℕ) : Protocol (First N) (Secret N) (Second N) := ⟨alice N (), bob N, (P N).aliceBit⟩
  have implements : Implements scale real P :=
    ⟨fun C => (small C).mono fun N => (closeAlice N ()).mono,
      fun C => (small' C).mono fun N le message => (closeBob N message).mono le, fun _ => rfl⟩
  have works : Works scale real fun N => (scale N : ℝ) ^ μ := by
    refine ⟨realAlice.explicit .written .written lt, realBob.explicit .written .written lt,
      h.aliceBit.realized.explicit .written .written lt, fun C => ?_⟩
    filter_upwards [h.error.add (small.add small') (μ * C)] with N bound
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_neg]
    exact ((P N).error_le_of_close (real N) (closeAlice N ()) (closeBob N) rfl).trans bound
  refine ⟨real, implements, works, x', pos', fun Q problem => ?_⟩
  simp only [← Real.rpow_mul (Nat.cast_nonneg _)]
  -- The reduction writes out the messages for Eve, and reads her bit.
  have le := h.cheaper
  have input : KnownLength (fun N => Written.length (First N × Second N)) e := .written
  have output : KnownLength (fun _ => Written.length Bool) e := .written
  have writing : Fast e fun N (view : First N × Second N) => wires view :=
    Readable.write.fast (h.messages.mono le) input.sized
  refine secureUnder_of_reduction (mul_nonneg (by linarith) (by linarith)) weaker faster fun model larger =>
    ⟨input.weaken larger, output.weaken larger, fun eve cheap good large succeeds => ?_⟩
  have calls : Samples e eve := (cheap.samples (writing.weaken larger) (output.weaken larger)).step
    (fun _ _ s => bitAt s 0) (Local.id.snd.bitAt (.param fun _ => 0))
  refine h.reduction Q problem model larger eve calls good large ?_
  filter_upwards [succeeds, absorbs.filter_mono large] with N succeeds absorbs
  linarith [(P N).advantage_le_of_close (real N) (closeAlice N ()) (closeBob N) (eve N)]

/-- The analysis carries over to the protocol whose messages are encoded as strings of bits. -/
theorem encoded {l : ℕ → ℕ} [Param l] [Grows l a] (first : MessageCode First l) (secret : MessageCode Secret l)
    (second : MessageCode Second l) :
    ∃ P' : ∀ N, Protocol (BitString (l N)) (BitString (l N)) (BitString (l N)), Analysed P' problems a e x t := by
  obtain ⟨encode₁, decode₁, same₁, _, _⟩ := first
  obtain ⟨encode₂, decode₂, same₂, _, _⟩ := secret
  obtain ⟨encode₃, decode₃, same₃, _, _⟩ := second
  have := h.alice.nonneg
  have := h.messages
  have := h.bob.input
  have := h.aliceBit.input
  have := h.cheaper
  have view : Fast e fun N (p : First N × Second N) => (encode₁ N p.1, encode₃ N p.2) := .of_local
  let P' (N : ℕ) : Protocol (BitString (l N)) (BitString (l N)) (BitString (l N)) :=
    { alice := (P N).alice.map fun p => (encode₁ N p.1, encode₂ N p.2)
      bob m := ((P N).bob (decode₁ N m)).map fun p => (encode₃ N p.1, p.2)
      aliceBit p := (P N).aliceBit (decode₂ N p.1, decode₃ N p.2) }
  refine ⟨P', {
    alice := h.alice.step fun N _ p => (encode₁ N p.1, encode₂ N p.2)
    bob := (h.bob.comp (u := decode₁) .of_local).step fun N _ p => (encode₃ N p.1, p.2)
    aliceBit := h.aliceBit.comp .of_local
    messages := .infer
    error := h.error.of_le fun N => by simp [Protocol.error, P', same₁, same₂, same₃]
    cheaper := h.cheaper
    reduction Q problem model larger eve cheap good large succeeds := ?_ }⟩
  -- An eavesdropper on the strings is an eavesdropper on the tables.
  refine h.reduction Q problem model larger _ (cheap.comp (view.weaken larger)) good large ?_
  simpa [Protocol.advantage, P', same₁] using succeeds

/-- **Key exchange,** as the statements ask for it. -/
theorem givesKeyExchange (first : Sendable First a) (secret : Sendable Secret a) (second : Sendable Second a)
    (lt : a < μ) (one : 1 ≤ E) (weaker : μ * E < e) (faster : t < τ) (pos : 0 < x) :
    GivesKeyExchange scale problems τ E := by
  obtain ⟨l₁, known₁, ⟨code₁⟩⟩ := first.code
  obtain ⟨l₂, known₂, ⟨code₂⟩⟩ := secret.code
  obtain ⟨l₃, known₃, ⟨code₃⟩⟩ := second.code
  have := known₁.param; have := known₂.param; have := known₃.param
  have := known₁.grows; have := known₂.grows; have := known₃.grows
  -- Pad the three codes to one length.
  obtain ⟨l, _, _, total⟩ : ∃ l, Param l ∧ Grows l a ∧ ∀ N, l N = l₁ N + l₂ N + l₃ N :=
    ⟨fun N => l₁ N + l₂ N + l₃ N, inferInstance, .infer, fun _ => rfl⟩
  obtain ⟨P', analysed⟩ := h.encoded (l := l) (code₁.pad fun N => by have := total N; omega)
    (code₂.pad fun N => by have := total N; omega) (code₃.pad fun N => by have := total N; omega)
  obtain ⟨real, -, secure⟩ := analysed.implement .infer .infer .infer lt one weaker faster pos
  exact ⟨l, real, μ, h.alice.nonneg.trans_lt lt, secure⟩

end Analysed
end MerklePuzzles
