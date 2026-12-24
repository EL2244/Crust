import RigidMatrices.Universal.Description
import RigidMatrices.Universal.Transcript

/-!
# A universal system of constraints

The statement "the verifier with this description accepts these matrices" is expressed by a constraint system on stacks
that are only slightly larger than the verifier. Whether a given system does so is cheap to check.

* `Universal/BitSystem.lean` and `Universal/Size.lean` define the systems and the verifiers.
* `Universal/Simulation.lean` defines the transcript of a verifier, and `Universal/Description.lean` shows that a
  verifier accepts exactly if its description has a transcript.
* `Universal/Bitwise.lean`, `Network.lean`, `Words.lean` and `Transcript.lean` express that a transcript exists, going
  from NAND to Boolean operations, to moving entries, to arithmetic and look-ups.

The paper fixes one system, and gives the wiring of a circuit in its control variables. Here the prover supplies the
system along with the proof, and the step checks that it contains the right constraints. The translations in the paper's
lemma are built into our systems, since a constraint acts on all members of a stack at once.
-/

noncomputable section

namespace RigidMatrices

open Filter

/-- A description, the matrices that the described verifier is given, and a system. -/
abbrev Encoding (d : Dimensions) (a : ℕ → ℕ) : Type :=
  Σ ν, BitMatrix ν × (Fin (a ν) → BitMatrix ν) × BitSystem (d.μ ν) ν (2 ^ margin ν)

/-- One cheap check that serves for all verifiers of size `2 ^ m · N²` that are given `a` matrices. -/
structure UniversalSystem (q : ℕ) (d : Dimensions) (a : ℕ → ℕ) where
  /-- The system says that the described verifier accepts the given matrices. -/
  Encodes : Encoding d a → Prop
  cheap : Checkable (fun x => margin x.1 + 2 * x.1) Encodes
  /-- Each verifier has a description, and accepts exactly if some satisfiable system passes the check. -/
  universal {P : (Σ ν, Fin (a ν) → BitMatrix ν) → Prop} : HasSize q (fun x => d.m x.1) P →
    ∃ description : ∀ ν, BitMatrix ν, Accessible description ∧ ∀ᶠ ν in atTop, ∀ given,
      P ⟨ν, given⟩ ↔ ∃ s, Encodes ⟨ν, description ν, given, s⟩ ∧ s.Satisfiable q

/-- The described verifier accepts the given matrices. -/
def UniversalSystem.Accepts {q : ℕ} {d : Dimensions} {a : ℕ → ℕ} (U : UniversalSystem q d a) (ν : ℕ)
    (description : BitMatrix ν) (given : Fin (a ν) → BitMatrix ν) : Prop :=
  ∃ s, U.Encodes ⟨ν, description, given, s⟩ ∧ s.Satisfiable q

/-- Words of `b` bits suit a transcript on stacks of `2 ^ μ` matrices, with `a` given matrices. -/
structure SuitableLength (μ ν a b : ℕ) : Prop where
  /-- A word holds a position. -/
  wide : μ + 2 * ν < b
  /-- The number of segments of the input is one of the ignored factors. -/
  few : a + 3 ≤ b
  /-- The tables have room for the segments, and for `b` look-ups at each index. -/
  short : a + 3 + b ≤ 2 ^ margin ν

/-- A suitable word length, a description, and the matrices that the described verifier is given. -/
abbrev Question (d : Dimensions) (a : ℕ → ℕ) : Type :=
  {x : Σ ν, ℕ × BitMatrix ν × (Fin (a ν) → BitMatrix ν) // SuitableLength (d.μ x.1) x.1 (a x.1) x.2.1}

variable (q : ℕ) (d : Dimensions) {a : ℕ → ℕ} (ha : Accessible a)
include ha

/-- The existence of a transcript reduces to the satisfiability of a system. The prover chooses the word length `b`,
provided that the `(b + 2) ^ c` constraints that it takes fit into the system. -/
theorem exists_encodes : ∃ (Encodes : Encoding d a → Prop) (c : ℕ),
    Checkable (fun x => margin x.1 + 2 * x.1) Encodes ∧ ∀ ν M given,
      (∃ s, Encodes ⟨ν, M, given, s⟩ ∧ s.Satisfiable q) ↔
        ∃ b, SuitableLength (d.μ ν) ν (a ν) b ∧ (ν + 3) * ((b + 2) ^ c + 1) < 2 ^ margin ν ∧
          HasTranscript q (d.μ ν) (d.m ν + margin ν) b (described M) given := by
  have := d.m_known
  have ⟨_, _, _⟩ := d.facts
  obtain ⟨c, expressible⟩ := Expressible.transcript (Γ := Question d a) (w := fun _ => 0) (v := fun _ => 0)
    (p := fun x => ⟨q, d.μ x.1.1, x.1.1, 2 ^ margin x.1.1, x.1.2.1, x.2.wide⟩) (m := fun x => d.m x.1.1 + margin x.1.1)
    (a := fun x => a x.1.1) (M := fun x => x.1.2.2.1) (given := fun x => x.1.2.2.2)
    (by constructor <;> checkable) (by checkable) (by checkable) (by dsimp only; checkable) (by dsimp only; checkable)
    (fun x => x.2.few) fun x => d.segments_fit ((Nat.le_add_right ..).trans x.2.short)
  obtain ⟨R, checks, sound, complete⟩ := expressible.reduction
  let Fits (ν b : ℕ) := SuitableLength (d.μ ν) ν (a ν) b ∧ (ν + 3) * ((b + 2) ^ c + 1) < 2 ^ margin ν
  refine ⟨fun x => ∃ (b : Fin (2 ^ margin x.1)) (h : Fits x.1 b), R ⟨⟨x.1, b, x.2.1, x.2.2.1⟩, h.1⟩ x.2.2.2, c,
    .exists (by checkable) (.andThen (by checkable) ?cheap), fun ν M given => ⟨?sound, ?complete⟩⟩
  case cheap =>
    refine (checks.comp (fun x : {x : Σ x : Encoding d a, Fin (2 ^ margin x.1) // Fits x.1.1 x.2} =>
      ⟨⟨⟨x.1.1.1, x.1.2, x.1.1.2.1, x.1.1.2.2.1⟩, x.2.1⟩, x.1.1.2.2.2⟩) (by checkable)).of_le
        fun ⟨⟨⟨ν, _⟩, b⟩, _, fits⟩ => ?_
    simp only [Language.budget, Layout.language, BitSystem.language, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    rw [Nat.add_zero, Nat.add_comm (margin ν), Nat.mul_comm]
    exact absorb_margin _ ((Nat.mul_le_mul (by omega) (Nat.le_succ _)).trans fits.le)
  case sound =>
    rintro ⟨s, ⟨b, fits, r⟩, satisfiable⟩
    exact ⟨b, fits.1, fits.2, sound r (BitSystem.language_satisfiable.2 satisfiable)⟩
  case complete =>
    rintro ⟨b, suitable, fits, transcript⟩
    obtain ⟨s, r, satisfiable⟩ := complete (γ := ⟨⟨ν, b, M, given⟩, suitable⟩)
      (BitSystem.hasRoom (by rw [Nat.mul_one]; exact fits) (Nat.pow_le_pow_right Nat.two_pos (margin_le ν))) transcript
    have lt : b < 2 ^ margin ν := by have := suitable.short; omega
    exact ⟨s, ⟨⟨b, lt⟩, ⟨suitable, fits⟩, r⟩, BitSystem.language_satisfiable.1 satisfiable⟩

/-- **There is a universal system.** Each verifier needs only words of length polylog(N), and the margin exceeds every
power of that length. -/
theorem universal_system (few : Polylog a) : Nonempty (UniversalSystem q d a) := by
  have ⟨_, _, _⟩ := d.facts
  obtain ⟨Encodes, c, cheap, encodes⟩ := exists_encodes q d ha
  refine ⟨Encodes, cheap, fun small => ?_⟩
  obtain ⟨M, b₀, hM, b₀_small, describes⟩ := small.exists_description d ha
  let b (ν : ℕ) := d.μ ν + 2 * ν + a ν + b₀ ν + 3
  refine ⟨M, hM, ?_⟩
  filter_upwards [describes, eventually_le_margin (n := fun ν => a ν + 3 + b ν) (by checkable),
    eventually_le_margin (n := fun ν => (ν + 3) * ((b ν + 2) ^ c + 1) + 1) (by checkable)]
    with ν describes short fits given
  have : b ν = d.μ ν + 2 * ν + a ν + b₀ ν + 3 := rfl
  have suitable : SuitableLength (d.μ ν) ν (a ν) (b ν) := ⟨by omega, by omega, short⟩
  rw [encodes]
  exact ⟨fun accepts => ⟨b ν, suitable, fits, (describes given _ suitable.wide).2 (by omega) short accepts⟩,
    fun ⟨b, suitable, _, transcript⟩ => (describes given b suitable.wide).1 transcript⟩

end RigidMatrices
