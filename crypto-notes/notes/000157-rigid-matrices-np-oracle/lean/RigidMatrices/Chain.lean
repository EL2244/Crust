import RigidMatrices.Chain.Induction
import RigidMatrices.Universal

/-!
# A chain of proofs that has to end

A counter runs through all matrices of bits. One *step* checks that the current matrix can be compressed, and that the
previous value has a proof. A *proof* for a value is whatever makes the verifier accept a system which encodes its step.
The step refers to itself, so it takes its own description as an input.

Only true statements have proofs, so the values with proofs form an unbroken chain, which ends before the first matrix
that cannot be compressed. The oracle finds the last link, and the prover tries to add another. It can fail only by
aborting.

In the paper the verifier recovers the counter from the proof, and the chain ends for lack of proofs. Here the verifier
is given the counter, and the step itself checks that the counter can be compressed. This spares us any bound on the
length of a proof.
-/

noncomputable section

namespace RigidMatrices

open Filter

/-- What the prover has precomputed, as `a` matrices of bits. The same advice is passed along the whole chain. -/
abbrev Advice (a ν : ℕ) : Type := Fin a → BitMatrix ν

variable {F : Type} [Data F] (Hard : ℕ → ∀ n, Square n F → Prop) (q : ℕ) (d : Dimensions) {a : ℕ → ℕ}

/-- A verifier checks that a system on stacks of `2 ^ μ` matrices has a solution, in the smaller size `2 ^ m · N²`. It
guesses its proof, and it may rely on valid advice. -/
structure Verifier (Valid : ∀ ν, Advice (a ν) ν → Prop) where
  /-- Some proof makes the verifier accept this system, given this advice. -/
  Accepts : (Σ ν, Advice (a ν) ν × BitSystem (d.μ ν) ν (2 ^ margin ν)) → Prop
  small : HasSize q (fun x => d.m x.1) Accepts
  sound : ∀ x, Valid x.1 x.2.1 → Accepts x → x.2.2.Satisfiable q
  complete : OrAborts Hard fun x => Valid x.1 x.2.1 → x.2.2.Satisfiable q → Accepts x

namespace Chain

/-! ## The input of a step -/

/-- The counter has one bit for each entry of a matrix. -/
abbrev Counter (ν : ℕ) : Type := Fin (2 ^ ν * 2 ^ ν) → Bool

/-- The counter, written row by row. -/
def Counter.matrix {ν : ℕ} (i : Counter ν) : BitMatrix ν :=
  .of fun u v => i ⟨v + 2 ^ ν * u, (finProdFinEquiv (u, v)).2⟩

theorem Counter.matrix_bijective {ν : ℕ} : Function.Bijective (matrix (ν := ν)) :=
  ((finProdFinEquiv.arrowCongr (.refl Bool)).symm.trans (Equiv.curry _ _ _)).bijective

/-- The input of a step: its own description, the advice, and the counter. -/
abbrev Link (a : ℕ → ℕ) : Type := Σ ν, BitMatrix ν × Advice (a ν) ν × Counter ν

/-- The same, as a list of matrices. -/
def input {a ν : ℕ} (x : BitMatrix ν × Advice a ν × Counter ν) (j : Fin (a + 2)) : BitMatrix ν :=
  if h : j < a then x.2.1 ⟨j, h⟩ else if j = a then x.1 else x.2.2.matrix

theorem input_injective {a ν : ℕ} : Function.Injective (input (a := a) (ν := ν)) := fun x y e =>
  Prod.ext (by simpa [input] using congrFun e ⟨a, by omega⟩) <|
    Prod.ext (funext fun j => by simpa [input] using congrFun e ⟨j, by omega⟩)
      (Counter.matrix_bijective.1 (by simpa [input] using congrFun e ⟨a + 1, by omega⟩))

/-! ## Steps and proofs -/

variable {Hard q d} {Valid : ∀ ν, Advice (a ν) ν → Prop} (V : Verifier Hard q d Valid)
  (U : UniversalSystem q d fun ν => a ν + 2) (Compressible : (Σ ν, BitMatrix ν) → Prop)

/-- The verifier accepts a system which says that the described computation accepts this input. -/
def HasProof (x : Link a) : Prop := ∃ s, U.Encodes ⟨x.1, x.2.1, input x.2, s⟩ ∧ V.Accepts ⟨x.1, x.2.2.1, s⟩

/-- The counter can be compressed, and it is zero or its predecessor has a proof. -/
def ValidStep (x : Link a) : Prop :=
  Compressible ⟨x.1, x.2.2.2.matrix⟩ ∧ Follows (fun before => HasProof V U ⟨x.1, x.2.1, x.2.2.1, before⟩) x.2.2.2

variable {Compressible}

/-- Only true statements have proofs. -/
theorem HasProof.sound {x : Link a} (valid : Valid x.1 x.2.2.1) (h : HasProof V U x) :
    U.Accepts x.1 x.2.1 (input x.2) :=
  h.imp fun s h => ⟨h.1, V.sound ⟨x.1, x.2.2.1, s⟩ valid h.2⟩

variable (ha : Accessible a)
include ha

/-- From a true statement the prover makes a proof, or it aborts. -/
theorem proves : OrAborts Hard fun x : Link a =>
    U.Accepts x.1 x.2.1 (input x.2) → Valid x.1 x.2.2.1 → HasProof V U x := by
  have ⟨_, _, _⟩ := d.facts
  have : InNP U.Encodes := U.cheap.of_polylog.mono (by checkable)
  refine .search (by checkable) (by checkable) ?_
  exact (V.complete.comp (fun x : Σ x : Link a, BitSystem (d.μ x.1) x.1 (2 ^ margin x.1) => ⟨x.1.1, x.1.2.2.1, x.2⟩)
    (by checkable) fun _ => rfl).mono fun x accepts h valid => ⟨x.2, h.1, accepts valid h.2⟩

variable (le : ∀ ν, margin ν ≤ d.m ν)
include le

/-- Checking a proof costs no more than running the verifier. -/
theorem hasProof_small : HasSize q (fun x : Link a => d.m x.1) (HasProof V U) := by
  have ⟨_, _, _⟩ := d.facts
  refine .guess (by checkable) (.and (.of_checkable (by checkable [U.cheap])) ?_)
  exact V.small.comp (fun x : Σ x : Link a, BitSystem (d.μ x.1) x.1 (2 ^ margin x.1) => ⟨x.1.1, x.1.2.2.1, x.2⟩)
    (by checkable)

variable (small : HasSize q (fun _ => 0) Compressible)
include small

/-- A step contains little besides the verifier, so it is small enough to be verified. -/
theorem validStep_small : HasSize q (fun x : Link a => d.m x.1) (ValidStep V U Compressible) :=
  have compressed := small.comp (fun x : Link a => ⟨x.1, x.2.2.2.matrix⟩) (by checkable)
  have proved := (hasProof_small V U ha le).comp
    (fun x : Σ x : Link a, Counter x.1 => ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.2⟩) (by checkable)
  (compressed.mono fun _ => Nat.zero_le _).and <|
    .or (.of_checkable (by checkable)) <| .guess (by checkable) <| .and (.of_checkable (by checkable)) proved

/-- So the step has a description. -/
theorem exists_description (few : Polylog a) : ∃ description : ∀ ν, BitMatrix ν, Accessible description ∧
    ∀ᶠ ν in atTop, ∀ x, ValidStep V U Compressible ⟨ν, x⟩ ↔ U.Accepts ν (description ν) (input x) := by
  have step := (validStep_small V U ha le small).comp
    (fun x : Σ x : Σ ν, Fin (a ν + 2) → BitMatrix ν, BitMatrix x.1 × Advice (a x.1) x.1 × Counter x.1 => ⟨x.1.1, x.2⟩)
    (by checkable)
  obtain ⟨description, known, describes⟩ := U.universal
    (P := fun given => ∃ x, input x = given.2 ∧ ValidStep V U Compressible ⟨given.1, x⟩)
    (.guess (by checkable) (.and (.of_checkable (by checkable)) step))
  refine ⟨description, known, describes.mono fun ν same x => ?_⟩
  simpa only [UniversalSystem.Accepts, input_injective.eq_iff, exists_eq_left] using same (input x)

end Chain

variable {Hard q d}

open Chain in
/-- **The counting argument.** Suppose that there is a verifier, and that the prover can compress any matrix unless it
aborts, although some matrix cannot be compressed. Then, given valid advice, the prover aborts. -/
theorem counting_argument {Valid : ∀ ν, Advice (a ν) ν → Prop} (V : Verifier Hard q d Valid) (ha : Accessible a)
    (few : Polylog a) (le : ∀ ν, margin ν ≤ d.m ν) {Compressible : (Σ ν, BitMatrix ν) → Prop}
    (small : HasSize q (fun _ => 0) Compressible) (compress : OrAborts Hard Compressible)
    (impossible : ∀ᶠ ν in atTop, ∃ M, ¬Compressible ⟨ν, M⟩) :
    ∃ ν₀, OrAborts Hard fun x : Σ ν, Advice (a ν) ν => ν₀ ≤ x.1 → ¬Valid x.1 x.2 := by
  obtain ⟨U⟩ := universal_system q d (a := fun ν => a ν + 2) (by checkable) (by checkable)
  -- We hand the step its own description.
  obtain ⟨self, self_known, describes⟩ := exists_description V U ha le small few
  obtain ⟨ν₀, large⟩ := eventually_atTop.1 (describes.and impossible)
  -- A value with a proof has a valid step.
  have sound {ν advice i} (valid : ν₀ ≤ ν ∧ Valid ν advice) (proof : HasProof V U ⟨ν, self ν, advice, i⟩) :
    ValidStep V U Compressible ⟨ν, self ν, advice, i⟩ := ((large ν valid.1).1 _).2 (proof.sound V U valid.2)
  -- If the previous value has a proof, then the prover compresses the counter and proves that the step is valid.
  have extend := (compress.comp (fun x : Link a => ⟨x.1, x.2.2.2.matrix⟩) (by checkable) fun _ => rfl).and
    (proves V U ha) |>.comp (fun x : Σ x : Σ ν, Advice (a ν) ν, Counter x.1 => ⟨x.1.1, self x.1.1, x.1.2, x.2⟩)
      (by checkable) fun _ => rfl
  -- Whether a value has a proof is an NP question,
  have : InNP (HasProof V U) := (hasProof_small V U ha le).inNP (d.m_small.comp Sigma.fst)
  -- so unless the prover aborts, every value has one.
  have all : OrAborts Hard fun x : Σ ν, Advice (a ν) ν =>
      ν₀ ≤ x.1 ∧ Valid x.1 x.2 → ∀ i, HasProof V U ⟨x.1, self x.1, x.2, i⟩ :=
    .counter_induction (by checkable) (by checkable) (by checkable) (fun _ valid _ proof => (sound valid proof).2) <|
      extend.mono fun _ ⟨compressed, prove⟩ valid follows =>
        prove (((large _ valid.1).1 _).1 ⟨compressed, follows⟩) valid.2
  -- Then every matrix can be compressed, which is absurd.
  refine ⟨ν₀, all.mono fun x all le valid => ?_⟩
  obtain ⟨M, rigid⟩ := (large x.1 le).2
  obtain ⟨i, rfl⟩ := Counter.matrix_bijective.2 M
  exact rigid (sound ⟨le, valid⟩ (all ⟨le, valid⟩ i)).1

end RigidMatrices
