import RigidMatrices.Chain.Compressible
import RigidMatrices.Halving.Advice
import RigidMatrices.Halving.Proofs

/-!
# A verifier by repeated halving

If one round can halve any system of matrix equations, then there is a verifier, and by the counting argument the prover
aborts. This is Section 9 of the paper.

* `Halving/System.lean` and `Halving/Reduction.lean` define invariant systems and halving reductions.
* `Halving/Initial.lean` turns constraints on bits into such a system, which is larger by a factor `2 ^ O(√ν)`.
* `Halving/Proofs.lean` overcomes that factor by `O(√ν)` rounds, and `Halving/Last.lean` solves the system that remains.
* `Halving/Advice.lean` passes the precomputed tables along the chain of proofs.
-/

noncomputable section

namespace RigidMatrices.HalvingReduction

variable {K F : Type} [Field K] [Fintype K] [Data F] {Hard : ℕ → ∀ n, Square n F → Prop} (H : HalvingReduction K)

/-! ## The advice -/

attribute [checkable] valid_inNP

/-- The number of matrices that the tables take up. -/
def adviceLength (ν : ℕ) : ℕ := Tables.space K H.φ (H.c * (ν + 1))

/-- The advice holds valid tables. -/
def ValidAdvice {ν : ℕ} (advice : Advice (H.adviceLength ν) ν) : Prop :=
  ∃ (n : Fin (H.c * (ν + 1))) (T : Tables K H.φ (2 ^ ν) (n + 1)), T.StoredIn advice ∧ H.Valid T

theorem exists_validAdvice {ν : ℕ} (divides : 33 ∣ ν) : ∃ advice, H.ValidAdvice (ν := ν) advice := by
  obtain ⟨_ | n, T, pos, few, valid⟩ := H.exists_valid ν divides
  · omega
  · exact (T.exists_storedIn _).imp fun _ stored => ⟨⟨n, few⟩, T, stored, valid⟩

variable {H}

/-- Whatever tables the verifier finds in valid advice are valid. -/
theorem ValidAdvice.valid {ν : ℕ} {advice} (h : H.ValidAdvice advice) {n : ℕ} {T : Tables K H.φ (2 ^ ν) n}
    (stored : T.StoredIn advice) : H.Valid T :=
  have ⟨n', _, stored', valid⟩ := h
  (congrArg (fun z => H.Valid z.2) (stored'.unique n'.2 stored)).mp valid

/-! ## The verifier -/

namespace Start

variable {A q : ℕ} (I : H.Start A q)

include I in
theorem sqrt_lt_unit (ν : ℕ) : ν.sqrt < (H.sizes A).unit ν :=
  Nat.le_mul_of_pos_left _ (by have := I.many_rounds; have := H.pos; dsimp only; omega)

include I in
theorem margin_le (ν : ℕ) : margin ν ≤ (H.sizes A).m ν := by
  have := I.sqrt_lt_unit ν
  simp only [Rounds.m, margin]
  omega

/-- The verifier is smaller than the stacks that it checks. -/
abbrev dimensions : Dimensions where
  m := (H.sizes A).m
  μ := (H.sizes A).μ
  m_known := by checkable
  μ_known := by checkable
  μ_small := by checkable
  room ν := by have := I.sqrt_lt_unit ν; simp only [Rounds.m, Rounds.μ, margin]; omega

/-- The verifier reads the tables from the advice, and checks a proof by repeated halving. -/
def Accepts {ν : ℕ} (advice : Advice (H.adviceLength ν) ν) (s : BitSystem ((H.sizes A).μ ν) ν (2 ^ margin ν)) : Prop :=
  ∃ n T, T.StoredIn advice ∧ I.HasProof ⟨ν, n, T, s⟩

variable (H A) in
/-- The input of the verifier, followed by its guesses of the number of places and of the tables. -/
abbrev Guessed : Type :=
  Σ y : Σ x : Σ ν : ℕ, Advice (H.adviceLength ν) ν × BitSystem ((H.sizes A).μ ν) ν (2 ^ margin ν),
    Fin (H.c * (x.1 + 1)), Tables K H.φ (2 ^ y.1.1) (y.2 + 1)

/-- From here on, the advice is not needed. -/
abbrev Guessed.instance (z : Guessed H A) : H.Instance A := ⟨z.1.1.1, z.1.2, z.2, z.1.1.2.2⟩

/-- **Halving reductions give a verifier** (Proposition 9.6). -/
theorem exists_verifier (char : (q : K) = 0) (decomposes : Decomposes K Hard H.c) :
    ∃ ν₀, Nonempty (Verifier Hard q I.dimensions fun ν advice => H.ValidAdvice (ν := ν) advice ∧ ν₀ ≤ ν) := by
  obtain ⟨ν₀, prover⟩ := I.prover char decomposes
  refine ⟨ν₀, fun x => I.Accepts x.2.1 x.2.2, ?small, ?sound, ?complete⟩
  case small =>
    have proof := (I.hasSize_hasProof char).comp Guessed.instance (by checkable)
    exact .guess (by checkable) <| .guess (by checkable) <| .and (.of_checkable (by checkable)) proof
  case sound => exact fun x valid ⟨_, _, stored, proof⟩ => proof.sound I (valid.1.valid stored)
  case complete =>
    have prover := prover.comp Guessed.instance (by checkable) fun _ => rfl
    simp only [and_imp]
    refine .search (by checkable) (by checkable) (.search (by checkable) (by checkable) (prover.mono ?_))
    exact fun _ proves ⟨stored, valid⟩ large satisfiable => ⟨_, _, stored, proves large valid satisfiable⟩

end Start

/-- **If systems can be halved, the prover aborts** (Corollary 9.7), at all large `ν` that are multiples of 33. -/
theorem aborts (H : HalvingReduction K) : ∃ c > 0, ∀ {F : Type} [Data F] {Hard : ℕ → ∀ n, Square n F → Prop},
    Decomposes K Hard c → ∃ ν₀, OrAborts Hard fun ν : ℕ => ν₀ ≤ ν → ¬33 ∣ ν := by
  obtain ⟨q, _⟩ := CharP.exists K
  have char : (q : K) = 0 := CharP.cast_eq_zero K q
  obtain ⟨A, ⟨I⟩⟩ := H.exists_start q
  obtain ⟨c, enough, rare⟩ : ∃ c, H.c ≤ c ∧ 4 * Fintype.card K ≤ c := ⟨_, le_max_left .., le_max_right ..⟩
  refine ⟨c, H.pos.2.trans_le enough, fun {F _ Hard} decomposes => ?_⟩
  -- There is a verifier,
  obtain ⟨ν₁, ⟨V⟩⟩ := I.exists_verifier char fun _ _ M hM => (decomposes M hM).mono fun _ h =>
    h.mono (Nat.div_le_div_left enough H.pos.2) le_rfl
  -- so by the counting argument the prover aborts once it has valid tables,
  obtain ⟨ν₂, aborts⟩ := counting_argument (V := V) (by checkable) (by checkable) I.margin_le
    (hasSize_decomposable char (r := fun ν => 2 ^ ν / c) (s := fun ν => 2 ^ (ν / 33)) (by checkable) (by checkable))
    (decomposes (fun x : Σ ν, BitMatrix ν => zeroOne K x.2) (by checkable)) (eventually_not_decomposable rare)
  -- and the oracle finds these.
  have search : OrAborts Hard fun ν : ℕ => (∃ advice, H.ValidAdvice (ν := ν) advice) → ν₁ ≤ ν → ¬ν₂ ≤ ν :=
    .search (by checkable) (by checkable) <| aborts.mono fun _ h valid le₁ le₂ => h le₂ ⟨valid, le₁⟩
  exact ⟨ν₁ + ν₂, search.mono fun ν h large divides => h (H.exists_validAdvice divides) (by omega) (by omega)⟩

end RigidMatrices.HalvingReduction
