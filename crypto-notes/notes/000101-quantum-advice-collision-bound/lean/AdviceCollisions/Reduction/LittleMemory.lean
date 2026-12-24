import AdviceCollisions.Memory.Compression
import AdviceCollisions.Memory.Environment
import AdviceCollisions.Reduction.Runs

/-!
# Many runs fit in little memory (Section 3.1, and Step 6 of Section 5.2)

The adversary may have any amount of working memory. But one run makes only about `T` queries, so it can be compressed into about
`T` qubits in addition to the advice (Lemma 5.3). The advice is the only thing that the runs pass to one another, so they can all
use the same qubits. The `k` runs therefore fit in about `S + T` qubits, however large `k` is.
-/

noncomputable section
namespace AdviceCollisions
open Shared.Quantum Cryptography Memory
variable {X Y V Block Short : Type} {S T L k ℓ : ℕ}

/-! ## Checking a collision -/

theorem hasQueries_tableOf (shorten : Block → Short) (x : V × Block) :
    HasQueries (fun f : Position V Short L k → Option V => tableOf shorten f x) L :=
  ((HasQueries.pi fun i => .query (.inl ((x.1, shorten x.2), i) : Position V Short L k)).map Fin.findSome?).mono (by simp)

variable {table : (X → Y) → V × Block → Option V}

theorem hasQueries_walk (entries : ∀ x, HasQueries (table · x) L) (v : V) (message : List Block) :
    HasQueries (fun f => walk (table f) v message) (L * message.length) := by
  induction message generalizing v with
  | nil => exact .const (some v)
  | cons m rest ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (entries (v, m)).bind (g := fun next f => next.bind fun v => walk (table f) v rest)
      fun | none => .const none | some v => ih v

theorem hasQueries_shows (entries : ∀ x, HasQueries (table · x) L) (tag : Block → Bool) (salt : V)
    (messages : List Block × List Block) : HasQueries (fun f => Shows T (table f) tag salt messages) (L * T + L * T) := by
  by_cases short : messages.1.length ≤ T ∧ messages.2.length ≤ T
  · have first := (hasQueries_walk entries salt messages.1).mono (Nat.mul_le_mul_left L short.1)
    have second := (hasQueries_walk entries salt messages.2).mono (Nat.mul_le_mul_left L short.2)
    exact (first.bind fun a => second.map fun b => messages.1.map tag ≠ messages.2.map tag ∧ ∃ v, a = some v ∧ b = some v).congr
      fun f => propext ⟨fun h => ⟨short.1, short.2, h.1, h.2⟩, fun h => ⟨h.different, h.same_end⟩⟩
  · exact (HasQueries.const False).congr fun f => (eq_false fun h => short ⟨h.first_length, h.second_length⟩).symm

/-! ## The runs -/

variable [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block]

/-- If an entry of the table takes `L` positions, then a run takes `8 L T` queries: `2 L T` forward, `4 L T` for the check, and
`2 L T` backward. -/
theorem Adversary.isBranch_run [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] (A : Adversary V Block S T)
    (entries : ∀ x, HasQueries (table · x) L) (filler : V × Block → V) (tag : Block → Bool) (salt : V) :
    IsBranch inputOracle (8 * L * T) fun f => A.run (table f) filler tag salt := by
  classical
  have oracle : IsBranch inputOracle (2 * L) fun f => standardOracle (fill (table f) filler) :=
    isBranch_standardOracle fun x => (entries x).map fun entry => entry.getD (filler x)
  have forward := (oracle.simulate (A.algorithm salt)).mono (Nat.mul_le_mul_right _ (A.queries_le salt))
  have check := isBranch_proj fun z : A.Output × (A.algorithm salt).Discarded =>
    hasQueries_shows (T := T) entries tag salt (A.messages z.1)
  have backward := forward.conjTranspose conjTranspose_inputOracle
  exact ((backward.mul check).mul forward).mono (le_of_eq (by ring))

variable [Fintype Short] [DecidableEq Short]

/-- **The `k` runs make about `k T` queries, but fit in about `S + T` qubits.** -/
theorem Adversary.isAmplitude_runs (A : Adversary V Block S T) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hℓ : 8 * Fintype.card (Position V Short L k) * Fintype.card V ≤ 2 ^ ℓ) (shorten : Block → Short) (filler : V × Block → V)
    (tag : Short → Bool) (z : Fin S → Bool) :
    IsAmplitude (k * (32 * L * T)) (2 ^ (S + 128 * ℓ * L * T))
      fun f : Position V Short L k → Option V => A.runs shorten filler tag f z z := by
  have LT_pos : 1 ≤ L * T := Nat.mul_pos hL hT
  -- The adversary can prepare a query, so there is at least one block and hence one position.
  obtain ⟨⟨⟨v, block⟩, -⟩, -⟩ := ((A.algorithm 0).prepare_isIsometry.isState_mulVec (isState_ket z)).nonempty
  have : Nonempty (Position V Short L k) := ⟨.inl ((v, shorten block), ⟨0, hL⟩)⟩
  -- The query register has at most `ℓ` qubits.
  have register : Fintype.card (Position V Short L k × Bool × Option (Option V)) ≤ 2 ^ ℓ := by
    have answers : Fintype.card (Bool × Option (Option V)) ≤ 8 * Fintype.card V := by
      have := Fintype.card_pos (α := V)
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_option]
      omega
    exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ answers).trans (Eq.trans_le (by ring) hℓ))
  -- A run first reads its salt.
  have one_run (i : Fin k) : IsBranch inputOracle (32 * L * T) fun f : Position V Short L k → Option V =>
      (f (.inr i)).elim 0 (A.run (tableOf shorten f) filler (tag ∘ shorten)) := by
    refine (IsBranch.read (X := Position V Short L k) (Y := Option V) (.inr i) (t := 8 * L * T)
      (E := fun salt f => salt.elim 0 (A.run (tableOf shorten f) filler (tag ∘ shorten))) ?_).mono (by linarith)
    rintro (_ | salt)
    · exact (IsBranch.const (C := 0) (Matrix.opNorm_zero.trans_le zero_le_one)).mono (Nat.zero_le _)
    · exact A.isBranch_run (hasQueries_tableOf shorten) filler _ salt
  -- Compress each run, and let them follow one another in the same workspace.
  have compressed (i : Fin k) := (one_run i).fits.mono (D' := 2 ^ S * (2 ^ ℓ) ^ (2 * (32 * L * T)))
    (Nat.mul_le_mul (by simp) (Nat.pow_le_pow_left register _))
  refine ((Fits.prod compressed).isAmplitude (by positivity) z z).mono le_rfl ((Nat.mul_le_mul_right _ register).trans ?_)
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_left ℓ LT_pos, Nat.zero_le ℓ])

end AdviceCollisions
