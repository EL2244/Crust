import NoQuantumKEM.BlackBox.Padding

/-!
# Several schemes side by side

Encrypt one plaintext under several schemes, with independent keys. The decryptions are then independent. By the hybrid
argument, the advantage of an adversary is a sum of advantages against the single schemes.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker ComplexOrder

variable {L s t q r : ℕ}

/-! ## Two algorithms -/

section
variable {In α β γ : Type} [Fintype In] [DecidableEq In] [Nonempty In] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Discard the input, and output `a`. -/
def constant (a : α) : {A : QueryChannel (QueryUpTo L) In α //
    A.queries ≤ 0 ∧ ∀ F, A.run (oracleOf F) = fun ρ => ρ.trace • ketbra (ket a) (ket a)} :=
  Classical.indefiniteDescription _ <|
    Costs.exists_run_eq (L := L) (StateCosts.replace (.const (isState_ket a).isDensity))

/-- Run two algorithms, and arrange their outputs by `e`. -/
def both [Nonempty α] (A : QueryChannel (QueryUpTo L) Unit α) (B : QueryChannel (QueryUpTo L) Unit β) (e : γ ≃ α × β) :
    {C : QueryChannel (QueryUpTo L) Unit γ // C.queries ≤ A.queries + B.queries ∧
      ∀ F, C.run (oracleOf F) 1 = (A.run (oracleOf F) 1 ⊗ₖ B.run (oracleOf F) 1).submatrix e e} :=
  Classical.indefiniteDescription _ <| by
    obtain ⟨C, queries, run⟩ := (((costs_unpadded (A := A) le_rfl).andThen
      (stateCosts_unpadded (A := B) le_rfl).append).map (isChannel_submatrix e)).exists_run_eq
    exact ⟨C, queries, fun F => by simp only [run, unpadded_padded]⟩

end

namespace Encryption
variable (E E' : Encryption (QueryUpTo L))

/-! ## Two schemes -/

/-- Both schemes generate keys, and both encrypt the plaintext. We choose the decryption algorithm later. -/
abbrev pair : Encryption (QueryUpTo L) where
  PublicKey := ⟨E.PublicKey × E'.PublicKey⟩
  SecretKey := ⟨E.SecretKey × E'.SecretKey⟩
  Ciphertext := ⟨E.Ciphertext × E'.Ciphertext⟩
  gen := (both E.gen E'.gen (.prodProdProdComm ..)).1
  enc pk m := (both (E.enc pk.1 m) (E'.enc pk.2 m) (.refl _)).1
  dec _ := (constant false).1

theorem stateWith_pair (F : LengthPreserving) (pk : E.PublicKey × E'.PublicKey) :
    stateWith (E.pair E').gen (oracleOf F) pk =
      stateWith E.gen (oracleOf F) pk.1 ⊗ₖ stateWith E'.gen (oracleOf F) pk.2 :=
  congrArg (branch · pk) ((both E.gen E'.gen (.prodProdProdComm ..)).2.2 F)

theorem enc_pair (F : LengthPreserving) (pk : E.PublicKey × E'.PublicKey) (m : Bool) :
    ((E.pair E').enc pk m).run (oracleOf F) 1 =
      (E.enc pk.1 m).run (oracleOf F) 1 ⊗ₖ (E'.enc pk.2 m).run (oracleOf F) 1 :=
  (both (E.enc pk.1 m) (E'.enc pk.2 m) (.refl _)).2.2 F

theorem trace_secretKey (F : LengthPreserving) (pk : E.PublicKey) :
    (stateWith E.gen (oracleOf F) pk).trace = probOf E.gen (oracleOf F) pk := by
  rw [← trace_stateWith, ofReal_re_trace (posSemidef_stateWith E.gen (isUnitary_oracleOf F) pk)]

theorem challenge_pair (F : LengthPreserving) (m : Bool) :
    (E.pair E').challenge (oracleOf F) m = (E.challenge (oracleOf F) m ⊗ₖ E'.challenge (oracleOf F) m).submatrix
      (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _) := by
  have independent (pk : E.PublicKey × E'.PublicKey) : probOf (E.pair E').gen (oracleOf F) pk =
      probOf E.gen (oracleOf F) pk.1 * probOf E'.gen (oracleOf F) pk.2 := by
    rw [← trace_stateWith, stateWith_pair, trace_kronecker, trace_secretKey, trace_secretKey, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  refine Matrix.ext fun ⟨⟨p, p'⟩, c⟩ ⟨⟨k, k'⟩, d⟩ => ?_
  rw [challenge, controlled_apply, independent, enc_pair]
  by_cases p = k <;> by_cases p' = k' <;> simp [challenge, controlled_apply, *, mul_mul_mul_comm]

/-- With `q` queries, the holder of the secret key can turn an encryption of `m` into a bit with the law `μ F m`. -/
def CanOutput (μ : LengthPreserving → Bool → Law Bool) (q : ℕ) : Prop :=
  ∃ dec : E.PublicKey → QueryChannel (QueryUpTo L) (E.SecretKey × E.Ciphertext) Bool, (∀ pk, (dec pk).queries ≤ q) ∧
    ∀ F m b, (μ F m).mass b =
      ∑ pk, (dec pk).prob (oracleOf F) (stateWith E.gen (oracleOf F) pk ⊗ₖ (E.enc pk m).run (oracleOf F) 1) (· = b)

/-- How much better than a coin the adversary guesses. -/
def advantage (A : QueryChannel (QueryUpTo L) E.Challenge Bool) (F : LengthPreserving) : ℝ :=
  E.guessProb (oracleOf F) (A.run (oracleOf F)) - 1 / 2

variable {E E'}

theorem SizeAtMost.pair (size : E.SizeAtMost s) (size' : E'.SizeAtMost t) : (E.pair E').SizeAtMost (s + t) where
  gen := (both ..).2.1.trans (add_le_add size.gen size'.gen)
  enc _ _ := (both ..).2.1.trans (add_le_add (size.enc _ _) (size'.enc _ _))
  dec _ := (constant _).2.1.trans (Nat.zero_le _)
  lengths := by
    obtain keys | query := size.lengths
    · refine size'.lengths.imp (fun keys' => ?_) (·.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left t s)))
      simpa only [Fintype.card_prod, pow_add] using ⟨Nat.mul_le_mul keys.1 keys'.1, Nat.mul_le_mul keys.2 keys'.2⟩
    · exact .inr (query.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right s t)))

/-- Decrypt the first ciphertext, and let the result decide what to do with the second. -/
theorem CanOutput.bind {μ : LengthPreserving → Bool → Law Bool} {ν : Bool → LengthPreserving → Bool → Law Bool}
    (first : E.CanOutput μ s) (second : ∀ a, E'.CanOutput (ν a) t) :
    (E.pair E').CanOutput (fun F m => (μ F m).bind (ν · F m)) (s + t) := by
  obtain ⟨dec, queries, outputs⟩ := first
  choose dec' queries' outputs' using second
  let regroup := Equiv.prodProdProdComm E.SecretKey E.Ciphertext E'.SecretKey E'.Ciphertext
  choose whole total run using fun pk : E.PublicKey × E'.PublicKey => Costs.exists_run_eq <|
    (((costs_unpadded (queries pk.1)).onLeft _).comap (isChannel_submatrix regroup)).bind fun a =>
      costs_unpadded (queries' a pk.2)
  refine ⟨whole, total, fun F m b => ?_⟩
  simp only [Law.mass_bind, Law.ex_eq_sum_mass, outputs, outputs', sum_mul_sum,
    ← Fintype.sum_prod_type' (α₁ := E.PublicKey)]
  refine sum_comm.trans (sum_congr rfl fun pk _ => ?_)
  have unitary := isUnitary_oracleOf F (L := L)
  have regrouped (sk sk' c c') :
      ((sk ⊗ₖ sk') ⊗ₖ (c ⊗ₖ c') : Op _).submatrix regroup regroup = (sk ⊗ₖ c) ⊗ₖ (sk' ⊗ₖ c') :=
    Matrix.ext fun _ _ => mul_mul_mul_comm ..
  have linear := ((dec pk.1).isChannel_run unitary).hasKraus
  have positive := linear.posSemidef <| Matrix.PosSemidef.kronecker (posSemidef_stateWith E.gen unitary pk.1)
    (((E.enc pk.1 m).isChannel_run unitary).isDensity isDensity_unit).posSemidef
  rw [stateWith_pair, enc_pair, QueryChannel.prob, run, expectation_sum_right]
  refine sum_congr rfl fun a _ => ?_
  rw [unpadded_padded, regrouped, linear.onLeft_kronecker, branch_kronecker,
    ← Complex.conj_eq_iff_re.1 (positive.isHermitian.apply a a), Complex.coe_smul, ← QueryChannel.prob, prob_smul]
  simp [QueryChannel.prob, expectation_proj]

/-- An adversary can make a challenge of its own. -/
theorem SizeAtMost.stateCosts_challenge (size : E.SizeAtMost s) (m : Bool) :
    StateCosts (fun H => E.challenge (unpadded H) m) (2 * s) := by
  have each (pk : E.PublicKey) := StateCosts.replace (In := E.SecretKey) <|
    (stateCosts_unpadded (size.enc pk m)).andThen (StateCosts.prepend (.const (isState_ket pk).isDensity))
  refine (((stateCosts_unpadded size.gen).andThen (Costs.cases each)).mono (by omega)).congr fun H => ?_
  have keys (pk) : (branch (E.gen.run (unpadded H) 1) pk).trace = probOf E.gen (unpadded H) pk := E.trace_secretKey _ pk
  refine Matrix.ext fun c c' => ?_
  by_cases same : c.1 = c'.1 <;>
    simp [keys, Matrix.sum_apply, challenge, controlled_apply, ketbra_apply, ket_apply, same]

/-- **The hybrid argument.** Between two encryptions of 0 and two of 1 lies an encryption of 0 beside one of 1. -/
theorem exists_hybrids (size : E.SizeAtMost s) (size' : E'.SizeAtMost t)
    (A : QueryChannel (QueryUpTo L) (E.pair E').Challenge Bool) :
    ∃ B B', (∀ F, (E.pair E').advantage A F = E.advantage B F + E'.advantage B' F) ∧
      B.queries ≤ 2 * t + A.queries ∧ B'.queries ≤ 2 * s + A.queries := by
  have attack := (costs_unpadded (A := A) le_rfl).comap
    (isChannel_submatrix (Equiv.prodProdProdComm E.PublicKey E'.PublicKey E.Ciphertext E'.Ciphertext))
  obtain ⟨B, queries, run⟩ := ((size'.stateCosts_challenge true).append.andThen attack).exists_run_eq
  obtain ⟨B', queries', run'⟩ := ((size.stateCosts_challenge false).prepend.andThen attack).exists_run_eq
  refine ⟨B, B', fun F => ?_, queries, queries'⟩
  have between := (((size.stateCosts_challenge false).andThen (size'.stateCosts_challenge true).append).andThen
    attack).isDensity (padded L F)
  have total := ((isPOVM_proj fun b : Bool => b).sum_expectation _).trans between.re_trace
  simp only [Fintype.sum_bool, unpadded_padded] at total
  simp only [advantage, guessProb, ex_unif_bool, challenge_pair, run, run', unpadded_padded]
  linarith

/-! ## Many schemes -/

/-- No schemes at all. -/
abbrev empty (L : ℕ) : Encryption (QueryUpTo L) :=
  ⟨⟨Unit⟩, ⟨Unit⟩, ⟨Unit⟩, (constant ((), ())).1, fun _ _ => (constant ()).1, fun _ => (constant false).1⟩

theorem size_empty : (empty L).SizeAtMost 0 :=
  ⟨(constant _).2.1, fun _ _ => (constant _).2.1, fun _ => (constant _).2.1, .inl ⟨le_rfl, le_rfl⟩⟩

theorem canOutput_empty (b : Bool) : (empty L).CanOutput (fun _ _ => .pure b) 0 :=
  ⟨fun _ => (constant b).1, fun _ => (constant b).2.1, fun F _ b' => by
    cases b <;> cases b' <;> simp [Law.mass_pure, QueryChannel.prob, stateWith, (constant _).2.2 F, expectation_proj,
      Matrix.trace, branch_apply, ketbra_apply, ket_apply]⟩

theorem advantage_empty (A : QueryChannel (QueryUpTo L) (empty L).Challenge Bool) (F : LengthPreserving) :
    (empty L).advantage A F = 0 := by
  have answer :=
    (A.isChannel_run (isUnitary_oracleOf F)).isDensity (((size_empty (L := L)).challenge_ofDegree true).isDensity F)
  have total := ((isPOVM_proj fun b : Bool => b).sum_expectation _).trans answer.re_trace
  rw [Fintype.sum_bool] at total
  rw [advantage, guessProb, ex_unif_bool, show (empty L).challenge _ false = (empty L).challenge _ true from rfl]
  linarith

/-- The schemes `E i` side by side. Any function of their decryptions can be computed, and an advantage against all of
them is a sum of advantages against one. -/
theorem exists_sideBySide (E : Fin r → Encryption (QueryUpTo L)) (size : ∀ i, (E i).SizeAtMost s)
    {μ : Fin r → LengthPreserving → Bool → Law Bool} (decrypts : ∀ i, (E i).CanOutput (μ i) s) :
    ∃ all : Encryption (QueryUpTo L), all.SizeAtMost (r * s) ∧
      (∀ rule, all.CanOutput (fun F m => (Law.pi (μ · F m)).map rule) (r * s)) ∧
      ∀ A, ∃ B : ∀ i, QueryChannel (QueryUpTo L) (E i).Challenge Bool,
        (∀ F, all.advantage A F = ∑ i, (E i).advantage (B i) F) ∧ ∀ i, (B i).queries ≤ 2 * (r * s) + A.queries := by
  induction r with
  | zero =>
    simp only [zero_mul, Law.pi_of_isEmpty _ fun _ => false]
    exact ⟨empty L, size_empty, fun _ => canOutput_empty _, fun A => ⟨(·.elim0), by simp [advantage_empty], (·.elim0)⟩⟩
  | succ r ih =>
    obtain ⟨rest, size', decrypts', secure⟩ := ih (E ·.succ) (size ·.succ) (decrypts ·.succ)
    rw [show (r + 1) * s = s + r * s by ring]
    refine ⟨(E 0).pair rest, (size 0).pair size', fun rule => ?_, fun A => ?_⟩
    · simp only [Law.pi_finCons]
      exact (decrypts 0).bind fun a => decrypts' fun votes => rule (Fin.cons a votes)
    · obtain ⟨first, A', split, queries, queries'⟩ := exists_hybrids (size 0) size' A
      obtain ⟨others, sum, few⟩ := secure A'
      refine ⟨Fin.cons first others, fun F => by simp [Fin.sum_univ_succ, split, sum], Fin.cases ?_ fun i => ?_⟩
      · exact queries.trans (by omega)
      · exact (few i).trans (by omega)

end Encryption

end NoQuantumKEM
