import ThreeXors.PostQuantum.ChosenCiphertexts.FewQueries

/-! # In the ideal view, no attacker with few queries wins

A view consists of keys k and of two ciphertexts, one for each message. The challenger recognizes these two, and
decrypts all others with the punctured key. Suppose that the two ciphertexts are interchangeable and that neither can be
guessed from the rest. Then the attacker almost never asks for one that it has not been given, so the challenger could
use the punctured key throughout. After this change the attacker sees a single ciphertext, whose distribution does not
depend on the message. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Matrix Complexity Cryptography Shared.Quantum Shared.Quantum.Interactive

variable {G : Set QGate} {p c S : ℕ} (A : CCAAttacker G p c)

/-- Decryption from a view: `ct m` decrypts to m, and `dec` handles all other ciphertexts. -/
def decryptWith (ct : F2 → Str c) (dec : Str c → Option F2) (y : Str c) : Option F2 :=
  if y = ct 0 then some 0 else if y = ct 1 then some 1 else dec y

/-- The probability that message number b is m and that the output is 1, if the challenge is y and the two stages have
the oracles O₁ and O₂. -/
def acceptsMessage (b m : F2) (pk : Str p) (O₁ : Str c → Option F2) (y : Str c) (O₂ : Str c → Option F2) : ℝ :=
  A.firstStage pk O₁ fun messages ψ => if messages b = m then A.secondStage y O₂ ψ else 0

variable (unitary : UnitaryGates G)
include unitary

/-- The game splits into two cases, by the message that is encrypted. -/
theorem playWith_eq_sum (b : F2) (pk : Str p) (ct : F2 → Str c) (dec : Str c → Option F2) :
    A.playWith b pk ct dec = ∑ m, acceptsMessage A b m pk dec (ct m) (rejecting (ct m) dec) := by
  obtain ⟨I, _, messages, φ, -, run⟩ := A.exists_branches_firstStage unitary pk dec
  simp only [CCAAttacker.playWith, acceptsMessage, run]
  rw [Finset.sum_comm]
  simp

variable (start : IsState A.start) (size : A.size ≤ S)
include start size

/-- The queries of the first stage have a total weight of at most S. The weights do not depend on the challenge or on
the second oracle. -/
theorem rarelyAsks_firstStage (b m : F2) (pk : Str p) (O : Str c → Option F2) :
    RarelyAsks O (fun (later : Str c × (Str c → Option F2)) O₁ => acceptsMessage A b m pk O₁ later.1 later.2) S := by
  have within (later : Str c × (Str c → Option F2)) : WithinBranch fun ψ =>
      measureBits A.messages ψ fun messages φ => if messages b = m then A.secondStage later.1 later.2 φ else 0 :=
    withinBranch_measureBits A.messages fun messages φ => by
      by_cases h : messages b = m
      · simpa only [ite_eq_left h] using A.withinBranch_secondStage unitary later.1 later.2 φ
      · simpa only [ite_eq_right h] using And.intro (le_refl (0 : ℝ)) (normSq_nonneg φ)
  refine (rarelyAsks_runSteps unitary O within A.choose (writeBits A.key pk *ᵥ A.start)).mono ?_
  rw [normSq_writeBits, start.normSq_eq, mul_one, Nat.cast_le]
  rw [CCAAttacker.size] at size
  omega

/-- For a fixed challenge, the queries of the second stage have a total weight of at most S. -/
theorem rarelyAsks_secondStage (b m : F2) (pk : Str p) (O₁ : Str c → Option F2) (y : Str c) (O : Str c → Option F2) :
    RarelyAsks O (fun (_ : Unit) O₂ => acceptsMessage A b m pk O₁ y O₂) S := by
  -- Add up the weights of the second stage over the branches of the first.
  obtain ⟨I, _, messages, φ, total, run⟩ := A.exists_branches_firstStage unitary pk O₁
  have branch (i : I) : RarelyAsks O (fun (_ : Unit) O₂ => if messages i b = m then A.secondStage y O₂ (φ i) else 0)
      (A.guess.length * normSq (φ i)) := by
    by_cases h : messages i b = m
    · simp only [ite_eq_left h]
      rw [← normSq_writeBits A.challenge y]
      exact rarelyAsks_runSteps unitary O (rest := fun _ ψ => outcomeProb ψ fun z => z A.output = true)
        (fun _ ψ => ⟨outcomeProb_nonneg ψ _, outcomeProb_le_normSq ψ _⟩) A.guess _
    · simp only [ite_eq_right h]
      exact .const (fun _ => 0) (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _))
  simp only [acceptsMessage, run]
  refine (RarelyAsks.sum branch).mono ?_
  rw [← Finset.mul_sum, total, start.normSq_eq, mul_one, Nat.cast_le]
  rw [CCAAttacker.size] at size
  omega

variable {K : Type} [Fintype K] (pk : K → Str p) (dec : K → Str c → Option F2) {η : ℝ}

/-- The oracle O agrees with the punctured key except at the challenge y and at its twin y', and neither can be guessed
from the other. Then the attacker does not notice if the punctured key replaces O. -/
theorem punctured_key_suffices {Ω : Type} (μ : Law Ω) (k : Ω → K) (y y' : Ω → Str c) (O : Ω → Str c → Option F2)
    (agrees : ∀ ω x, x ≠ y ω → x ≠ y' ω → O ω x = dec (k ω) x)
    (hard : ∀ guess : K × Str c → Str c, (μ.pr fun ω => guess (k ω, y' ω) = y ω) ≤ η)
    (hard' : ∀ guess : K × Str c → Str c, (μ.pr fun ω => guess (k ω, y ω) = y' ω) ≤ η) (b m : F2) :
    |(μ.ex fun ω => acceptsMessage A b m (pk (k ω)) (O ω) (y ω) (rejecting (y ω) (O ω))) -
      μ.ex fun ω => acceptsMessage A b m (pk (k ω)) (dec (k ω)) (y ω) (rejecting (y ω) (dec (k ω)))| ≤ 3 * (S * η) := by
  choose w₁ nonneg₁ total₁ change₁ using fun k => rarelyAsks_firstStage A unitary start size b m (pk k) (dec k)
  choose w₂ nonneg₂ total₂ change₂ using fun z : K × Str c =>
    rarelyAsks_secondStage A unitary start size b m (pk z.1) (dec z.1) z.2 (rejecting z.2 (dec z.1))
  -- The first stage may ask for y or y', and the second for y'.
  refine (μ.abs_ex_sub_le (e := fun ω => w₁ (k ω) (y ω) + w₁ (k ω) (y' ω) + w₂ (k ω, y ω) (y' ω)) fun ω => ?_).trans ?_
  · have first := change₁ (k ω) (y ω, rejecting (y ω) (O ω)) (O ω) {y ω, y' ω} fun x hx => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact agrees ω x hx.1 hx.2
    have second := change₂ (k ω, y ω) () (rejecting (y ω) (O ω)) {y' ω} fun x hx =>
      ite_congr rfl (fun _ => rfl) fun ne => agrees ω x ne fun e => hx (Finset.mem_singleton.2 e)
    have pair : ∑ x ∈ {y ω, y' ω}, w₁ (k ω) x ≤ w₁ (k ω) (y ω) + w₁ (k ω) (y' ω) := by
      by_cases h : y ω = y' ω
      · simpa [h] using nonneg₁ (k ω) (y' ω)
      · exact (Finset.sum_pair h).le
    rw [Finset.sum_singleton] at second
    exact (abs_sub_le _ _ _).trans (add_le_add (first.trans pair) second)
  · -- Each of the three weights is taken at a point that cannot be guessed from what determines the weights.
    have asks_y := ex_weight_le μ (fun ω => (k ω, y' ω)) y hard (weight := fun z => w₁ z.1) S.cast_nonneg
      (fun z => nonneg₁ z.1) fun z => total₁ z.1
    have asks_twin := ex_weight_le μ (fun ω => (k ω, y ω)) y' hard' (weight := fun z => w₁ z.1) S.cast_nonneg
      (fun z => nonneg₁ z.1) fun z => total₁ z.1
    have asks_later := ex_weight_le μ (fun ω => (k ω, y ω)) y' hard' S.cast_nonneg nonneg₂ total₂
    dsimp only at asks_y asks_twin
    rw [Law.ex_add, Law.ex_add]
    linarith

/-- **The ideal game is secure** against every attacker with S queries. -/
theorem ideal_view_is_secure (ideal : Law (K × (F2 → Str c)))
    (interchangeable : (ideal.map fun v => (v.1, fun m => v.2 (m + 1))) = ideal)
    (unguessable : ∀ guess : K × Str c → Str c, (ideal.pr fun v => guess (v.1, v.2 0) = v.2 1) ≤ η) :
    |(ideal.ex fun v => A.playWith 0 (pk v.1) v.2 (decryptWith v.2 (dec v.1))) -
      ideal.ex fun v => A.playWith 1 (pk v.1) v.2 (decryptWith v.2 (dec v.1))| ≤ 12 * (S * η) := by
  -- By symmetry, the first ciphertext cannot be guessed from the second either.
  have swap (f : K → Str c → Str c → ℝ) : (ideal.ex fun v => f v.1 (v.2 1) (v.2 0)) =
      ideal.ex fun v => f v.1 (v.2 0) (v.2 1) := by
    conv_rhs => rw [← interchangeable]
    simp only [Law.ex_map, zero_add, show (1 + 1 : F2) = 0 by decide]
  have unguessable' (guess : K × Str c → Str c) : (ideal.pr fun v => guess (v.1, v.2 1) = v.2 0) ≤ η := by
    have h := unguessable guess
    rwa [Law.pr_eq, ← swap fun k y y' => if guess (k, y) = y' then 1 else 0, ← Law.pr_eq] at h
  -- In this game the challenge is always the first ciphertext, so b plays no part.
  let blind : ℝ := ideal.ex fun v => A.playWith 0 (pk v.1) (fun _ => v.2 0) (dec v.1)
  -- For each message, switch to the punctured key. For the message 1, then exchange the two ciphertexts.
  have near (b : F2) :
      |(ideal.ex fun v => A.playWith b (pk v.1) v.2 (decryptWith v.2 (dec v.1))) - blind| ≤ 6 * (S * η) := by
    have zero := punctured_key_suffices A unitary start size pk dec ideal (·.1) (·.2 0) (·.2 1)
      (fun v => decryptWith v.2 (dec v.1)) (fun v x h h' => (ite_eq_right h).trans (ite_eq_right h')) unguessable' unguessable b 0
    have one := punctured_key_suffices A unitary start size pk dec ideal (·.1) (·.2 1) (·.2 0)
      (fun v => decryptWith v.2 (dec v.1)) (fun v x h h' => (ite_eq_right h').trans (ite_eq_right h)) unguessable unguessable' b 1
    rw [swap fun k y _ => acceptsMessage A b 1 (pk k) (dec k) y (rejecting y (dec k))] at one
    rw [show blind = ideal.ex fun v => A.playWith b (pk v.1) (fun _ => v.2 0) (dec v.1) from rfl]
    simp only [playWith_eq_sum A unitary, F2.sum_univ, Law.ex_add]
    rw [abs_le] at zero one ⊢
    constructor <;> linarith [zero.1, zero.2, one.1, one.2]
  have far := (abs_sub_le _ blind _).trans (add_le_add (near 0) ((abs_sub_comm _ _).trans_le (near 1)))
  exact far.trans_eq (by ring)

end ThreeXors.PostQuantum
