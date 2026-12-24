import ThreeXors.Background.Arithmetic.CombiningExponentialBounds
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.Probability.UniformPairsAndRestrictions
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RecoveryFromOneBlock

/-! # A distinguisher for sums would list the key (Section 15.6)

A distinguisher with advantage δ may work for only a small fraction of the keys. So we invert for a longer key, made of
2^j ≥ 32/δ independent blocks. Most such keys have a good block, and then an attempt often finds all blocks
(`most_keys_often_found`).

The inverter divides its sheets into batches and makes many attempts on each. This gives a short list of candidates,
which contains the key with probability (7/8)² > 5/8. So if the key stays hidden given the sheets, there is no
distinguisher (`hidden_key_gives_pseudorandom_sums`). -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch Finset Pke.Keys
open Prediction (mul_le_pr_pair)

/-! ## Repetition -/

/-- If at least seven successes are expected among independent trials, then one succeeds with probability 7/8. -/
theorem some_trial_succeeds {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] (E : Ω → Prop)
    (expected : 7 ≤ Fintype.card ι * (unif Ω).pr E) : 7 / 8 ≤ (unif (ι → Ω)).pr fun ω => ∃ i, E (ω i) := by
  have allFail : 1 - ((unif (ι → Ω)).pr fun ω => ∃ i, E (ω i)) = (1 - (unif Ω).pr E) ^ Fintype.card ι := by
    simpa only [← Law.pr_not, not_exists] using pr_unif_forall (ι := ι) (¬E ·)
  have bernoulli := Prediction.one_sub_pow_mul_one_add_le ((unif Ω).pr_nonneg E) (Law.pr_le_one ..) (Fintype.card ι)
  rw [← allFail] at bernoulli
  nlinarith

/-- "Many attempts" in Section 15.6. Suppose that for a fraction γ of the keys, an attempt wins (p, q)-often over the
batch and the coins. Then for some fixed choice of R coin strings for each of B batches, one of the attempts wins with
probability 7γ/8. -/
theorem many_attempts_succeed {K Y C : Type} [Finite K] [Nonempty K] [Finite Y] [Nonempty Y] [Finite C] [Nonempty C]
    {B R : ℕ} {win : K → Y → C → Prop} {γ p q : ℝ} (batches : 14 ≤ B * p) (strings : 1 ≤ R * q)
    (often : γ ≤ (unif K).pr fun x => HoldsOftenOver p q (win x)) :
    ∃ coins : Fin B × Fin R → C,
      γ * (7 / 8) ≤ (unif ((Fin B → Y) × K)).pr fun ω => ∃ l : Fin B × Fin R, win ω.2 (ω.1 l.1) (coins l) := by
  -- First let each batch come with R random coin strings.
  have random : γ * (7 / 8) ≤
      (unif (K × (Fin B → Y × (Fin R → C)))).pr fun ω => ∃ b r, win ω.1 (ω.2 b).1 ((ω.2 b).2 r) := by
    refine mul_le_pr_pair (by norm_num) often fun x goodKey => ?_
    have oneBatch : p * (1 / 2) ≤ (unif (Y × (Fin R → C))).pr fun z => ∃ r, win x z.1 (z.2 r) :=
      mul_le_pr_pair (by norm_num) goodKey fun y useful =>
        Prediction.half_le_pr_some_trial R (win x y) (strings.trans (by gcongr))
    refine some_trial_succeeds (ι := Fin B) (fun z : Y × (Fin R → C) => ∃ r, win x z.1 (z.2 r)) ?_
    grw [Fintype.card_fin, ← oneBatch]
    linarith
  -- Then draw all coin strings at the start, and fix their best value.
  let reorder : (Fin B × Fin R → C) × (Fin B → Y) × K ≃ K × (Fin B → Y × (Fin R → C)) :=
    { toFun := fun (coins, y, x) => (x, fun b => (y b, fun r => coins (b, r)))
      invFun := fun (x, z) => (fun l => (z l.1).2 l.2, fun b => (z b).1, x) }
  rw [← law_bijective reorder.bijective, pr_law, pr_unif_prod] at random
  refine (LocalSamples.exists_ge_mean _ _).imp fun coins best => (random.trans best).trans ?_
  exact Law.pr_mono _ fun ω ⟨b, r, wins⟩ => ⟨(b, r), wins⟩

/-! ## Batches of sheets -/

variable {u j k c m M n ρ E R Λ B R' G : ℕ} {δ : ℝ}

/-- The sheets of one batch are numbered by their use: m c for the predictor of a sum, c M for the XOR lemma, n for the
votes and n for their reference samples. -/
abbrev BatchIndex (c m M n : ℕ) : Type := (Fin m × Fin c) ⊕ (Fin c × Fin M) ⊕ Fin n ⊕ Fin n

/-- A batch with entries in Ω, which are sheets or their outputs, arranged by their use. -/
abbrev BatchOf (Ω : Type) (c m M n : ℕ) : Type := (Fin m → Fin c → Ω) × (Fin c → Fin M → Ω) × (Fin n → Ω × Ω)

/-- Numbered sheets, or their outputs, are the same as B batches. -/
def divideIntoBatches {Ω : Type} : (Fin B × BatchIndex c m M n → Ω) ≃ (Fin B → BatchOf Ω c m M n) where
  toFun z b := (fun l i => z (b, .inl (l, i)), fun i l => z (b, .inr (.inl (i, l))),
    fun r => (z (b, .inr (.inr (.inl r))), z (b, .inr (.inr (.inr r)))))
  invFun y
    | (b, .inl (l, i)) => (y b).1 l i
    | (b, .inr (.inl (i, l))) => (y b).2.1 i l
    | (b, .inr (.inr (.inl r))) => ((y b).2.2 r).1
    | (b, .inr (.inr (.inr r))) => ((y b).2.2 r).2
  left_inv z := by ext ⟨b, _ | _ | _ | _⟩ <;> rfl

/-- What an attempt takes from a batch: the whole sheets for the votes, and from each other sheet the entry at the
pattern t. -/
def batchAtPattern {I Z : Type} (t : I) (y : BatchOf (I → Z) c m M n) :
    (Fin m → Fin c → Z) × (Fin c → Fin M → Z) × (Fin n → (I → Z) × Z) :=
  (fun l i => y.1 l i t, fun i l => y.2.1 i l t, fun r => ((y.2.2 r).1, (y.2.2 r).2 t))

/-- What is taken from a uniform batch is uniform. -/
theorem law_batchAtPattern {I Z : Type} [Finite I] [Finite Z] [Nonempty Z] (t : I) :
    (law fun y : BatchOf (I → Z) c m M n => batchAtPattern t y) = unif _ := by
  have entry : (law fun ξ : I → Z => ξ t) = unif Z := law_apply t
  have array (a b : ℕ) : (law fun (y : Fin a → Fin b → I → Z) i l => y i l t) = unif _ :=
    law_pi_unif (X := fun _ (y : Fin b → I → Z) l => y l t) fun _ => law_pi_unif fun _ => entry
  have pair : (law fun y : (I → Z) × (I → Z) => (y.1, y.2 t)) = unif _ := law_pair_unif law_id fun _ => entry
  exact law_pair_unif (array m c) fun _ => law_pair_unif (array c M) fun _ => law_pi_unif fun _ : Fin n => pair

/-! ## Most keys are often found -/

/-- The attempt with the batch y finds the key x. Its first coin is the block on which the distinguisher is run, and it
takes the hyperedges that read this block in every argument. -/
def AttemptFindsKey (Λ : ℕ) (P : V k → F2) (A : (Fin m → Fin c → Hyperedge u k) × V m → F2) (x : V j → Key u)
    (y : BatchOf (SheetOf (V j) (V u) k) c m M n) (coins : V j × AttemptCoins u j k c m n E R) : Prop :=
  letI hyperedges := batchAtPattern (fun _ => coins.1) y
  candidateOfBatch Λ A coins.1 coins.2 (hyperedges, outputsOfBatch P x coins.1 hyperedges) = x

/-- If a fraction δ/4 of the blocks is good, then 7/8 of the keys have a good block. An attempt guesses it with
probability 2^-j, and then often finds the key. -/
theorem most_keys_often_found [NeZero k] [NeZero c] [NeZero m] [NeZero ρ] [NeZero E] [NeZero R] [NeZero Λ]
    (biasBounds : BiasBounds) (votesRecover : VotesRecoverKey) {P : V k → F2} (balanced : BalancedPredicate P)
    (δ_pos : 0 < δ) (sizes : SizesOfAttempt u j k c m n ρ E R Λ δ) (blocks : 32 ≤ δ * 2 ^ j)
    {A : (Fin m → Fin c → Hyperedge u k) × V m → F2} (manyGood : δ / 4 ≤ (unif (Key u)).pr (IsGoodKeyBlock P A δ Λ)) :
    7 / 8 ≤ (unif (V j → Key u)).pr fun x =>
      HoldsOftenOver (δ / (256 * Λ)) (1 / 2 ^ j * winningCoinFraction k c m E Λ δ)
        (AttemptFindsKey (M := ρ ^ 2) (n := n) (E := E) (R := R) Λ P A x) := by
  have someGood : 7 / 8 ≤ (unif (V j → Key u)).pr fun x => ∃ b, IsGoodKeyBlock P A δ Λ (x b) := by
    refine some_trial_succeeds _ ?_
    grw [show (Fintype.card (V j) : ℝ) = 2 ^ j by simp, ← manyGood]
    linarith
  refine someGood.trans (Law.pr_mono _ fun x ⟨b, good⟩ => ?_)
  have often := candidate_right_of_good_block biasBounds votesRecover balanced δ_pos sizes good
  rw [HoldsOftenOver, ← law_batchAtPattern fun _ : Fin k => b, pr_law] at often
  refine often.trans (Law.pr_mono _ fun y useful => ?_)
  refine mul_le_pr_pair (G := (· = b)) (by unfold winningCoinFraction; positivity) (by simp [pr_unif_eq]) ?_
  rintro b rfl
  exact useful

/-! ## The list of candidates -/

/-- **The inverter's list.** It sees G sheets and their outputs, and the numbering e puts some of them into B batches.
For each batch and each of its R' fixed coin strings, it lists the candidate of that attempt. -/
def candidatesFromSheets (Λ : ℕ) (A : (Fin m → Fin c → Hyperedge u k) × V m → F2)
    (e : Fin B × BatchIndex c m M n → Fin G) (coins : Fin B × Fin R' → V j × AttemptCoins u j k c m n E R)
    (view : (Fin G → SheetOf (V j) (V u) k) × (Fin G → (Fin k → V j) → F2)) (l : Fin B × Fin R') : V j → Key u :=
  letI b := (coins l).1
  candidateOfBatch Λ A b (coins l).2
    (batchAtPattern (fun _ => b) (divideIntoBatches (view.1 ∘ e) l.1),
     batchAtPattern (fun _ => b) (divideIntoBatches (view.2 ∘ e) l.1))

/-- The list contains the key if one of the attempts finds it, and uniform sheets give independent uniform batches. -/
theorem pr_candidatesFromSheets_eq (P : V k → F2) (A : (Fin m → Fin c → Hyperedge u k) × V m → F2)
    (e : Fin B × BatchIndex c m M n ↪ Fin G) (coins : Fin B × Fin R' → V j × AttemptCoins u j k c m n E R) :
    ((unif ((Fin G → SheetOf (V j) (V u) k) × (V j → Key u))).pr fun ω =>
      ∃ l, candidatesFromSheets Λ A e coins (ω.1, fun g => sheetOutputs P ω.2 (ω.1 g)) l = ω.2) =
    (unif ((Fin B → BatchOf (SheetOf (V j) (V u) k) c m M n) × (V j → Key u))).pr fun ω =>
      ∃ l : Fin B × Fin R', AttemptFindsKey Λ P A ω.2 (ω.1 l.1) (coins l) := by
  have uniform := (law_comp (law_restrict (Ω := SheetOf (V j) (V u) k) e.injective) divideIntoBatches).trans
    (law_bijective divideIntoBatches.bijective)
  rw [← law_pair_unif (Y := fun _ (x : V j → Key u) => x) uniform fun _ => law_id]
  rfl

/-- Taking the input of an attempt from the sheets needs no gates, so the list costs what its candidates cost. -/
theorem hasCirc_candidatesFromSheets {A : (Fin m → Fin c → Hyperedge u k) × V m → F2} {s : ℕ}
    (one : ∀ b (coins : AttemptCoins u j k c m n E R), HasCirc (candidateOfBatch (M := M) Λ A b coins) s)
    (e : Fin B × BatchIndex c m M n → Fin G) (coins : Fin B × Fin R' → V j × AttemptCoins u j k c m n E R) :
    HasCirc (candidatesFromSheets Λ A e coins) (Fintype.card (Fin B × Fin R') * s) := by
  refine .pi_const fun l => (one _ _).comp_proj ?_
  dsimp [batchAtPattern, divideIntoBatches]
  fun_prop

/-! ## The reduction -/

/-- A predicate without arguments is constant, and so not balanced. -/
theorem arity_ne_zero_of_balanced {P : V k → F2} (balanced : BalancedPredicate P) : k ≠ 0 := by
  rintro rfl
  rw [BalancedPredicate, show P = fun _ => P 0 from eq_const_of_subsingleton P 0, Law.ex_const,
    Prediction.sg] at balanced
  split_ifs at balanced <;> linarith

/-- **If the key is hidden, the sums are pseudorandom.** A distinguisher would give a short list with a small circuit
that contains the key with probability (7/8)² > 5/8. -/
theorem hidden_key_gives_pseudorandom_sums (hB : BiasBounds) (hv : VotesRecoverKey) (hc : CandidateHasSmallCircuit) :
    HiddenKeyGivesPseudorandomSums := by
  obtain ⟨C, smallCandidate⟩ := hc
  refine ⟨C + 2, fun u j k c m n ρ E B R' G s τ P δ balanced c_pos m_pos E_pos δ_pos ρ_pos => ?_⟩
  intro lists scales votes blocks long batches strings sheets hu hk hc hG hρ hR' hidden A distinguisher
  by_contra distinguishes
  obtain ⟨Λ, loss, Λ_pos⟩ : ∃ Λ, 2 ^ c * ρ ^ 2 = Λ ∧ 0 < Λ := ⟨_, rfl, by positivity⟩
  rw [loss] at votes
  rw [show (2 ^ c * ρ ^ 2 : ℝ) = Λ by exact_mod_cast loss] at scales long batches strings
  have k_pos := Nat.pos_of_ne_zero (arity_ne_zero_of_balanced balanced)
  obtain ⟨_, _, _, _, _, _⟩ : NeZero k ∧ NeZero c ∧ NeZero m ∧ NeZero ρ ∧ NeZero E ∧ NeZero Λ :=
    ⟨.of_pos k_pos, .of_pos c_pos, .of_pos m_pos, .of_pos ρ_pos, .of_pos E_pos, .of_pos Λ_pos⟩
  -- For most keys, one attempt often succeeds.
  have sizes : SizesOfAttempt u j k c m n ρ E (64 * Λ) Λ δ := ⟨loss, lists, scales, le_rfl, votes⟩
  have oneAttempt := most_keys_often_found hB hv balanced δ_pos sizes blocks
    (many_blocks_are_good (P := P) (A := A) hB δ_pos long (not_le.1 distinguishes).le)
  -- There are enough batches and coin strings for some attempt to succeed.
  have enoughBatches : 14 ≤ B * (δ / (256 * Λ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [Λ.cast_nonneg (α := ℝ)]
  have enoughStrings : 1 ≤ R' * (1 / 2 ^ j * winningCoinFraction k c m E Λ δ) := by
    grw [winningCoinFraction, mul_left_comm, ← mul_div_assoc (R' : ℝ), ← strings]
    field_simp
    norm_num
  obtain ⟨coins, success⟩ := many_attempts_succeed enoughBatches enoughStrings oneAttempt
  -- There are enough sheets for these batches.
  obtain ⟨e⟩ : Nonempty (Fin B × BatchIndex c m (ρ ^ 2) n ↪ Fin G) :=
    Function.Embedding.nonempty_of_card_le (by simpa [two_mul, add_assoc] using sheets)
  rw [← pr_candidatesFromSheets_eq P A e coins] at success
  -- The list is short, and its circuit is small.
  have B_pos : 0 < B := Nat.pos_of_ne_zero fun zero => by norm_num [zero] at enoughBatches
  have oneBatch : m * c + c * ρ ^ 2 + 2 * n ≤ G := (Nat.le_mul_of_pos_left _ B_pos).trans sheets
  have sums : m ≤ m * c := Nat.le_mul_of_pos_right _ c_pos
  have short : Fintype.card (Fin B × Fin R') ≤ 2 ^ (2 * τ) := by
    have : B ≤ 2 ^ τ := (Nat.le_mul_of_pos_right _ (by omega)).trans (sheets.trans hG)
    simpa [two_mul, pow_add] using Nat.mul_le_mul this hR'
  have small : HasCirc (candidatesFromSheets Λ A e coins) ((s + 1) * 2 ^ ((C + 2) * τ + (C + 2))) := by
    refine (hasCirc_candidatesFromSheets (fun b coins => smallCandidate u j k c m (ρ ^ 2) n E _ Λ s τ A b coins
      hu hk hc (by omega) ((Nat.le_self_pow c_pos.ne' _).trans hρ) hρ (by omega) distinguisher) e coins).mono ?_
    calc _ ≤ 4 * 2 ^ (2 * τ) * ((s + 1) * 2 ^ (C * τ + C)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact absurd (success.trans (hidden _ _ short small)) (by norm_num)

end AnyPredicate
