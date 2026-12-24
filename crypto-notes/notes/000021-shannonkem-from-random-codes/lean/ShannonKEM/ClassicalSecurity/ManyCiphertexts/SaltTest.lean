import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.BadEvents
/-!
# A guess is good for only one salt

Every hash query carries a salt, and it can help to find only a message with that salt. So the attacker
has to divide her guesses among the challenges, and gains little from their number.

The program `saltTest σ M n` runs the attacker `M` and accepts if her hash query number `n` carries the
salt `σ`. The main result, `avg_hit_le_saltTests`, bounds the probability of guessing a message by the
acceptance probabilities of these programs.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
open Function (extend)
variable {K C J ι : Type} {lm h d S : ℕ}

/-! ## The test and its cost -/

/-- Output 1 if the wire `a` holds 1 and the wire `w b` holds `σ b`, for each `b` in the list. -/
def compareSalt (σ : J → Bit) : List J → {ι : Type} → (J → ι) → ι → InnerAttacker lm K C ι
  | [], _, _, a => .out a
  | b :: l, _, w, a =>
    .gate (fun u v => if u = σ b then v else 0) (w b) a (compareSalt σ l (fun j => some (w j)) none)

/-- Run the attacker up to her hash query number `n`, and output whether it carries the salt `σ`. If she
stops before, output 0. -/
def saltTest (σ : Fin 256 → Bit) : {ι : Type} → InnerAttacker lm K C ι → ℕ → InnerAttacker lm K C ι
  | _, .out i, _ => .gate (fun _ _ => 0) i i (.out none)
  | _, .gate op i j M, n => .gate op i j (saltTest σ M n)
  | _, .load r a w M, n => .load r a w (saltTest σ M n)
  | _, .store r a w M, n => .store r a w (saltTest σ M n)
  | _, .hash τ _, 0 => .gate (fun _ _ => 1) (τ (inr (inl 0))) (τ (inr (inl 0)))
    (compareSalt σ (List.finRange 256) (fun b => some (τ (inr (inl b)))) none)
  | _, .hash τ M, n + 1 => .hash τ (saltTest σ M n)
  | _, .dec k τ M, n => .dec k τ (saltTest σ M n)

theorem compareSalt_cost (σ : J → Bit) (l : List J) (w : J → ι) (a : ι) :
    (compareSalt σ l w a : InnerAttacker lm K C ι).cost h d = l.length := by
  induction l generalizing ι with
  | nil => rfl
  | cons b l ih => exact congrArg (· + 1) (ih _ _)

/-- The test costs at most one step more than the attacker: comparing the 256 salt bits costs no more than the query that it replaces. -/
theorem saltTest_cost (hh : 256 ≤ h) (σ) (M : InnerAttacker lm K C ι) (n : ℕ) :
    (saltTest σ M n).cost h d ≤ M.cost h d + 1 := by
  induction M generalizing n with
  | out _ => exact le_rfl
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih | dec _ _ _ ih =>
    have := ih n
    simp only [saltTest, InnerAttacker.cost]
    omega
  | hash τ M ih =>
    cases n with
    | zero =>
      simp only [saltTest, InnerAttacker.cost, compareSalt_cost, List.length_finRange]
      omega
    | succ n =>
      have := ih n
      simp only [saltTest, InnerAttacker.cost]
      omega

/-! ## When it accepts -/

variable (ρ : (HashInput lm → Bit) → HashInput lm → Bit) (nm : K → LabelPosition → Bit)
  (En : K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit) (H : Hash lm)

/-- The program `M` outputs 1 in the simulated run, from the given wires, memory and table. -/
abbrev OutputsOne (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) (x : ι → Bit) (m : Memory) (table : QueryTable lm) :
    Prop :=
  RunReaches ρ nm En H NoEvent NoEvent NoEvent (· = 1) M x m table

variable {ρ nm En H}

theorem outputsOne_compareSalt (σ : J → Bit) (l : List J) (w : J → ι) (a : ι) (x m table) :
    OutputsOne ρ nm En H (compareSalt σ l w a) x m table ↔ (∀ b ∈ l, x (w b) = σ b) ∧ x a = 1 := by
  induction l generalizing ι with
  | nil => exact ⟨fun one => ⟨nofun, one⟩, And.right⟩
  | cons b l ih =>
    refine (ih _ _ _).trans ?_
    show (∀ b ∈ l, x (w b) = σ b) ∧ (if x (w b) = σ b then x a else 0) = 1 ↔ _
    by_cases agrees : x (w b) = σ b <;> simp [agrees]

/-- At the query that it waits for, the test compares the salt. -/
theorem outputsOne_saltTest_zero (σ) (τ : HashInput lm → ι) (M x m table) :
    OutputsOne ρ nm En H (saltTest σ (.hash τ M) 0) x m table ↔ ((x ∘ τ) ∘ inr) ∘ inl = σ :=
  (outputsOne_compareSalt σ _ _ _ _ m table).trans
    ⟨fun agrees => funext fun b => agrees.1 b (List.mem_finRange b),
      fun equal => ⟨fun b _ => congrFun equal b, rfl⟩⟩

/-- A query carries only one salt. -/
theorem saltTest_unique {σ σ'} (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) (n x m table)
    (accepts : OutputsOne ρ nm En H (saltTest σ M n) x m table)
    (accepts' : OutputsOne ρ nm En H (saltTest σ' M n) x m table) : σ = σ' := by
  induction M generalizing n m table with
  | out _ => exact absurd accepts (show (0 : Bit) ≠ 1 by decide)
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih => exact ih n _ _ _ accepts accepts'
  | hash τ M ih =>
    cases n with
    | zero =>
      exact ((outputsOne_saltTest_zero ..).1 accepts).symm.trans
        ((outputsOne_saltTest_zero ..).1 accepts')
    | succ n => exact ih n _ _ _ (Or.resolve_left accepts id).2 (Or.resolve_left accepts' id).2
  | dec _ _ _ ih => exact ih n _ _ _ (Or.resolve_left accepts id) (Or.resolve_left accepts' id)

/-- If the attacker can pay for at most `n` hash queries, the first `n` tests find all her queries with
the salt `σ`. -/
theorem queries_le_sum_saltTests (keepsSalt : ∀ q, ρ q ∘ inr = q ∘ inr) (σ)
    (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) (n x m table) (cheap : M.cost h d < (n + 1) * h) :
    countQueries (fun q => (q ∘ inr) ∘ inl = σ) (queriesOfRun ρ nm En H M x m table) ≤
      ∑ i : Fin n, ind (OutputsOne ρ nm En H (saltTest σ M i) x m table) := by
  induction M generalizing n m table with
  | out _ => exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih =>
    exact ih n _ _ _ ((Nat.le_add_right ..).trans_lt cheap)
  | hash τ M ih =>
    rw [InnerAttacker.cost, Nat.succ_mul] at cheap
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by cases n <;> omega⟩
    rw [queriesOfRun, countQueries, Fin.sum_univ_succ, keepsSalt]
    exact add_le_add (ind_le (outputsOne_saltTest_zero ..).2) <| (ih n _ _ _ (by omega)).trans <|
      Finset.sum_le_sum fun i _ => ind_le fun later => .inr ⟨id, later⟩
  | dec _ _ _ ih =>
    exact (ih n _ _ _ ((Nat.le_add_right ..).trans_lt cheap)).trans <|
      Finset.sum_le_sum fun i _ => ind_le .inr

/-- If no query is watched, then the run ends with an output, which is 1 or is not. -/
theorem outputs_other_iff {p : (HashInput lm → Bit) → Prop} (unwatched : ∀ q, ¬ p q)
    (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) (x m table) :
    RunReaches ρ nm En H p NoEvent NoEvent (· ≠ 1) M x m table ↔ ¬ OutputsOne ρ nm En H M x m table := by
  induction M generalizing m table with
  | out _ => exact .rfl
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih => exact ih _ _ _
  | hash _ _ ih | dec _ _ _ ih =>
    simp only [OutputsOne, RunReaches, ih, unwatched, _root_.false_or, not_false_iff, true_and]

/-- Suppose that the events `p s` and `p s'` can both hold only if the salts `σ s` and `σ s'` are equal.
Then at most one of the events holds, unless two salts collide. -/
theorem sum_ind_le_of_same_salt {α : Type} (σ : Fin S → α) (p : Fin S → Prop)
    (sameSalt : ∀ s s', p s → p s' → σ s = σ s') :
    ∑ s, ind (p s) ≤ 1 + S * ind (¬ ∀ s s', σ s = σ s' → s = s') := by
  by_cases distinct : ∀ s s', σ s = σ s' → s = s'
  · have atMostOne := cast_card_le (α := Subtype p) (fun _ => ())
      fun i j _ => Subtype.ext (distinct _ _ (sameSalt _ _ i.2 j.2))
    rw [cast_card_subtype, Nat.card_unique (α := Unit)] at atMostOne
    rwa [ind_neg (not_not_intro distinct), mul_zero, add_zero]
  · have all := Finset.sum_le_sum (s := .univ) fun s _ => ind_le_one (p s)
    rw [← cast_card_eq_sum, Nat.card_fin] at all
    rw [ind_pos distinct]
    linarith only [all]

attribute [local irreducible] avg shiftedHash FewEarlyHits

/-- **Guessing a message.** Let `μ` be uniform and independent of the attacker's input. She hits it with
probability at most `θ / 2 ^ lm` for each of her hash queries that carries its salt, where `θ` is about
one over the length of the chain. The hash function may be programmed to `y` at some inputs `e` outside
the chains and the sender's randomness. -/
theorem avg_hit_le_saltTests {U T : ℕ} {P : Encryption lm} (ok : CountersFit P) {θ : ℚ}
    (hθ : (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ θ) (h_pos : 0 < h) (who : K → Fin U)
    (E : InnerAttacker lm K P.Ciphertext (P.InnerInput U S)) (hT : E.cost h d ≤ T) (seed κ t pk ct)
    {e : J → HashInput lm → Bit} (outside : ∀ i, ¬ HasUse 5 (e i) ∧ ¬ HasUse 6 (e i)) (y a σ) :
    (avg fun μ => Pr fun H =>
      observesOnKeys P who E seed κ t (extend e y H) pk ct (EndsChain (a, Sum.elim σ μ)) NoEvent NoEvent NoEvent) ≤
    (∑ i : Fin (T / h), Pr fun H =>
      observesOnKeys P who (saltTest σ E i) seed κ t (extend e y H) pk ct NoEvent NoEvent NoEvent (· = 1)) *
      (θ * ((2 : ℚ) ^ lm)⁻¹) := by
  let queries (H : Hash lm) := simulatedQueries P who E seed κ t (extend e y H) pk ct
  -- She finishes at most `θ` chains for each query with this salt.
  have chain := mean_hits_le_mean_queries (r := fun q => (q ∘ inr) ∘ inl = σ) ok.chain hθ
    (fun μ : Fin lm → Bit => (a, Sum.elim σ μ)) (fun _ => True)
    (fun _ _ equal => (Sum.elim_eq_iff.1 (Prod.mk.inj equal).2).2) queries
    (fun μ _ j hj H => by
      simp only [queries, ← shiftedHash_extend outside]
      exact simulatedQueries_rarely_skip who E seed κ ok hj ..)
    (fun _ _ onChain => congrArg (· ∘ inl) onChain.2) (fun _ => 1) (fun _ => zero_le_one)
    fun _ _ _ => rfl
  simp only [true_and, mul_one] at chain
  have cheap : E.cost h d < (T / h + 1) * h := hT.trans_lt (Nat.mul_comm .. ▸ Nat.lt_mul_div_succ T h_pos)
  rw [avg_def, cast_card_bits, ← mul_assoc, mul_comm _ θ]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_of_eq_of_le ?_ (chain.trans (mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hθ)))
  · exact (avg_sum _).symm.trans
      (avg_congr fun H => Fintype.sum_congr _ _ fun μ => ind_congr (runReaches_iff_occursBefore ..))
  · -- The tests count these queries.
    exact (avg_le fun H => queries_le_sum_saltTests (fun _ => addChainSum_other_fields.2) σ E _ _ _ _ cheap).trans_eq
      (avg_sum _)

end ShannonKEM.Transform
