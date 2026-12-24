import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.AdvantageNeedsAHit
/-!
# Keys from seeds are as good as uniform keys

A key is hashed from a key seed of 80 bytes, which we write as two halves `a` and `b`. The scheme does
not use this part of the hash function for anything else. So the blocks of the keys might as well be
drawn on their own, unless two of the halves `a` collide or the attacker hashes one of them.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
open Function (Injective extend)
set_option exponentiation.threshold 1000
variable {K C ι : Type} {U S h d T n lm : ℕ} {H H' : Hash lm} {D : K → (C → Bit) → Option (Fin 320) → Bit}

/-! ## Hash queries that she is unlikely to make -/

/-- Some hash query of her run, with the decapsulation oracle `D`, has the property `p`. -/
def HashesSome (H : Hash lm) (D : K → (C → Bit) → Option (Fin 320) → Bit)
    (p : (HashInput lm → Bit) → Prop) : {ι : Type} → InnerAttacker lm K C ι → (ι → Bit) → Memory → Prop
  | _, .out _, _, _ => False
  | _, .gate op i j M, x, m => HashesSome H D p M (fun o => o.elim (op (x i) (x j)) x) m
  | _, .load r addr _ M, x, m =>
    HashesSome H D p M (Sum.elim (fun i => (m (r, addr.map x)).getD i 0) x) m
  | _, .store r addr word M, x, m =>
    HashesSome H D p M x fun p => if p = (r, addr.map x) then word.map x else m p
  | _, .hash σ M, x, m => p (x ∘ σ) ∨ HashesSome H D p M (Sum.elim (H (x ∘ σ)) x) m
  | _, .dec k σ M, x, m => HashesSome H D p M (Sum.elim (D k (x ∘ σ)) x) m

/-- The hash function may be changed where she does not query it. -/
theorem run_eq_of_not_hashesSome {p : (HashInput lm → Bit) → Prop} (agree : ∀ q, ¬ p q → H' q = H q)
    (M : InnerAttacker lm K C ι) :
    ∀ x m, ¬ HashesSome H D p M x m → M.run H' D x m = M.run H D x m := by
  induction M with
  | out _ => exact fun _ _ _ => rfl
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih | dec _ _ _ ih =>
    exact fun _ _ never => ih _ _ never
  | hash σ M ih =>
    intro x m never
    rw [InnerAttacker.run, InnerAttacker.run, agree _ fun now => never (.inl now)]
    exact ih _ _ fun later => never (.inr later)

/-- The union bound over her at most `T / h` hash queries, for a property that depends on a secret. -/
theorem pr_hashesSome_le {Ω : Type} [Finite Ω] [Nonempty Ω] (p : Ω → (HashInput lm → Bit) → Prop) {c : ℚ}
    (oneQuery : ∀ q, (Pr fun ω => p ω q) ≤ c) (hashCost : 0 < h) (M : InnerAttacker lm K C ι)
    (cost : M.cost h d ≤ T) (x m) : (Pr fun ω => HashesSome H D (p ω) M x m) ≤ T / h * c := by
  have nonneg : 0 ≤ c := (pr_mem_unit _).1.trans (oneQuery 0)
  refine le_trans (b := (M.cost h d / h * c : ℚ)) ?_ (by gcongr)
  clear cost
  induction M generalizing m with
  | out _ => exact (avg_le_const fun _ => (ind_neg id).le).trans (by positivity)
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih | dec _ _ _ ih =>
    refine (ih _ _).trans ?_
    gcongr
    exact Nat.le_add_right ..
  | hash σ M ih =>
    refine (pr_either_le _ _).trans ((add_le_add (oneQuery _) (ih _ _)).trans_eq ?_)
    rw [InnerAttacker.cost, Nat.cast_add, add_div, div_self (by positivity)]
    ring

/-- Among `U` uniform strings, string `u` has a given value with probability 2^-320. -/
theorem pr_seed_eq (u : Fin U) (v : Bytes40) :
    (Pr fun k : Fin U → Bytes40 => k u = v) = (Nat.card Bytes40 : ℚ)⁻¹ := by
  rw [Pr, avg_set u]
  simp only [Function.update_self, avg_eq, avg_const]

/-! ## The scheme does not hash key seeds -/

/-- Encryption and decapsulation call the hash function only for the matrix (use 1), the masks (2),
the coins (5) and the chain (6). -/
theorem scheme_eq_of_hash_agree {P : Encryption lm} (ok : CountersFit P)
    (agree : ∀ d j a v w, d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6 → j < 2 ^ 56 →
      H' (hashInput d j a v w) = H (hashInput d j a v w)) :
    P.matrix H' = P.matrix H ∧ P.coins H' = P.coins H ∧ P.encryptWith H' = P.encryptWith H ∧
      P.decryptAndCheck H' = P.decryptAndCheck H := by
  have matrices : P.matrix H' = P.matrix H :=
    funext₂ fun _ j => agree 1 _ _ _ _ (by decide) (ok.matrix.1 j)
  have masks : P.masks H' = P.masks H :=
    funext₂ fun _ j => agree 2 _ _ _ _ (by decide) (Nat.lt_trans j.2 ok.streams.1)
  have coins : P.coins H' = P.coins H := funext₃ fun _ _ j => by
    rw [Encryption.coins,
      (link_chainSum_congr _ fun k inside => agree 6 _ _ _ _ (by decide) (Nat.lt_trans inside ok.chain.2)).2]
    exact agree 5 _ _ _ _ (by decide) (coinBlock_lt ok j)
  have encryption : P.encryptWith H' = P.encryptWith H := by
    unfold Encryption.encryptWith
    rw [matrices, masks]
  refine ⟨matrices, coins, encryption, ?_⟩
  unfold Encryption.decryptAndCheck
  rw [matrices, masks, coins, encryption]

variable (P : Encryption lm) (φ : (Fin n → Block) → P.Sk) (dest : Fin S → Fin U) (who : K → Fin U)
  (E : InnerAttacker lm K P.Ciphertext (P.InnerInput U S)) (real : Prop)
  (points : Fin S → SaltAndMessage lm → Bit) (fresh : Fin S → Bytes40)
  (z : Fin U × Fin (n + 1) → Block)

/-- The seeds of the matrices, if the key seeds hash to the blocks `z`. -/
def seedsOfBlocks (u : Fin U) : Bytes40 := first40 (z (u, 0))

/-- The secret keys are read from the other blocks. -/
def secretKeysOfBlocks (u : Fin U) : P.Sk := φ fun j => z (u, j.succ)

/-- She accepts in the game with these seeds and keys. -/
def AcceptsWithBlocks (H : Hash lm) : Prop :=
  P.InnerAccepts H dest who E real (seedsOfBlocks z) (secretKeysOfBlocks P φ z) points fresh

/-- The hash input for block `p.2` of key `p.1`. -/
def keySeedInput (a b : Fin U → Bytes40) (p : Fin U × Fin (n + 1)) : HashInput lm → Bit :=
  Sum.elim (streamLabel 4 p.2 (a p.1)) (zeroPad (b p.1))

attribute [local irreducible] avg
variable {P φ}

/-- Let the key seeds hash to `z`. She notices this only in an event `guesses`, in which she hashes
one of the halves `a`, and that is unlikely. -/
theorem exists_guess_of_keySeed (sizes : CountersFit P) (blocks : n + 1 < 2 ^ 56) (hashCost : 0 < h)
    (cost : E.cost h d ≤ T) (H : Hash lm) :
    ∃ guesses : (Fin U → Bytes40) → Prop, Pr guesses ≤ T / h * (U / 2 ^ 320) ∧ ∀ a b, ¬ guesses a →
      (AcceptsWithBlocks P φ dest who E real points fresh z (extend (keySeedInput a b) z H) ↔
        AcceptsWithBlocks P φ dest who E real points fresh z H) := by
  -- Her input and her decapsulation oracle do not change.
  obtain ⟨oracle, input, game, unchanged⟩ :
      ∃ (oracle : Hash lm → K → (P.Ciphertext → Bit) → Option (Fin 320) → Bit)
        (input : Hash lm → P.InnerInput U S → Bit),
      (∀ H, AcceptsWithBlocks P φ dest who E real points fresh z H =
        (E.run H (oracle H) (input H) (fun _ => []) = 1)) ∧
      ∀ a b, oracle (extend (keySeedInput a b) z H) = oracle H ∧
        input (extend (keySeedInput a b) z H) = input H := by
    refine ⟨_, _, fun _ => rfl, fun a b => ?_⟩
    obtain ⟨matrices, coins, encryption, decryption⟩ :=
      scheme_eq_of_hash_agree (H := H) (H' := extend (keySeedInput a b) z H) sizes fun use j _ _ _ used small =>
        extend_off (fun p equal => by
          have := (hashInput_fields_inj (u := fun _ => 0) (by omega) (Nat.lt_trans p.2.2 blocks) small equal).1
          omega) _ _
    rw [matrices, coins, encryption, decryption]
    exact ⟨rfl, rfl⟩
  refine ⟨fun a => HashesSome H (oracle H) (fun q => ∃ u, a u = seedField q) E (input H)
    fun _ => [], pr_hashesSome_le _ (fun q => ?_) hashCost E cost _ _, fun a b unguessed => ?_⟩
  · refine (union _ (fun _ => id) fun u : Fin U => (pr_seed_eq u _).le).trans_eq ?_
    rw [Nat.card_fin U, cast_card_bits, inv_mul_eq_div]
  · rw [game, game, (unchanged a b).1, (unchanged a b).2,
      run_eq_of_not_hashesSome (fun q other => ?_) E _ _ unguessed]
    exact extend_off (e := keySeedInput a b) (b := q)
      (fun p equal => other ⟨p.1, congrArg (fun q => ((q ∘ inl) ∘ inl) ∘ inr) equal⟩) _ _

/-- Uniform blocks give uniform seeds and keys. -/
theorem acceptUniformKeys_eq [Fintype P.Sk] (uniform : Unif φ) :
    P.acceptUniformKeys dest who E real = avg fun points => avg fun fresh => avg fun H =>
      Pr fun z => AcceptsWithBlocks P φ dest who E real points fresh z H := by
  have split := avg_split_coin_blocks (S := U) (n := n) True fun seed _ rest =>
    avg fun points => acceptGivenPoints P dest who E seed (fun u => φ (rest u)) points real
  simp only [ite_true, avg_const] at split
  rw [Encryption.acceptUniformKeys, avg_congr fun seed => (uniform.pi _).symm, ← split, avg_comm]
  exact avg_congr fun points => (avg_comm _).trans (avg_congr fun fresh => avg_comm _)

variable [Fintype P.Sk] (sizes : CountersFit P) (blocks : n + 1 < 2 ^ 56) (uniform : Unif φ)
  (hashCost : 0 < h) (cost : E.cost h d ≤ T)
include sizes blocks uniform hashCost cost

/-- Each of the two games changes by at most the probability of a collision or a guess. -/
theorem near_acceptUniformKeys :
    Near (P.innerGameProb φ dest who E real) (P.acceptUniformKeys dest who E real)
      (T / h * (U / 2 ^ 320) + U ^ 2 / 2 ^ 320) := by
  choose guesses unlikely unnoticed using fun points fresh H z =>
    exists_guess_of_keySeed (φ := φ) dest who E real points fresh z sizes blocks hashCost cost H
  have given (a b points fresh) :
      Near (Pr fun H => AcceptsWithBlocks P φ dest who E real points fresh (H ∘ keySeedInput a b) H)
        (avg fun H => Pr fun z => AcceptsWithBlocks P φ dest who E real points fresh z H)
        ((avg fun H => Pr fun z => guesses points fresh H z a) + ind (¬ Injective a)) := by
    refine near_add_ind_not _ (pr_mem_unit _) (avg_01 fun _ => pr_mem_unit _)
      (avg_nonneg fun _ => (pr_mem_unit _).1) fun distinct => ?_
    have inputs : Injective (keySeedInput (lm := lm) (n := n) a b) := fun p q equal =>
      let ⟨_, block, key, _⟩ :=
        streamInput_inj (by decide) (Nat.lt_trans p.2.2 blocks) (Nat.lt_trans q.2.2 blocks) equal
      Prod.ext (distinct key) (Fin.ext block)
    -- Draw the blocks of the keys apart from the rest of the hash function.
    rw [Pr, avg_extend inputs]
    refine near_avg fun H => near_avg fun z => near_ind fun unguessed => ?_
    rw [Function.extend_comp inputs]
    exact unnoticed points fresh H z a b unguessed
  have total := near_avg fun a => near_avg fun b => near_avg fun points => near_avg (given a b points)
  simp only [avg_add, avg_const] at total
  rw [acceptUniformKeys_eq dest who E real uniform]
  refine total.le (add_le_add ?_ pr_seeds_collide)
  -- The halves `a` are independent of her run, so they can be drawn last.
  refine (avg_comm _).trans_le (avg_le_const fun points => ?_)
  refine (avg_comm _).trans_le (avg_le_const fun fresh => ?_)
  refine (avg_comm _).trans_le (avg_le_const fun H => ?_)
  exact (avg_comm _).trans_le (avg_le_const (unlikely points fresh H))

/-- **Keys from seeds are as good as uniform keys.** The last term is for a key seed that she guesses
or that two keys share. -/
theorem advantage_le_advantageUniformKeys :
    |P.innerGameProb φ dest who E True - P.innerGameProb φ dest who E False| ≤
      P.advantageUniformKeys dest who E + 2 * U * (T / h + U) / 2 ^ 320 := by
  have real := near_acceptUniformKeys dest who E True sizes blocks uniform hashCost cost
  have random := near_acceptUniformKeys dest who E False sizes blocks uniform hashCost cost
  have between := abs_sub_le_iff.1 (le_refl (P.advantageUniformKeys dest who E))
  exact abs_sub_le_iff.2 ⟨by linarith only [real.1, random.2, between.1],
    by linarith only [real.2, random.1, between.2]⟩

end ShannonKEM.Transform
