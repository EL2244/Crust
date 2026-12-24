import ShannonKEM.ClassicalSecurity.HashChain.EveryLinkIsNeeded
/-!
# When the simulated decapsulation can be wrong

The solver answers a decapsulation query by looking up its tag among the attacker's hash queries. This
can go wrong in two ways.

* She submits the right tag of a message without having hashed it. A tag has 768 bits, so this is very
  unlikely (`Pr_guessedTag_le`).
* She hashes a message whose ciphertext fails to decrypt, or whose tag also belongs to another hash
  input. Each attempt at this costs her a whole hash chain, and succeeds with about the failure
  probability of the key (`Pr_badQuery_le`).

Both probabilities are taken in the simulated run.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
open Function (update extend)
set_option exponentiation.threshold 1000
attribute [local irreducible] avg
variable {K I Y α β : Type} {U S h d T lm : ℕ}

/-! ## Hash inputs, tags and collisions -/

/-- An input of a stream determines its use, its block, its seed and its last field. -/
theorem streamInput_inj {d d' j j' : ℕ} {a a' : Bytes40} {v v' : SaltAndMessage lm → Bit}
    (hd : d < 256 ∧ d' < 256) (hj : j < 2 ^ 56) (hj' : j' < 2 ^ 56)
    (e : Sum.elim (streamLabel d j a) v = Sum.elim (streamLabel d' j' a') v') :
    d = d' ∧ j = j' ∧ a = a' ∧ v = v' :=
  have ⟨labels, points⟩ := Sum.elim_eq_iff.1 e
  have ⟨prefixes, seeds⟩ := Sum.elim_eq_iff.1 (Sum.elim_eq_iff.1 labels).1
  have ⟨uses, blocks⟩ := prefixBits_inj hd hj hj' prefixes
  ⟨uses, blocks, seeds, points⟩

/-- The last field of a hash input has room for 40 bytes. -/
theorem zeroPad_inj (h : 64 ≤ lm) {v v' : Bytes40}
    (e : (zeroPad v : SaltAndMessage lm → Bit) = zeroPad v') : v = v' := by
  funext i
  by_cases inSalt : i.1 < 256
  · simpa only [zeroPad, Sum.elim_inl, bitAt, dite_eq_left i.2] using congrFun e (inl ⟨i, inSalt⟩)
  · simpa only [zeroPad, Sum.elim_inr, show 256 + (i.1 - 256) = i by omega, bitAt, dite_eq_left i.2]
      using congrFun e (inr ⟨i - 256, by omega⟩)

/-- The first `a` bits of a uniform string and the next `b` bits are uniform and independent. -/
theorem unif_twoPieces {a b n : ℕ} (h : a + b ≤ n) : Unif fun z : Fin n → Bit =>
    ((fun i => z ⟨i, by omega⟩, fun i => z ⟨a + i, by omega⟩) : (Fin a → Bit) × (Fin b → Bit)) := by
  intro f
  have pieces := unif_restrict (X := Bit)
    (e := (Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨a + i, by omega⟩ : Fin a ⊕ Fin b → Fin n))
    (by rintro (i | i) (j | j) q <;> simp [Fin.ext_iff] at q ⊢ <;> omega)
    fun y => f (y ∘ inl, y ∘ inr)
  rw [avg_elim] at pieces
  exact pieces.trans (avg_prod f).symm

/-- The tag of a uniform block is uniform. -/
theorem unif_tag : Unif tag := fun f =>
  (unif_twoPieces (a := 320) (b := 768) (n := 1088) le_rfl fun p => f p.2).trans
    ((avg_prod _).trans (avg_const (avg f)))

/-- To an event that does not depend on the hash value at `p`, the tag at `p` is uniform. -/
theorem Pr_at_fresh_tag (p : HashInput lm → Bit) (A : Hash lm → (Fin 768 → Bit) → Prop)
    (fresh : ∀ H z τ, A (update H p z) τ ↔ A H τ) :
    (Pr fun H => A H (tag (H p))) = avg fun H => Pr (A H) := by
  rw [Pr, avg_set p]
  simp only [fresh, Function.update_self]
  exact avg_congr fun H => unif_tag fun τ => ind (A H τ)

/-- A guess `τ` that does not depend on the hash value at `p` is almost never its tag. -/
theorem Pr_tag_eq_le (p : HashInput lm → Bit) (τ : Hash lm → Fin 768 → Bit)
    (e : ∀ H z, τ (update H p z) = τ H) :
    (Pr fun H : Hash lm => tag (H p) = τ H) ≤ ((2 : ℚ) ^ 768)⁻¹ := by
  rw [Pr_at_fresh_tag p (fun H t => t = τ H) fun H z t => by rw [e]]
  exact avg_le_const fun H => by rw [Pr, avg_eq, cast_card_bits]

/-- The birthday bound, for `S` independent uniform values `φ (m s)`. -/
theorem Pr_collision_le [Fintype α] [Fintype β] [Nonempty α] {φ : α → β} (u : Unif φ) :
    (Pr fun m : Fin S → α => ¬ ∀ s s', φ (m s) = φ (m s') → s = s') ≤
      (Nat.card β : ℚ)⁻¹ * (S * S) := by
  have onePair (p : Fin S × Fin S) :
      (Pr fun m : Fin S → α => p.1 ≠ p.2 ∧ φ (m p.1) = φ (m p.2)) ≤ (Nat.card β : ℚ)⁻¹ := by
    rw [Pr, avg_set p.1]
    refine avg_le_const fun m => ?_
    rw [← avg_eq (φ (m p.2)), ← u]
    refine avg_le fun a => ind_le fun ⟨different, collide⟩ => ?_
    rwa [Function.update_self, Function.update_of_ne different.symm] at collide
  refine (union _ (fun m collision => ?_) onePair).trans_eq (by rw [cast_card_prod, Nat.card_fin])
  by_contra noPair
  exact collision fun s s' collide => byContradiction fun ne => noPair ⟨(s, s'), ne, collide⟩

/-- The mean square error of an average of independent samples from the unit interval. -/
theorem avg_sq_sampleMean_le [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y] (ψ : Y → ℚ)
    (bounded : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) :
    (avg fun G : I → Y => ((avg fun i => ψ (G i)) - avg ψ) ^ 2) ≤ avg ψ * (Nat.card I : ℚ)⁻¹ := by
  have covariance (i j : I) :
      (avg fun G : I → Y => (ψ (G i) - avg ψ) * (ψ (G j) - avg ψ)) ≤ avg ψ * ind (j = i) := by
    rw [avg_set i]
    refine avg_le_const fun G => ?_
    by_cases equal : j = i
    · have square := avg_le fun y => mul_le_of_le_one_right (bounded y).1 (bounded y).2
      simp only [equal, Function.update_self, ind_pos trivial, ← var_eq, var]
      linarith only [square, mul_self_nonneg (avg ψ)]
    · simp only [Function.update_self, Function.update_of_ne equal, ind_neg equal, avg_mul', avg_sub,
        avg_const, sub_self, zero_mul, mul_zero, le_refl]
  have expanded (G : I → Y) : ((avg fun i => ψ (G i)) - avg ψ) ^ 2 =
      avg fun i => avg fun j => (ψ (G i) - avg ψ) * (ψ (G j) - avg ψ) := by
    simp only [avg_mul, avg_mul', avg_sub, avg_const, pow_two]
  rw [avg_congr expanded, avg_comm]
  refine avg_le_const fun i => ?_
  rw [avg_comm, ← avg_eq i, ← avg_mul]
  exact avg_le (covariance i)

/-! ## The simulated run

Key `u` has the seed `seed u`, and the decapsulation oracle `k` belongs to the key `who k`. Challenge `s`
is for the key `dest s`, and comes with the real or random pre-key `preKeys s`. -/

variable (P : Encryption lm) (dest : Fin S → Fin U) (who : K → Fin U)
  (E : InnerAttacker lm K P.Ciphertext (P.InnerInput U S)) (seed : Fin U → Bytes40) (preKeys : Fin S → Bytes40)

/-- The numbers of all blocks fit into the seven bytes that a hash input has for them. -/
structure CountersFit : Prop where
  /-- The blocks of the matrix also have different numbers. -/
  matrix : (∀ i, P.blockNumber i < 2 ^ 56) ∧ ∀ i j, P.blockNumber i = P.blockNumber j → i = j
  streams : P.maskBlocks < 2 ^ 56 ∧ P.coinBlocks + 1 < 2 ^ 56
  chain : 0 < P.chainLength ∧ P.chainLength < 2 ^ 56

/-- The attacker's input. Challenge `s` has the salt and tag `t s`, followed by `ct s`. -/
def innerInput (t : Fin S → HeaderPosition → Bit) (pk : Fin U → P.Pk → Bit) (ct : Fin S → P.Ct → Bit) :
    P.InnerInput U S → Bit :=
  Sum.elim (fun (u, i) => Sum.elim (seed u) (pk u) i)
    fun (s, i) => Sum.elim (Sum.elim (t s) (ct s)) (preKeys s) i

/-- In the simulated run on this input, and before any hash query in `stop`, the attacker makes a hash
query in `hashes`, submits a ciphertext in `submits`, or gives an output in `outputs`. Both `hashes` and
`stop` see a query after `addChainSum` has added the true value of its chain to it. -/
def observesOnKeys (t : Fin S → HeaderPosition → Bit) (H : Hash lm) (pk : Fin U → P.Pk → Bit)
    (ct : Fin S → P.Ct → Bit) (hashes stop : (HashInput lm → Bit) → Prop)
    (submits : (P.Ciphertext → Bit) → Prop) (outputs : Bit → Prop) : Prop :=
  RunReaches (addChainSum P.chainLength H) (fun k => streamLabel 5 0 (seed (who k)))
    (fun k μ => P.encryptWith H (seed (who k)) (pk (who k)) (P.directCoins H (seed (who k)) μ) μ)
    H hashes stop submits outputs E (innerInput P seed preKeys t pk ct) (fun _ => []) fun _ _ => 0

/-- Her hash queries in the same run. -/
def simulatedQueries (t : Fin S → HeaderPosition → Bit) (H : Hash lm) (pk : Fin U → P.Pk → Bit)
    (ct : Fin S → P.Ct → Bit) : List (HashInput lm → Bit) :=
  queriesOfRun (addChainSum P.chainLength H) (fun k => streamLabel 5 0 (seed (who k)))
    (fun k μ => P.encryptWith H (seed (who k)) (pk (who k)) (P.directCoins H (seed (who k)) μ) μ)
    H E (innerInput P seed preKeys t pk ct) (fun _ => []) fun _ _ => 0

variable (t : Fin S → Fin 768 → Bit) (sk : Fin U → P.Sk) (c : Fin S → Fin P.coinBlocks → Block)
  (m : Fin S → SaltAndMessage lm → Bit)

/-- The public keys that belong to the secret keys `sk`. -/
def publicKeysOf (H : Hash lm) (u) := P.publicKey (P.matrix H (seed u)) (sk u)

/-- `observesOnKeys`, where challenge `s` encrypts the salt and message `m s` with the tag `t s` and the
coins `c s`. -/
def observesOnChallenges (H : Hash lm) :=
  observesOnKeys P who E seed preKeys (fun s => Sum.elim (m s ∘ inl) (t s)) H (publicKeysOf P seed sk H) fun s =>
    P.encrypt (P.matrix H (seed (dest s))) (publicKeysOf P seed sk H (dest s)) (P.masks H (t s)) (c s)
      (m s ∘ inr)

/-! ## The bad events -/

/-- What the attacker may try to encrypt: she chooses a key, a salt and a message. -/
abbrev Attempt (U lm : ℕ) : Type := Fin U × (SaltAndMessage lm → Bit)

/-- The hash input for block `j` of the sender's randomness. Block 0 holds the tag. -/
def coinInput (g : Fin U × (SaltAndMessage lm → Bit)) (j : ℕ) : HashInput lm → Bit :=
  Sum.elim (streamLabel 5 j (seed g.1)) g.2

/-- With the randomness `z`, the ciphertext of the attempt `g` fails to decrypt. -/
def FailsToDecrypt (H : Hash lm) (g : Fin U × (SaltAndMessage lm → Bit))
    (z : Fin (P.coinBlocks + 1) → Block) : Prop :=
  P.decrypt (sk g.1) (P.matrix H (seed g.1)) (P.masks H (tag (z 0)))
    (P.encryptWith H (seed g.1) (publicKeysOf P seed sk H g.1) z g.2 ∘ inr) (· = g.2 ∘ inr) ≠ g.2 ∘ inr

/-- Another message, with the same key and salt as `g`, has the tag `τ`. -/
def TagOfOtherMessage (H : Hash lm) (g : Fin U × (SaltAndMessage lm → Bit)) (τ : Fin 768 → Bit) :
    Prop :=
  ∃ μ, μ ≠ g.2 ∘ inr ∧ τ = tag (H (coinInput seed (g.1, Sum.elim (g.2 ∘ inl) μ) 0))

/-- Another hash input, with the same key and salt as `g`, has the tag `τ`. It may have any message, and
any 208 bits in the field for the sum of the hash chain. -/
def TagOfOtherInput (H : Hash lm) (g : Fin U × (SaltAndMessage lm → Bit)) (τ : Fin 768 → Bit) : Prop :=
  ∃ y : (Fin 208 → Bit) × (Fin lm → Bit),
    coinInput seed g 0 ≠ hashInput 5 0 (seed g.1) (padShare y.1) (Sum.elim (g.2 ∘ inl) y.2) ∧
      τ = tag (H (hashInput 5 0 (seed g.1) (padShare y.1) (Sum.elim (g.2 ∘ inl) y.2)))

theorem tagOfOtherInput_of_message {H : Hash lm} {g τ} (z : TagOfOtherMessage seed H g τ) : TagOfOtherInput seed H g τ := by
  obtain ⟨μ, other, sameTag⟩ := z
  refine ⟨(fun _ => 0, μ), fun e => other (congrArg (· ∘ inr) (Sum.elim_eq_iff.1 e).2).symm, ?_⟩
  rw [padShare_zero]
  exact sameTag

/-- A query `q` that the table files under the key, salt and tag of `μ` is the query for `μ`, unless two
hash inputs share a tag. -/
theorem tagOfOtherInput_of_query {H : Hash lm} {u μ q} (label : streamLabel 5 0 (seed u) = clearSum (q ∘ inl))
    (filed : headerOf μ (H (Sum.elim (streamLabel 5 0 (seed u)) μ)) = headerOf (q ∘ inr) (H q))
    (other : q ≠ Sum.elim (streamLabel 5 0 (seed u)) μ) :
    TagOfOtherInput seed H (u, μ) (tag (H (Sum.elim (streamLabel 5 0 (seed u)) μ))) := by
  obtain ⟨sameSalt, sameTag⟩ := Sum.elim_eq_iff.1 filed
  have fields := eq_hashInput_of_clearSum label.symm
  rw [← Sum.elim_comp_inl_inr (q ∘ inr), ← sameSalt] at fields
  exact ⟨(_, (q ∘ inr) ∘ inr), fun e => other (fields.trans e.symm),
    sameTag.trans (congrArg (fun y => tag (H y)) fields)⟩

/-- The ciphertext of `g` fails to decrypt, or another hash input has its tag. -/
abbrev IsBadAttempt (H : Hash lm) (g : Attempt U lm) : Prop :=
  FailsToDecrypt P seed sk H g (P.directCoins H (seed g.1) g.2) ∨ TagOfOtherInput seed H g (tag (P.directCoins H (seed g.1) g.2 0))

/-- The hash query `q` asks for the tag of a bad attempt. -/
def IsBadQuery (H : Hash lm) (q : HashInput lm → Bit) : Prop :=
  ∃ g, IsBadAttempt P seed sk H g ∧ coinInput seed g 0 = q

/-- If no other message has the tag of an honest ciphertext `y`, then only its own message fits the tag.
So the recipient finds that message, unless decryption fails. The tags of the candidates are computed
with `H'`. -/
theorem decrypt_eq_of_unique_tag {H H' : Hash lm} {u w z y}
    (honest : P.encryptWith H (seed u) (publicKeysOf P seed sk H u) z w = y)
    (t : tag (P.directCoins H' (seed u) w 0) = tag (z 0))
    (good : ¬ (FailsToDecrypt P seed sk H (u, w) z ∨ TagOfOtherMessage seed H' (u, w) (tag (z 0)))) :
    Sum.elim ((y ∘ inl) ∘ inl)
      (P.decrypt (sk u) (P.matrix H (seed u)) (P.masks H ((y ∘ inl) ∘ inr)) (y ∘ inr) fun μ =>
        tag (P.directCoins H' (seed u) (Sum.elim ((y ∘ inl) ∘ inl) μ) 0) = (y ∘ inl) ∘ inr) = w := by
  subst honest
  have onlyOwn : (fun μ => tag (P.directCoins H' (seed u) (Sum.elim (w ∘ inl) μ) 0) = tag (z 0)) =
      (· = w ∘ inr) := by
    ext μ
    refine ⟨fun sameTag => byContradiction fun other => good (.inr ⟨μ, other, sameTag.symm⟩), ?_⟩
    rintro rfl
    rwa [Sum.elim_comp_inl_inr]
  refine (congrArg (Sum.elim (w ∘ inl)) ?_).trans (Sum.elim_comp_inl_inr w)
  exact (congrArg (P.decrypt (sk u) _ _ _) onlyOwn).trans
    (byContradiction fun wrong => good (.inl wrong))

/-! ## How often a message fails, for a given hash function

The failure bound of a key is for uniform masks. But the attacker sees the hash function, which fixes the
masks of every tag, before she chooses her message. There are so many tags that this hardly helps her. -/

/-- The probability over the coins that the message `a.2` fails under the key `a.1`, for given masks. -/
def failureForMasks (H : Hash lm) (a : Fin U × (Fin lm → Bit)) (masks : Fin P.maskBlocks → Block) : ℚ :=
  Pr fun c => P.decrypt (sk a.1) (P.matrix H (seed a.1)) masks
    (P.encrypt (P.matrix H (seed a.1)) (publicKeysOf P seed sk H a.1) masks c a.2) (· = a.2) ≠ a.2

/-- The same, for the masks that `H` gives to a uniform tag. -/
def failureForHash (H : Hash lm) (a : Fin U × (Fin lm → Bit)) : ℚ :=
  avg fun τ : Bytes40 × Bytes40 =>
    failureForMasks P seed sk H a (hashStream H 2 P.maskBlocks τ.1 (zeroPad τ.2))

/-- The squared distance from the rate for uniform masks, summed over all keys and messages. -/
def failureDeviation (H : Hash lm) : ℚ :=
  ∑ a, (failureForHash P seed sk H a - avg (failureForMasks P seed sk H a)) ^ 2

theorem failureDeviation_nonneg (H : Hash lm) : 0 ≤ failureDeviation P seed sk H :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- One bound serves all keys and messages. -/
theorem failureForHash_le {δ : ℚ} (δ_pos : 0 < δ) (good : ∀ u A μ, P.failureProb (sk u) A μ ≤ δ)
    (H : Hash lm) (a : Fin U × (Fin lm → Bit)) :
    failureForHash P seed sk H a ≤ 257 / 256 * δ + 256 / δ * failureDeviation P seed sk H := by
  have tangent {x y D : ℚ} (hy : y ≤ δ) (hD : (x - y) ^ 2 ≤ D) : x ≤ 257 / 256 * δ + 256 / δ * D := by
    have : x - y - δ / 256 ≤ 256 / δ * D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ δ_pos]
      linarith [sq_nonneg (16 * (x - y) - δ / 32), sq_nonneg δ]
    linarith
  exact tangent (y := avg (failureForMasks P seed sk H a)) (good ..) <| Finset.single_le_sum
    (f := fun a => (failureForHash P seed sk H a - avg (failureForMasks P seed sk H a)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- A uniform tag is almost never that of another hash input. -/
theorem Pr_tagOfOtherInput_le (H : Hash lm) (g : Attempt U lm) :
    Pr (TagOfOtherInput seed H g) ≤ 2 ^ lm / 2 ^ 560 := by
  have bound : Pr (TagOfOtherInput seed H g) ≤
      ((2 : ℚ) ^ 768)⁻¹ * (Nat.card ((Fin 208 → Bit) × (Fin lm → Bit)) : ℚ) :=
    union _ (fun _ shared => shared.imp fun _ => And.right)
      fun _ => ((avg_eq _).trans (by rw [cast_card_bits])).le
  rw [cast_card_prod, cast_card_bits, cast_card_bits] at bound
  linarith only [bound]

variable {P} (ok : CountersFit P) {H H' : Hash lm}
include ok

/-- Each rate is an average over 2^640 tags with independent masks, so the deviation is tiny. -/
theorem avg_failureDeviation_le {δ : ℚ} (hl : 64 ≤ lm)
    (good : ∀ u A μ, P.failureProb (sk u) A μ ≤ δ) :
    avg (failureDeviation P seed sk) ≤ δ * (U * 2 ^ lm / 2 ^ 640) := by
  let maskInput (p : (Bytes40 × Bytes40) × Fin P.maskBlocks) : HashInput lm → Bit :=
    Sum.elim (streamLabel 2 p.2 p.1.1) (zeroPad p.1.2)
  have small (j : Fin P.maskBlocks) := j.2.trans ok.streams.1
  have distinct (p q) (e : maskInput p = maskInput q) : p = q :=
    have ⟨_, blocks, starts, ends⟩ := streamInput_inj (by decide) (small p.2) (small q.2) e
    Prod.ext (Prod.ext starts (zeroPad_inj hl ends)) (Fin.ext blocks)
  -- Draw the masks `z` of all tags afresh. This leaves the matrices as they are.
  have matrix_eq (H z) : P.matrix (extend maskInput z H) = P.matrix H :=
    funext₂ fun _ i => extend_off (e := maskInput)
      (fun p e => absurd (streamInput_inj (by decide) (small p.2) (ok.matrix.1 i) e).1 (by decide)) _ _
  have masks_eq (H z) (τ : Bytes40 × Bytes40) :
      hashStream (extend maskInput z H) 2 P.maskBlocks τ.1 (zeroPad τ.2) = fun j => z (τ, j) :=
    funext fun j => extend_on distinct H z (τ, j)
  have oneMessage (a) :
      (avg fun H => (failureForHash P seed sk H a - avg (failureForMasks P seed sk H a)) ^ 2) ≤
        δ * (Nat.card (Bytes40 × Bytes40) : ℚ)⁻¹ := by
    rw [avg_extend distinct]
    refine avg_le_const fun H => ?_
    have rate_eq (z) :
        failureForMasks P seed sk (extend maskInput z H) = failureForMasks P seed sk H := by
      unfold failureForMasks publicKeysOf
      rw [matrix_eq]
    have samples := (avg_sq_sampleMean_le (I := Bytes40 × Bytes40) (failureForMasks P seed sk H a)
      fun _ => avg_01 fun _ => ind_01 _).trans (mul_le_mul_of_nonneg_right (good ..) card_inv_nonneg)
    rw [← avg_inv (fun (z : (Bytes40 × Bytes40) × Fin P.maskBlocks → Block) τ j => z (τ, j))
      (fun G p => G p.1 p.2) (fun _ => rfl) fun _ => rfl] at samples
    simpa only [failureForHash, rate_eq, masks_eq] using samples
  refine (avg_sum _).trans_le ((Finset.sum_le_sum fun a _ => oneMessage a).trans_eq ?_)
  simp only [sum_const_eq_mul_card, cast_card_prod, cast_card_bits, Nat.card_fin]
  ring

/-! ## Changing the sender's randomness

It is hashed under the use 5. Nothing else in the scheme reads these inputs. -/

/-- The matrices, the masks, encryption with given coins and the public keys stay the same. -/
theorem scheme_eq_of_coins_changed (changed : ∀ q, H' q ≠ H q → ∃ j < 2 ^ 56, ∃ a v, q = Sum.elim (streamLabel 5 j a) v) :
    P.matrix H' = P.matrix H ∧ P.masks H' = P.masks H ∧ P.encryptWith H' = P.encryptWith H ∧
      publicKeysOf P seed sk H' = publicKeysOf P seed sk H := by
  have unchanged {use j : ℕ} (hu : use < 5) (hj : j < 2 ^ 56) (a v) :
      H' (Sum.elim (streamLabel use j a) v) = H (Sum.elim (streamLabel use j a) v) := by
    by_contra differs
    obtain ⟨_, small, _, _, e⟩ := changed _ differs
    exact hu.ne (streamInput_inj (by omega) hj small e).1
  have matrix_eq : P.matrix H' = P.matrix H :=
    funext₂ fun _ i => unchanged (by decide) (ok.matrix.1 i) _ _
  have masks_eq : P.masks H' = P.masks H :=
    funext₂ fun _ i => unchanged (by decide) (i.2.trans ok.streams.1) _ _
  refine ⟨matrix_eq, masks_eq, ?_, ?_⟩
  · unfold Encryption.encryptWith
    rw [matrix_eq, masks_eq]
  · unfold publicKeysOf
    rw [matrix_eq]

/-- So does the set of coins with which a message fails. -/
theorem failsToDecrypt_eq_of_coins_changed
    (changed : ∀ q, H' q ≠ H q → ∃ j < 2 ^ 56, ∃ a v, q = Sum.elim (streamLabel 5 j a) v) :
    FailsToDecrypt P seed sk H' = FailsToDecrypt P seed sk H := by
  obtain ⟨matrix_eq, masks_eq, encrypt_eq, keys_eq⟩ := scheme_eq_of_coins_changed seed sk ok changed
  unfold FailsToDecrypt
  rw [matrix_eq, masks_eq, encrypt_eq, keys_eq]

omit ok in
/-- So do the sums of the hash chains. -/
theorem chain_eq_of_coins_changed
    (changed : ∀ q, H' q ≠ H q → ∃ j < 2 ^ 56, ∃ a v, q = Sum.elim (streamLabel 5 j a) v) :
    addChainSum P.chainLength H' = addChainSum P.chainLength H := by
  refine addChainSum_congr fun q inChain => byContradiction fun differs => ?_
  obtain ⟨_, _, _, _, rfl⟩ := changed q differs
  exact absurd ((hasUse_hashInput (v := fun _ => 0) (by decide)).1 inChain) (by decide)

/-- Let `B` be some of the inputs for the randomness of `g`, among them that of its tag. An observation
that ends at the first query in `B` does not depend on the hash values on `B`. -/
theorem observesOnChallenges_congr {B p stop : (HashInput lm → Bit) → Prop} {w} (g : Attempt U lm)
    (hasTag : B (coinInput seed g 0)) (ends : ∀ q, B q → p q ∨ stop q)
    (coins : ∀ q, B q → ∃ j : Fin (P.coinBlocks + 1), coinInput seed g j = q)
    (agree : ∀ q, ¬ B q → H' q = H q) :
    observesOnChallenges P dest who E seed preKeys t sk c m H' p stop w NoEvent ↔
      observesOnChallenges P dest who E seed preKeys t sk c m H p stop w NoEvent := by
  have small (j : Fin (P.coinBlocks + 1)) := j.2.trans ok.streams.2
  have changed (q) (differs : H' q ≠ H q) : ∃ j < 2 ^ 56, ∃ a v, q = Sum.elim (streamLabel 5 j a) v :=
    have ⟨j, e⟩ := coins q (not_imp_comm.1 (agree q) differs)
    ⟨j, small j, _, _, e.symm⟩
  obtain ⟨matrix_eq, masks_eq, encrypt_eq, keys_eq⟩ := scheme_eq_of_coins_changed seed sk ok changed
  rw [observesOnChallenges, observesOnChallenges, observesOnKeys, observesOnKeys, matrix_eq, masks_eq, encrypt_eq, keys_eq, chain_eq_of_coins_changed changed]
  refine runReaches_congr agree (fun k μ other => ?_) ends E _ _ _ (EntriesSatisfy.of_empty_table _ _)
  -- The simulator encrypts only other attempts, and their randomness lies outside `B`.
  refine congrArg (P.encryptWith H _ _ · μ) (funext fun j => agree _ fun inside => other ?_)
  obtain ⟨i, e⟩ := coins _ inside
  obtain ⟨-, -, seeds, points⟩ := streamInput_inj (by decide) (small i) (small j) e
  exact seeds ▸ points ▸ hasTag

/-! ## Guessed tags -/

/-- **Tags cannot be guessed.** The attacker almost never submits a ciphertext with the salt and the tag
of some message before she has made the hash query that gives this tag. -/
theorem Pr_guessedTag_le (h0 : 0 < h) (hd : K → h ≤ d) (hT : E.cost h d ≤ T) :
    (Pr fun H => ∃ g, observesOnChallenges P dest who E seed preKeys t sk c m H NoEvent (· = coinInput seed g 0)
      (· ∘ inl = headerOf g.2 (H (coinInput seed g 0))) NoEvent) ≤
    T * ((2 : ℚ) ^ 768)⁻¹ * (Nat.card (Fin U × (Fin lm → Bit)) : ℚ) := by
  -- Take a union bound over the key and the message `a`, but not over the salt `σ`.
  let input (a : Fin U × (Fin lm → Bit)) (σ) := coinInput seed (a.1, Sum.elim σ a.2) 0
  let submits (a σ H τ) :=
    observesOnChallenges P dest who E seed preKeys t sk c m H NoEvent (· = input a σ) (· ∘ inl = Sum.elim σ τ) NoEvent
  refine union (fun a H => ∃ σ, submits a σ H (tag (H (input a σ)))) ?_ fun a => ?_
  · rintro H ⟨g, guessed⟩
    refine ⟨(g.1, g.2 ∘ inr), g.2 ∘ inl, ?_⟩
    simp only [submits, input, Sum.elim_comp_inl_inr]
    exact guessed
  -- Until she asks for it, the tag is independent of her run.
  have fresh (σ) := Pr_at_fresh_tag (input a σ) (submits a σ) fun H z τ =>
    observesOnChallenges_congr dest who E seed preKeys t sk c m ok (B := (· = input a σ)) _ rfl
      (fun _ => .inr) (fun _ e => ⟨0, e.symm⟩) fun _ other => Function.update_of_ne other ..
  -- One run submits at most `T` pairs of a salt and a tag.
  have few (H) : ∑ σ, ∑ τ, ind (submits a σ H τ) ≤ T := by
    rw [← Fintype.sum_prod_type' fun σ τ => ind (submits a σ H τ)]
    refine (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => ind_nonneg _)
      (Nat.one_le_cast.2 h0)).trans (le_trans ?_ (Nat.cast_le.2 hT))
    exact sum_runReaches_le_cost (stop := fun i : (Fin 256 → Bit) × (Fin 768 → Bit) => (· = input a i.1))
      (fun _ => NoEvent) (fun i => (· ∘ inl = Sum.elim i.1 i.2)) (fun _ _ _ => False.elim)
      (fun _ _ _ e e' => Prod.ext_iff.2 (Sum.elim_eq_iff.1 (e.symm.trans e'))) hd E _ _ _
  calc _ ≤ ∑ σ, Pr fun H => submits a σ H (tag (H (input a σ))) :=
        (avg_le fun H => ind_exists_le_sum _).trans_eq (avg_sum _)
    _ = avg fun H => (∑ σ, ∑ τ, ind (submits a σ H τ)) * ((2 : ℚ) ^ 768)⁻¹ := by
      rw [Fintype.sum_congr _ _ fresh, ← avg_sum]
      refine avg_congr fun H => ?_
      rw [Finset.sum_mul]
      exact Fintype.sum_congr _ _ fun σ => by rw [Pr, avg_def, cast_card_bits]
    _ ≤ _ := avg_le_const fun H => mul_le_mul_of_nonneg_right (few H) (by positivity)

/-! ## Bad attempts

Below, `Y H g` says that the attacker makes the attempt `g`. She decides on it before she sees its
randomness. -/

/-- The randomness of one attempt is uniform, so it is bad at about the failure rate of its message. -/
theorem avg_badAttempt_le (Y : Hash lm → Prop) (g : Attempt U lm)
    (unseen : ∀ H z, Y (extend (fun j : Fin (P.coinBlocks + 1) => coinInput seed g j) z H) ↔ Y H) :
    (avg fun H => ind (Y H) * ind (IsBadAttempt P seed sk H g)) ≤
      avg fun H => ind (Y H) * (failureForHash P seed sk H (g.1, g.2 ∘ inr) + 2 ^ lm / 2 ^ 560) := by
  have small (j : Fin (P.coinBlocks + 1)) := j.2.trans ok.streams.2
  have distinct (i j : Fin (P.coinBlocks + 1)) (e : coinInput seed g i = coinInput seed g j) : i = j :=
    Fin.ext (streamInput_inj (by decide) (small i) (small j) e).2.1
  rw [avg_extend distinct]
  refine avg_le fun H => ?_
  simp only [unseen, avg_mul]
  refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
  calc _ ≤ avg fun z => ind (FailsToDecrypt P seed sk H g z) + ind (TagOfOtherInput seed H g (tag (z 0))) := by
        refine avg_le fun z => ind_or ?_
        have coins_eq : P.directCoins (extend (fun j : Fin (P.coinBlocks + 1) => coinInput seed g j) z H)
          (seed g.1) g.2 = z := funext (extend_on distinct H z)
        rw [IsBadAttempt, coins_eq, failsToDecrypt_eq_of_coins_changed seed sk ok (H := H)]
        · -- The other hash input is not one of those that were drawn afresh.
          refine Or.imp_right fun ⟨y, other, sameTag⟩ =>
            ⟨y, other, sameTag.trans (congrArg tag (extend_off (fun j e => other ?_) _ _))⟩
          have first := (hashInput_fields_inj (u := fun _ => 0) (by decide) (small j) (by decide) e).2.1
          exact (congrArg (coinInput seed g) first).symm.trans e
        · exact fun q => not_imp_comm.1 fun outside =>
            extend_off (fun (j : Fin (P.coinBlocks + 1)) e => outside ⟨j, small j, _, _, e.symm⟩) _ _
    _ ≤ _ := by
      rw [avg_add]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [avg_cons, avg_comm]
        exact (unif_twoPieces (a := 320) (b := 320) (by decide)).comp unif_tag fun τ =>
          failureForMasks P seed sk H (g.1, g.2 ∘ inr) (hashStream H 2 P.maskBlocks τ.1 (zeroPad τ.2))
      · rw [avg_cons]
        exact avg_le_const fun _ =>
          (unif_tag fun τ => ind (TagOfOtherInput seed H g τ)).trans_le (Pr_tagOfOtherInput_le seed H g)

/-- Suppose that she makes at most `n` attempts on average, whatever the matrices and the masks are: that
is, under every weight `W` that reads neither the chains nor the sender's randomness. Then one of her
attempts is bad with probability at most about `n δ`. -/
theorem Pr_exists_badAttempt_le {δ n : ℚ} (hl : 64 ≤ lm ∧ lm ≤ 320) (δ0 : 0 ≤ δ) (n0 : 0 ≤ n)
    (Y : Hash lm → Fin U × (SaltAndMessage lm → Bit) → Prop)
    (unseen : ∀ H g z, Y (extend (fun j : Fin (P.coinBlocks + 1) => coinInput seed g j) z H) g ↔ Y H g)
    (few : ∀ W : Hash lm → ℚ, (∀ H, 0 ≤ W H) →
      (∀ H H', (∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q) → W H' = W H) →
      (avg fun H => (∑ g, ind (Y H g)) * W H) ≤ n * avg W)
    (good : ∀ u A μ, P.failureProb (sk u) A μ ≤ δ) :
    (Pr fun H => ∃ g, Y H g ∧ IsBadAttempt P seed sk H g) ≤
      n * (257 / 256 * δ + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559) := by
  -- We shall divide by the failure bound, so we raise it a little.
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = δ + 1 / 2 ^ 500 := ⟨_, rfl⟩
  have δ'_pos : 0 < δ' := by linarith only [hδ', δ0]
  have good' (u A μ) := (good u A μ).trans (show δ ≤ δ' by linarith only [hδ'])
  -- `W H` bounds the chance of any one attempt.
  let W (H : Hash lm) := 257 / 256 * δ' + 256 / δ' * failureDeviation P seed sk H + 2 ^ lm / 2 ^ 560
  have W_nonneg (H) : 0 ≤ W H := add_nonneg (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (failureDeviation_nonneg P seed sk H))) (by positivity)
  have mean : avg W ≤ 257 / 256 * δ + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559 := by
    have deviation := mul_le_mul_of_nonneg_left (avg_failureDeviation_le seed sk ok hl.1 good')
      (show 0 ≤ 256 / δ' by positivity)
    rw [← mul_assoc, div_mul_cancel₀ _ δ'_pos.ne'] at deviation
    have long : (2 : ℚ) ^ 64 ≤ 2 ^ lm := pow_le_pow_right₀ one_le_two hl.1
    have short : (U : ℚ) * 2 ^ lm ≤ U * 2 ^ 320 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hl.2) U.cast_nonneg
    simp only [W, avg_add, avg_mul (256 / δ'), avg_const]
    linarith only [deviation, long, short, hδ']
  calc _ ≤ ∑ g, avg fun H => ind (Y H g) * ind (IsBadAttempt P seed sk H g) := by
        simp only [← ind_and]
        exact (avg_le fun H => ind_exists_le_sum _).trans_eq (avg_sum _)
    _ ≤ ∑ g, avg fun H => ind (Y H g) * W H := Finset.sum_le_sum fun g _ =>
        (avg_badAttempt_le seed sk ok (Y · g) g (unseen · g)).trans <| avg_le fun H =>
          mul_le_mul_of_nonneg_left
            (add_le_add (failureForHash_le P seed sk δ'_pos good' H _) le_rfl) (ind_nonneg _)
    _ = avg fun H => (∑ g, ind (Y H g)) * W H := by simp only [Finset.sum_mul, avg_sum]
    _ ≤ n * avg W := few W W_nonneg fun H H' agree => by
        unfold W failureDeviation failureForHash failureForMasks publicKeysOf
        rw [(public_parts_congr (P := P) agree).1, mask_stream_congr agree]
    _ ≤ _ := mul_le_mul_of_nonneg_left mean n0

attribute [local irreducible] shiftedHash FewEarlyHits

/-- The simulated run rarely reaches the end of a chain without asking for its step `j`. -/
theorem simulatedQueries_rarely_skip {j : ℕ} (hj : j < P.chainLength) (x start pk ct) :
    FewEarlyHits x j (fun _ => True) fun y =>
      simulatedQueries P who E seed preKeys start (shiftedHash x P.chainLength j y H) pk ct :=
  fewEarlyHits_queriesOfRun (H := H) (x := x) (nm := fun k => streamLabel 5 0 (seed (who k)))
    (En := fun k μ => P.encryptWith H (seed (who k)) (pk (who k)) (P.directCoins H (seed (who k)) μ) μ)
    (En' := fun y k μ => P.encryptWith (shiftedHash x P.chainLength j y H) (seed (who k)) (pk (who k))
      (P.directCoins (shiftedHash x P.chainLength j y H) (seed (who k)) μ) μ)
    hj ok.chain.2 (fun _ _ _ other => encryptWith_shiftedHash P _ _ _ other) E _ _ _ _ (EntriesSatisfy.of_empty_table _ _)

/-- **Failures are out of reach.** An attempt takes a whole chain, so `T / h` hash queries allow only
`θ T / h` attempts, where `θ` is about one over the length of the chain. Each is bad with about the
failure probability `δ` of the keys. -/
theorem Pr_badQuery_le {δ θ : ℚ} (hl : 64 ≤ lm ∧ lm ≤ 320) (δ0 : 0 ≤ δ)
    (hθ : (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ θ) (θ0 : 0 ≤ θ) (h0 : 0 < h)
    (hT : E.cost h d ≤ T) (hs : ∀ u u', seed u = seed u' → u = u')
    (good : ∀ u A μ, P.failureProb (sk u) A μ ≤ δ) :
    (Pr fun H => observesOnChallenges P dest who E seed preKeys t sk c m H (IsBadQuery P seed sk H) NoEvent NoEvent NoEvent) ≤
      θ * (T / h) * (257 / 256 * δ + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559) := by
  let attempts (H) (g : Attempt U lm) :=
    observesOnChallenges P dest who E seed preKeys t sk c m H (EndsChain (seed g.1, g.2)) NoEvent NoEvent NoEvent
  have unseen (H g z) :
      attempts (extend (fun j : Fin (P.coinBlocks + 1) => coinInput seed g j) z H) g ↔ attempts H g :=
    observesOnChallenges_congr dest who E seed preKeys t sk c m ok
      (B := fun q => ∃ j : Fin (P.coinBlocks + 1), coinInput seed g j = q) g ⟨0, rfl⟩
      (fun _ ⟨_, e⟩ => .inl (e ▸ endsChain_streamLabel)) (fun _ => id) fun _ outside =>
        extend_off (not_exists.1 outside) _ _
  refine le_trans (avg_le fun H => ind_le fun bad => ?_)
    (Pr_exists_badAttempt_le seed sk ok (n := θ * (T / h)) hl δ0 (by positivity) attempts unseen
      (fun W W_nonneg reads => ?_) good)
  · -- A bad query belongs to a bad attempt.
    exact (runReaches_exists (ok := IsBadAttempt P seed sk H) (p := IsBadQuery P seed sk H)
      (q := fun g : Attempt U lm => EndsChain (seed g.1, g.2))
      (fun _ ⟨g, isBad, e⟩ => ⟨g, isBad, e ▸ endsChain_streamLabel⟩) E _ _ _ bad).imp fun _ => And.symm
  -- The lemma on the hash chain bounds the attempts by `θ` times the hash queries.
  let queries (H) := simulatedQueries P who E seed preKeys (fun s => Sum.elim (m s ∘ inl) (t s)) H
    (publicKeysOf P seed sk H) fun s => P.encrypt (P.matrix H (seed (dest s))) (publicKeysOf P seed sk H (dest s))
      (P.masks H (t s)) (c s) (m s ∘ inr)
  have chain := mean_hits_le_mean_queries (r := fun _ => True) ok.chain hθ (fun g : Attempt U lm => (seed g.1, g.2))
    (fun _ => True) (fun _ _ e => Prod.ext (hs _ _ (Prod.mk.inj e).1) (Prod.mk.inj e).2) queries
    (fun g _ j hj H => by
      have fixed (y) :=
        public_parts_congr (P := P) (H := H) (H' := shiftedHash (seed g.1, g.2) P.chainLength j y H) fun _ => shiftedHash_of_other_use
      unfold queries publicKeysOf
      simp only [fun y => (fixed y).1, fun y => (fixed y).2.1]
      exact simulatedQueries_rarely_skip who E seed preKeys ok hj ..)
    (fun _ _ _ => trivial) W W_nonneg reads
  have affordable (H) : countQueries (fun _ => True) (queries H) ≤ T / h :=
    (le_div_iff₀' (Nat.cast_pos.2 h0)).2 ((countQueries_le_cost E _ _ _).trans (Nat.cast_le.2 hT))
  refine le_trans (le_of_eq ?_) (chain.trans ?_)
  · exact avg_congr fun H => congrArg (· * _) <| Fintype.sum_congr _ _ fun g =>
      ind_congr ((runReaches_iff_occursBefore ..).trans (and_iff_right trivial).symm)
  · rw [mul_assoc, ← avg_mul (_ / _)]
    exact mul_le_mul_of_nonneg_left
      (avg_le fun H => mul_le_mul_of_nonneg_right (affordable H) (W_nonneg H)) θ0

end ShannonKEM.Transform
