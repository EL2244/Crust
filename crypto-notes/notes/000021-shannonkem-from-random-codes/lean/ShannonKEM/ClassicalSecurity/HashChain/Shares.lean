import ShannonKEM.GeneralForm.Transform
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.RareEvents
import ShannonKEM.Background.CloseMeans
import ShannonKEM.Background.CloseRates
/-!
# Taking the hash chain out of the scheme

The sender's randomness is the hash of an input with the use 5, whose third field holds the sum of the
shares of a chain. The steps of the chain have the use 6.

We rename the inputs with the use 5, by adding to that field the sum of their own chain. The renamed hash
function, `unchained n H`, is still uniform. Under it the sender's randomness lies at inputs whose third
field is zero, so the honest parties need no chain (`direct_scheme_unchained`). Only the attacker still
does, because her query `q` is read as `addChainSum n H q`.

The solver cannot afford to walk a chain for each of her hash queries. It stores the third field, and checks
it only when it encrypts for a decapsulation query. For this it uses `spoiledHash`, which damages the tag
unless the chain has the stored sum.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {lm n : ℕ} {H H' : Hash lm} {q : HashInput lm → Bit}

/-- The event that never happens. -/
abbrev NoEvent {α : Type} : α → Prop := fun _ => False

theorem cast_card_bits (n : ℕ) : (Nat.card (Fin n → Bit) : ℚ) = 2 ^ n := by simp

/-- The union bound, for indicators. -/
theorem ind_exists_le_sum {I : Type} [Fintype I] (p : I → Prop) : ind (∃ i, p i) ≤ ∑ i, ind (p i) := by
  by_cases occurs : ∃ i, p i
  · obtain ⟨i, hi⟩ := occurs
    exact (ind_le fun _ => hi).trans
      (Finset.single_le_sum (f := fun i => ind (p i)) (fun _ _ => ind_nonneg _) (Finset.mem_univ i))
  · rw [ind_neg occurs]
    exact Finset.sum_nonneg fun _ _ => ind_nonneg _

/-! ## The fields of a hash input -/

/-- The positions of the *label* of a hash input: its prefix, its seed and its third field. -/
abbrev LabelPosition : Type := (Fin 64 ⊕ Fin 320) ⊕ Fin 256

/-- The second field, which holds a seed. -/
abbrev seedField (q : HashInput lm → Bit) : Bytes40 := ((q ∘ inl) ∘ inl) ∘ inr

/-- The third field, which holds a link of the chain or the sum of its shares. -/
abbrev chainField (q : HashInput lm → Bit) : Fin 256 → Bit := (q ∘ inl) ∘ inr

/-- The input `q`, with `v` as its third field. -/
def withChainField (q : HashInput lm → Bit) (v : Fin 256 → Bit) : HashInput lm → Bit :=
  Sum.elim (Sum.elim ((q ∘ inl) ∘ inl) v) (q ∘ inr)

theorem withChainField_self (q : HashInput lm → Bit) : withChainField q (chainField q) = q := by
  rw [withChainField, Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]

/-- The first byte of the input `q` is `d`. -/
def HasUse (d : ℕ) (q : HashInput lm → Bit) : Prop :=
  ∀ i : Fin 8, q (inl (inl (inl ⟨i, by omega⟩))) = prefixBits d 0 ⟨i, by omega⟩

/-- Two prefixes agree in their first `k` bits if the numbers that they write agree modulo `2 ^ k`. -/
theorem prefixBits_agree_iff {d d' j j' k : ℕ} (short : k ≤ 64) :
    (∀ i : Fin k, prefixBits d j ⟨i, by omega⟩ = prefixBits d' j' ⟨i, by omega⟩) ↔
      (d + 256 * j) % 2 ^ k = (d' + 256 * j') % 2 ^ k := by
  have digit : ∀ a b : Bool, ((if a then 1 else 0 : Bit) = if b then 1 else 0) ↔ a = b := by decide
  simp only [prefixBits, digit, Fin.forall_iff]
  refine ⟨fun same => Nat.eq_of_testBit_eq fun i => ?_, fun same i inside => ?_⟩
  · by_cases inside : i < k <;> simp [inside, same]
  · simpa [inside] using congrArg (·.testBit i) same

/-- The prefix determines the use and the number of the block. -/
theorem prefixBits_inj {d d' j j' : ℕ} (hd : d < 256 ∧ d' < 256) (hj : j < 2 ^ 56) (hj' : j' < 2 ^ 56)
    (same : prefixBits d j = prefixBits d' j') : d = d' ∧ j = j' := by
  have := (prefixBits_agree_iff le_rfl).1 fun _ => congrFun same _
  omega

/-- A hash input determines all its fields. -/
theorem hashInput_fields_inj {d d' j j' : ℕ} {a a' : Bytes40} {u u' : Fin 256 → Bit}
    {v v' : SaltAndMessage lm → Bit} (hd : d < 256 ∧ d' < 256) (hj : j < 2 ^ 56) (hj' : j' < 2 ^ 56)
    (same : hashInput d j a u v = hashInput d' j' a' u' v') :
    d = d' ∧ j = j' ∧ a = a' ∧ u = u' ∧ v = v' := by
  simp only [hashInput, Sum.elim_eq_iff] at same
  obtain ⟨⟨⟨prefixes, seeds⟩, links⟩, points⟩ := same
  obtain ⟨uses, blocks⟩ := prefixBits_inj hd hj hj' prefixes
  exact ⟨uses, blocks, seeds, links, points⟩

theorem hasUse_hashInput {d d' j : ℕ} {a v} {w : SaltAndMessage lm → Bit} (hd : d < 256 ∧ d' < 256) :
    HasUse d' (hashInput d j a v w) ↔ d = d' :=
  (prefixBits_agree_iff (d := d) (d' := d') (j := j) (j' := 0) (k := 8) (by decide)).trans (by omega)

theorem hasUse_unique {d d' : ℕ} (hd : d < 256 ∧ d' < 256) (use : HasUse d q) (use' : HasUse d' q) :
    d = d' :=
  (hasUse_hashInput (j := 0) (a := seedField q) (v := chainField q) (w := q ∘ inr) hd).1
    fun i => (use i).symm.trans (use' i)

/-- A step of a chain is not an input for the sender's randomness. -/
theorem not_hasUse_five (step : HasUse 6 q) : ¬ HasUse 5 q :=
  fun coins => absurd (hasUse_unique (by decide) step coins) (by decide)

/-! ## Replacing a part of the hash function -/

/-- The hash function that agrees with `H1` on the inputs that satisfy `p`, and with `H` elsewhere. -/
def replaceOn (p : (HashInput lm → Bit) → Prop) (H1 H : Hash lm) : Hash lm :=
  fun q => if p q then H1 q else H q

/-- A uniform hash function can be drawn in two steps, first on a set `p` and then elsewhere. The set may
depend on the function, but only through the values on the set itself. -/
theorem avg_replaceOn (p : Hash lm → (HashInput lm → Bit) → Prop)
    (stable : ∀ H1 H, p (replaceOn (p H1) H1 H) = p H1) (f : Hash lm → ℚ) :
    avg f = avg fun H1 => avg fun H => f (replaceOn (p H1) H1 H) := by
  -- Exchanging the values of two functions outside the set is its own inverse.
  let exchange (x : Hash lm × Hash lm) := (replaceOn (p x.1) x.1 x.2, replaceOn (p x.1) x.2 x.1)
  have twice (x) : exchange (exchange x) = x := by
    simp only [exchange, stable]
    refine Prod.ext ?_ ?_ <;> funext q <;> simp only [replaceOn] <;> split <;> rfl
  calc avg f = avg fun x : Hash lm × Hash lm => f x.1 := by simp only [avg_prod, avg_const]
    _ = avg fun x => f (exchange x).1 := (avg_inv exchange exchange twice twice fun x => f x.1).symm
    _ = _ := avg_prod _

theorem extend_eq_replaceOn {I : Type} (e : I → HashInput lm → Bit) (H : Hash lm) (y) :
    Function.extend e y H = replaceOn (fun q => ∃ i, e i = q) (Function.extend e y fun _ _ => 0) H := by
  funext q
  unfold replaceOn Function.extend
  split <;> rfl

/-- A chain depends only on the values at its own steps. -/
theorem link_chainSum_congr {a w} : ∀ n,
    (∀ j, j < n → H' (hashInput 6 j a (link H a w j) w) = H (hashInput 6 j a (link H a w j) w)) →
      link H' a w n = link H a w n ∧ chainSum H' a w n = chainSum H a w n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, same => by
    obtain ⟨links, sums⟩ := link_chainSum_congr n fun j hj => same j (Nat.lt_succ_of_lt hj)
    rw [link, link, chainSum, chainSum, links, sums, same n n.lt_succ_self]
    exact ⟨rfl, rfl⟩

theorem chainSum_congr_of_hasUse (same : ∀ q, HasUse 6 q → H' q = H q) : chainSum H' = chainSum H := by
  funext a w n
  exact (link_chainSum_congr n fun _ _ => same _ ((hasUse_hashInput (by decide)).2 rfl)).2

/-- The streams with the uses below 5 depend neither on the sender's randomness nor on the chains. -/
theorem hashStream_congr_of_lt (same : ∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q) {d : ℕ}
    (small : d < 5) (j a) (w : SaltAndMessage lm → Bit) :
    H' (Sum.elim (streamLabel d j a) w) = H (Sum.elim (streamLabel d j a) w) := by
  refine same (hashInput d j a (fun _ => 0) w) ?_ ?_ <;> rw [hasUse_hashInput (by omega)] <;> omega

/-- Nor do the matrix, the masks, an encryption with given coins, and the stream of a key. -/
theorem public_parts_congr {P : Encryption lm} (same : ∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q) :
    P.matrix H' = P.matrix H ∧ P.masks H' = P.masks H ∧ P.encryptWith H' = P.encryptWith H ∧
      hashStream H' 4 = hashStream H 4 := by
  have matrix : P.matrix H' = P.matrix H := by
    funext seed j; exact hashStream_congr_of_lt same (d := 1) (by decide) ..
  have masks : P.masks H' = P.masks H := by
    funext t j; exact hashStream_congr_of_lt same (d := 2) (by decide) ..
  refine ⟨matrix, masks, by unfold Encryption.encryptWith; rw [matrix, masks], ?_⟩
  funext n a w j
  exact hashStream_congr_of_lt same (d := 4) (by decide) ..

/-! ## Renaming the inputs for the sender's randomness -/

/-- If `q` has the use 5, add the sum of the `n` shares of its chain to its third field. -/
def addChainSum (n : ℕ) (H : Hash lm) (q : HashInput lm → Bit) : HashInput lm → Bit :=
  if HasUse 5 q then withChainField q fun i => chainField q i + chainSum H (seedField q) (q ∘ inr) n i
  else q

/-- The hash function with its inputs renamed in this way. -/
def unchained (n : ℕ) (H : Hash lm) : Hash lm := fun q => H (addChainSum n H q)

theorem addChainSum_congr (same : ∀ q, HasUse 6 q → H' q = H q) :
    addChainSum n H' = addChainSum n H := by
  unfold addChainSum
  rw [chainSum_congr_of_hasUse same]

theorem addChainSum_of_not_hasUse (other : ¬ HasUse 5 q) : addChainSum n H q = q := ite_eq_right other

theorem addChainSum_other_fields :
    (addChainSum n H q ∘ inl) ∘ inl = (q ∘ inl) ∘ inl ∧ addChainSum n H q ∘ inr = q ∘ inr := by
  unfold addChainSum; split <;> exact ⟨rfl, rfl⟩

theorem hasUse_addChainSum {d} : HasUse d (addChainSum n H q) ↔ HasUse d q := by
  unfold addChainSum; split <;> exact .rfl

theorem addChainSum_addChainSum : addChainSum n H (addChainSum n H q) = q := by
  by_cases use : HasUse 5 q
  · rw [addChainSum, ite_eq_left (hasUse_addChainSum.2 use), addChainSum, ite_eq_left use]
    exact (congrArg (withChainField q) (funext fun i => CharTwo.add_cancel_right _ _)).trans
      (withChainField_self q)
  · rw [addChainSum_of_not_hasUse use, addChainSum_of_not_hasUse use]

theorem unchained_of_not_hasUse (other : ¬ HasUse 5 q) : unchained n H q = H q :=
  congrArg H (addChainSum_of_not_hasUse other)

theorem unchained_of_step (step : HasUse 6 q) : unchained n H q = H q :=
  unchained_of_not_hasUse (not_hasUse_five step)

theorem addChainSum_unchained : addChainSum n (unchained n H) = addChainSum n H :=
  addChainSum_congr fun _ => unchained_of_step

theorem unchained_addChainSum : unchained n H (addChainSum n H q) = H q :=
  congrArg H addChainSum_addChainSum

theorem unchained_unchained : unchained n (unchained n H) = H :=
  funext fun q => by rw [unchained, addChainSum_unchained, unchained_addChainSum]

/-- The renaming is its own inverse, so the renamed hash function is uniform. -/
theorem avg_unchained (n : ℕ) (f : Hash lm → ℚ) : avg f = avg fun H => f (unchained n H) :=
  (avg_inv (unchained n) (unchained n) (fun _ => unchained_unchained)
    (fun _ => unchained_unchained) f).symm

/-- The input with zeros in its third field stands for the one that the sender hashes. -/
theorem addChainSum_streamLabel {j a w} :
    addChainSum n H (Sum.elim (streamLabel 5 j a) w) = hashInput 5 j a (chainSum H a w n) w :=
  (ite_eq_left ((hasUse_hashInput (v := fun _ => 0) (by decide)).2 rfl)).trans
    (congrArg (hashInput 5 j a · w) (funext fun _ => zero_add _))

/-- The renaming commutes with any change at inputs whose use is neither 5 nor 6. -/
theorem unchained_replaceOn {p : (HashInput lm → Bit) → Prop}
    (elsewhere : ∀ q, p q → ¬ HasUse 5 q ∧ ¬ HasUse 6 q) (H1 H : Hash lm) :
    unchained n (replaceOn p H1 H) = replaceOn p H1 (unchained n H) := by
  funext q
  rw [unchained, addChainSum_congr (H := H) (H' := replaceOn p H1 H)
    fun q step => ite_eq_right fun hq => (elsewhere q hq).2 step]
  by_cases use : HasUse 5 q
  · exact (ite_eq_right fun hq => (elsewhere _ hq).1 (hasUse_addChainSum.2 use)).trans
      (ite_eq_right fun hq => (elsewhere _ hq).1 use).symm
  · rw [addChainSum_of_not_hasUse use, replaceOn, replaceOn, unchained_of_not_hasUse use]

theorem unchained_extend {I : Type} {e : I → HashInput lm → Bit}
    (elsewhere : ∀ i, ¬ HasUse 5 (e i) ∧ ¬ HasUse 6 (e i)) (H : Hash lm) (y) :
    unchained n (Function.extend e y H) = Function.extend e y (unchained n H) := by
  rw [extend_eq_replaceOn, extend_eq_replaceOn e (unchained n H)]
  exact unchained_replaceOn (fun _ ⟨i, hi⟩ => hi ▸ elsewhere i) _ _

/-! ## The scheme without a chain -/

/-- The sender's randomness, hashed with zeros in place of the sum of the shares. -/
def Encryption.directCoins (P : Encryption lm) (H : Hash lm) (seed : Bytes40)
    (w : SaltAndMessage lm → Bit) : Fin (P.coinBlocks + 1) → Block :=
  hashStream H 5 (P.coinBlocks + 1) seed w

/-- Decrypt, encrypt again with these coins, and compare. -/
def Encryption.directDecrypt (P : Encryption lm) (H : Hash lm) (seed : Bytes40) (sk : P.Sk)
    (ct : P.Ciphertext → Bit) : Option (Fin 320) → Bit :=
  let w := Sum.elim ((ct ∘ inl) ∘ inl)
    (P.decrypt sk (P.matrix H seed) (P.masks H ((ct ∘ inl) ∘ inr)) (ct ∘ inr) fun μ =>
      tag (P.directCoins H seed (Sum.elim ((ct ∘ inl) ∘ inl) μ) 0) = (ct ∘ inl) ∘ inr)
  if P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.directCoins H seed w) w = ct
  then fun o => o.elim 1 (first40 (P.directCoins H seed w 0)) else fun _ => 0

/-- **The scheme without a chain, under the renamed hash function, is the real scheme.** -/
theorem direct_scheme_unchained (P : Encryption lm) (H : Hash lm) :
    P.matrix (unchained P.chainLength H) = P.matrix H ∧
    P.masks (unchained P.chainLength H) = P.masks H ∧
    P.encryptWith (unchained P.chainLength H) = P.encryptWith H ∧
    hashStream (unchained P.chainLength H) 4 = hashStream H 4 ∧
    P.directCoins (unchained P.chainLength H) = P.coins H ∧
    P.directDecrypt (unchained P.chainLength H) = P.decryptAndCheck H := by
  obtain ⟨matrix, masks, encrypt, keys⟩ := public_parts_congr (P := P) (H := H)
    (H' := unchained P.chainLength H) fun _ other _ => unchained_of_not_hasUse other
  have coins : P.directCoins (unchained P.chainLength H) = P.coins H := by
    funext seed w j
    exact congrArg H addChainSum_streamLabel
  refine ⟨matrix, masks, encrypt, keys, coins, ?_⟩
  unfold Encryption.directDecrypt Encryption.decryptAndCheck
  rw [matrix, masks, encrypt, coins]

/-- The same, the other way round. -/
theorem real_scheme_unchained (P : Encryption lm) (H : Hash lm) :
    P.coins (unchained P.chainLength H) = P.directCoins H ∧
      P.decryptAndCheck (unchained P.chainLength H) = P.directDecrypt H := by
  obtain ⟨-, -, -, -, coins, decrypt⟩ := direct_scheme_unchained P (unchained P.chainLength H)
  rw [unchained_unchained] at coins decrypt
  exact ⟨coins.symm, decrypt.symm⟩

/-! ## The 208 bits of a sum -/

/-- The label `l`, with zeros in the 208 bits that hold the sum of the shares. -/
def clearSum (l : LabelPosition → Bit) : LabelPosition → Bit :=
  Sum.elim (l ∘ inl) fun i => if i.1 < 208 then 0 else l (inr i)

/-- Two third fields agree in these bits. -/
def SameSum (u v : Fin 256 → Bit) : Prop := ∀ i : Fin 256, i.1 < 208 → u i = v i

/-- A share, followed by zeros. -/
def padShare (t : Fin 208 → Bit) : Fin 256 → Bit := fun i => bitAt t i

theorem padShare_zero : padShare (fun _ => 0) = fun _ => 0 :=
  funext fun i => by unfold padShare bitAt; split <;> rfl

theorem chainSum_beyond {a w} (i : Fin 256) (beyond : ¬ i.1 < 208) : ∀ n, chainSum H a w n i = 0
  | 0 => rfl
  | n + 1 => by simp only [chainSum, chainSum_beyond i beyond n, piece, ite_eq_right beyond, add_zero]

theorem clearSum_eq_self_iff {l : LabelPosition → Bit} :
    clearSum l = l ↔ SameSum (l ∘ inr) fun _ => 0 := by
  refine ⟨fun same i inside => ((ite_eq_left inside).symm.trans (congrFun same (inr i))).symm, fun zero => ?_⟩
  funext position
  rcases position with _ | i
  · rfl
  · exact ite_eq_right_iff.2 fun inside => (zero i inside).symm

theorem clearSum_addChainSum : clearSum (addChainSum n H q ∘ inl) = clearSum (q ∘ inl) := by
  unfold addChainSum
  split
  · refine congrArg (Sum.elim _) (funext fun i => ite_congr rfl (fun _ => rfl) fun beyond => ?_)
    exact (congrArg (_ + ·) (chainSum_beyond i beyond n)).trans (add_zero _)
  · rfl

theorem clearSum_streamLabel {d j a} : clearSum (streamLabel d j a) = streamLabel d j a :=
  clearSum_eq_self_iff.2 fun _ _ => rfl

/-- An input is determined by its cleared label, its 208 bits of a sum, and its salt and message. -/
theorem eq_hashInput_of_clearSum {d j a} (label : clearSum (q ∘ inl) = streamLabel d j a) :
    q = hashInput d j a (padShare fun i => chainField q ⟨i, by omega⟩) (q ∘ inr) := by
  funext position
  rcases position with (i | i) | _
  · exact congrFun label (inl i)
  · show _ = padShare (fun i => chainField q ⟨i, by omega⟩) i
    unfold padShare bitAt
    split_ifs with inside
    exacts [rfl, (ite_eq_right inside).symm.trans (congrFun label (inr i))]
  · rfl

/-! ## Checking a sum while encrypting -/

/-- If `q` has the use 5 and a sum other than `s`, set bit 320 of its answer `z` to `b`. In the first block
of the sender's randomness, this is the first bit of the tag. -/
def spoilTag (s : Fin 256 → Bit) (b : Bit) (q : HashInput lm → Bit) (z : Block) : Block :=
  if HasUse 5 q ∧ ¬ SameSum (chainField q) s then Function.update z 320 b else z

/-- The hash function with all its answers treated so. -/
def spoiledHash (H : Hash lm) (s : Fin 256 → Bit) (b : Bit) : Hash lm := fun q => spoilTag s b q (H q)

/-- Let `b` differ from the first bit of the tag of `c`. Then an encryption under the spoiled hash function
gives `c` exactly if the true one does and the chain has the sum `s`. -/
theorem encrypt_spoiledHash_eq_iff (P : Encryption lm) (H : Hash lm) (a pk w s) (c : P.Ciphertext → Bit)
    {b : Bit} (wrong : b ≠ c (inl (inr 0))) :
    P.encryptWith (spoiledHash H s b) a pk (P.coins (spoiledHash H s b) a w) w = c ↔
      SameSum (chainSum H a w P.chainLength) s ∧ P.encryptWith H a pk (P.coins H a w) w = c := by
  have chains : chainSum (spoiledHash H s b) = chainSum H :=
    chainSum_congr_of_hasUse fun q step => ite_eq_right fun spoiled => not_hasUse_five step spoiled.1
  obtain ⟨-, -, encrypt, -⟩ := public_parts_congr (P := P) (H := H) (H' := spoiledHash H s b)
    fun q other _ => ite_eq_right fun spoiled => other spoiled.1
  rw [encrypt]
  by_cases right : SameSum (chainSum H a w P.chainLength) s
  · have coins : P.coins (spoiledHash H s b) a w = P.coins H a w := funext fun j => by
      rw [Encryption.coins, chains]
      exact ite_eq_right fun spoiled => spoiled.2 right
    rw [and_iff_right right, coins]
  · have firstBit : P.coins (spoiledHash H s b) a w 0 320 = b := by
      rw [Encryption.coins, chains, spoiledHash, spoilTag,
        ite_eq_left ⟨(hasUse_hashInput (by decide)).2 rfl, right⟩, Function.update_self]
    exact iff_of_false (fun same => wrong (firstBit.symm.trans (congrFun same (inl (inr 0)))))
      fun same => right same.1

/-- Spoiling an answer takes 540 gates: two comparisons, and a choice for one bit. -/
theorem spoilTag_cost {X : Type} {W : Wires X} {s : X → Fin 256 → Bit} {b : X → Bit}
    {q : X → HashInput lm → Bit} {z : X → Block}
    (hs : HasV W s) (hb : Has W b) (hq : HasV W q) (hz : HasV W z) :
    Cost 540 W (vec fun x => spoilTag (s x) (b x) (q x) (z x)) := by
  have use := B1.all (W := W)
    (fun (i : Fin 8) x => q x (inl (inl (inl ⟨i, by omega⟩))) = prefixBits 5 0 ⟨i, by omega⟩)
    fun i => (hq _).op (fun u v => bit (u = v)) (.const _)
  have rightSum := B1.all (W := W) (fun (i : Fin 256) x => i.1 < 208 → chainField (q x) i = s x i)
    fun i => (hq (inl (inr i))).op (fun u v => bit (i.1 < 208 → u = v)) (hs i)
  refine (Cost.bind (B1.op (fun u v => u ∧ ¬ v) use rightSum) fun V old test =>
    Cost.bind (m := 0) (C1.mux (· = 1) (test _ rfl) ((old hb).c1 (n := 0)) ((old (hz 320)).c1 (n := 0)))
      fun V' old' chosen => .done (HasV.vec fun i => ?_)).le (by simp only [Nat.card_fin]; omega)
  have equal {f g : X → Bit} (hf : Has V' f) (same : ∀ x, f x = g x) : Has V' g := funext same ▸ hf
  by_cases place : i = 320
  · refine equal (chosen _ rfl) fun x => ?_
    simp only [bit_one, spoilTag, place]
    by_cases spoiled : HasUse 5 (q x) ∧ ¬ SameSum (chainField (q x)) (s x)
    · exact (ite_eq_left spoiled).trans (by rw [ite_eq_left spoiled, Function.update_self])
    · exact (ite_eq_right spoiled).trans (by rw [ite_eq_right spoiled])
  · refine equal (old' (old (hz i))) fun x => ?_
    unfold spoilTag
    split
    exacts [(Function.update_of_ne place ..).symm, rfl]

end ShannonKEM.Transform
