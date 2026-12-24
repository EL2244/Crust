import ShannonKEM.Hashing.Resampling
import ShannonKEM.Quantum.Chain.Rerouting
import ShannonKEM.Quantum.Chain.Sizes
import Shared.Probability.Part
/-!
# The stream of one point

The sender reads a pre-key, a tag, the bits for its vectors and the filling from the stream of its
point. These bits can be read and replaced like a part of the hash function. Replacing them changes
the encryption of no other point.
-/
noncomputable section
namespace ShannonKEM.KEM.Chain
open Classical Sum Function Params
variable {P : Params}

/-! ## Each vector is sampled from its own bits -/

theorem index_lt {ℓ t : ℕ} (j : Fin ℓ) (p : Fin (64 * t)) : 64 * (j * t) + p < 64 * (ℓ * t) := by
  have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt j.2)
  rw [Nat.succ_mul] at this
  omega

theorem index_injective {ℓ t : ℕ} :
    Injective fun p : Fin ℓ × Fin (64 * t) => 64 * (p.1.1 * t) + p.2.1 := by
  have le {a b : Fin ℓ × Fin (64 * t)} (h : 64 * (a.1.1 * t) + a.2.1 = 64 * (b.1.1 * t) + b.2.1) :
      a.1.1 ≤ b.1.1 := not_lt.1 fun lt => by
    have : 64 * (b.1.1 * t) + b.2.1 < 64 * (a.1.1 * t) := index_lt ⟨_, lt⟩ b.2
    omega
  intro a b h
  have same := le_antisymm (le h) (le h.symm)
  exact Prod.ext (Fin.ext same) (Fin.ext (by simpa [same] using h))

variable (P) in
def vectorOf (b : Bits (Fin (64 * P.t))) : P.SecretVector :=
  Scheme.vectorOfRanks (Slots.rank (P.k + P.k) P.t (bitAt b)) P.t

theorem sampleVectors_eq (h8 : 8 ≤ P.t) {ℓ : ℕ} (b : Bits (Fin (64 * (ℓ * P.t)))) (j : Fin ℓ) :
    Slots.sampleVectors P.k ℓ P.t b j = vectorOf P fun p => b ⟨_, index_lt j p⟩ := by
  have number (n) (u v : ℕ → Bit) (h : ∀ i < n, u i = v i) : toNumber u n = toNumber v n :=
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
  have vector (d d' : ℕ → ℕ) (n) (h : ∀ i < n, d i = d' i) :
      (Scheme.vectorOfRanks d n : P.SecretVector) = Scheme.vectorOfRanks d' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Scheme.vectorOfRanks, Scheme.vectorOfRanks, h n n.lt_succ_self, ih fun i hi => h i (by omega)]
  refine vector _ _ _ fun i hi => ?_
  simp only [Slots.rank]
  rw [number _ _ _ fun c hc => ?_]
  have lt : 512 * Slots.groupOf P.t i + c < 64 * P.t := by
    have : Slots.groupOf P.t i ≤ P.t / 8 - 1 := Nat.min_le_right ..
    rw [Slots.bitsOf] at hc
    split_ifs at hc <;> omega
  rw [bitAt_of_lt _ lt, bitAt_of_lt _ (index_lt j ⟨_, lt⟩)]

/-! ## The bits that the sender reads -/

variable (P) in
/-- The pre-key, the tag, the bits of each vector, and the filling. -/
abbrev CoinPosition : Type := Fin 320 ⊕ Fin 1856 ⊕ Fin P.ℓB × Fin (64 * P.t) ⊕ Fin P.fill

def position : CoinPosition P → ℕ
  | inl i => 0 + i
  | inr (inl i) => 320 + i
  | inr (inr (inl p)) => 2176 + (64 * (p.1.1 * P.t) + p.2.1)
  | inr (inr (inr i)) => 2176 + 64 * (P.ℓB * P.t) + (8 - P.fill) + i

theorem position_lt (p : CoinPosition P) : position p < 2184 + 64 * (P.ℓB * P.t) := by
  have : P.fill < 8 := Nat.mod_lt _ (by decide)
  rcases p with i | i | p | i <;> simp only [position]
  case inr.inr.inl => have := index_lt p.1 p.2; omega
  all_goals omega

theorem position_injective : Injective (position (P := P)) := by
  rintro (a | a | a | a) (b | b | b | b) h <;> simp only [position] at h
  case inr.inr.inl.inr.inr.inl => rw [index_injective (Nat.add_left_cancel h)]
  all_goals
    try have := index_lt a.1 a.2
    try have := index_lt b.1 b.2
    first | (exfalso; omega) | rw [show a = b from Fin.ext (by omega)]

/-- A core ciphertext from its parts. -/
def assemble (salt : Bits (Fin 256)) (tag : Bits (Fin 1856))
    (z : Fin P.ℓB → Bits (Fin P.k ⊕ Fin P.ℓA)) (filling : Bits (Fin P.fill)) : P.Ciphertext :=
  salt ⧺ tag ⧺ (fun p => z p.1 p.2) ⧺ filling

/-- Encryption, from these bits. -/
def encryptFrom (H : P.Hash) (pk : P.PublicKey) (x : P.Point) (c : Bits (CoinPosition P)) :
    P.Ciphertext :=
  let tag i := c (inr (inl i))
  assemble (x ∘ inl) tag (fun j =>
    let slot := P.code.selectedSlot (masks H tag) (x ∘ inr) j
    syndrome (extendedMatrix H pk) (vectorOf P fun p => c (inr (inr (inl (j, p))))) +
      (row H (pk ∘ inl) (P.k + slot) + mask H tag slot)) fun i => c (inr (inr (inr i)))

theorem encryptWith_eq (size : Sizes P) (H : P.Hash) (pk x) (coins : ℕ → Bit) :
    encryptWith H pk x coins = encryptFrom H pk x fun p => coins (position p) := by
  simp only [encryptWith, Params.sample, sampleVectors_eq size.weight]
  rfl

variable (seed : Seed) (x : P.Point)

def getCoins (H : P.Hash) : Bits (CoinPosition P) := fun p => coins H seed x (position p)

/-- Where a bit of the stream lies in the hash function. -/
def place (sum : Bits (Fin 256)) (p : CoinPosition P) : Bits P.HashInput × Fin 1088 :=
  (hashInput 5 (position p / 1088) seed sum x, ⟨position p % 1088, Nat.mod_lt _ (by decide)⟩)

def setCoins (H : P.Hash) (c : Bits (CoinPosition P)) : P.Hash :=
  fun q i => extend (place seed x (chainSum H seed x)) c (fun p => H p.1 p.2) (q, i)

variable {seed x} {H H' : P.Hash} {c : Bits (CoinPosition P)}

theorem setCoins_of_not_inStream {q} (h : ¬ InStream seed x H q) : setCoins seed x H c q = H q :=
  funext fun _ => extend_apply' _ _ _ fun ⟨_, e⟩ =>
    h ((Prod.mk.inj e).1 ▸ ⟨rfl, useOf_hashInput, rfl⟩)

theorem sameOff_setCoins : SameOff x H (setCoins seed x H c) :=
  fun _ h => (setCoins_of_not_inStream fun s => h ⟨s.1, .inl s.2.1⟩).symm

theorem agree_setCoins : Agree 6 (setCoins seed x H c) H :=
  fun _ h => setCoins_of_not_inStream fun s => absurd (h.symm.trans s.2.1) (by decide)

theorem isPart_coins (size : Sizes P) (seed) (x : P.Point) :
    IsPart (getCoins seed x) (setCoins seed x) := by
  have small (p : CoinPosition P) : position p / 1088 < 2 ^ 56 := by
    have := position_lt p; have := size.sender; omega
  have part (sum) := isPart_extend (B := Bit) (e := place seed x sum) fun a b h => position_injective <| by
    have h1 := ((hashInput_inj (by decide) (small a) (small b)).1 (Prod.mk.inj h).1).1
    have h2 := Fin.mk.inj (Prod.mk.inj h).2
    omega
  have get (H : P.Hash) : getCoins seed x H = fun p =>
      H (place seed x (chainSum H seed x) p).1 (place seed x (chainSum H seed x) p).2 :=
    funext fun _ => bitAt_of_lt _ (Nat.mod_lt _ (by decide))
  refine ⟨fun H c => ?_, fun H => ?_, fun H c c' => ?_⟩
  · rw [get, chainSum_congr agree_setCoins]
    exact (part _).get_set (fun p => H p.1 p.2) c
  · rw [get]
    exact funext fun q => funext fun i => congrFun ((part _).set_get fun p => H p.1 p.2) (q, i)
  · funext q i
    rw [setCoins, chainSum_congr agree_setCoins]
    exact congrFun ((part _).set_set (fun p => H p.1 p.2) c c') (q, i)

/-- A part of a uniform object may be drawn again. -/
theorem ex_redraw {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] {get : Ω → A}
    {set : Ω → A → Ω} (h : IsPart get set) (φ : Ω → ℝ) :
    (unif Ω).ex φ = (unif A).ex fun a => (unif Ω).ex fun ω => φ (set ω a) := by
  rw [← ex_unif_comp h.law_set, ex_unif_pair, Law.ex_comm]

/-! ## The other points -/

theorem SameOff.symm (h : SameOff x H H') : SameOff x H' H := fun q hq => (h q hq).symm

theorem SameOff.agree (h : SameOff x H H') (use : ℕ) (other : ¬ (use = 5 ∨ use = 6) := by decide) :
    Agree use H' H := fun q hq => h.symm q fun u => other (hq ▸ u.2)

theorem encryptFrom_congr (h1 : Agree 1 H H') (h2 : Agree 2 H H') : encryptFrom H = encryptFrom H' := by
  unfold encryptFrom
  rw [masks_congr h2, mask_congr h2, row_congr h1, extendedMatrix_congr h1]

theorem SameOff.coins_eq (h : SameOff x H H') {y : P.Point} (ne : y ≠ x) (seed) :
    coins H' seed y = coins H seed y := by
  have same (use j v) := h.symm (hashInput use j seed v y) fun e => ne e.1
  have links (j) : link H' seed y j = link H seed y j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [link, link, ih, same]
  funext p
  simp only [coins, stream, chainSum, links, same]

theorem SameOff.encrypt_eq (h : SameOff x H H') {y : P.Point} (ne : y ≠ x) (pk) :
    encrypt H' pk y = encrypt H pk y := by
  rw [encrypt, h.coins_eq ne, encryptWith_congr (h.agree 1) (h.agree 2), encrypt]

theorem SameOff.preKey_eq (h : SameOff x H H') {y : P.Point} (ne : y ≠ x) (pk) :
    preKey H' pk y = preKey H pk y := by rw [preKey, h.coins_eq ne, preKey]

variable {pk : P.PublicKey} {ct : P.Ciphertext}

theorem encrypt_setCoins (size : Sizes P) (hpk : pk ∘ inl = seed) :
    encrypt (setCoins seed x H c) pk x = encryptFrom H pk x c := by
  rw [encrypt, encryptWith_eq size, hpk,
    encryptFrom_congr (sameOff_setCoins.agree 1) (sameOff_setCoins.agree 2)]
  exact congrArg _ ((isPart_coins size seed x).get_set H c)

theorem preKey_setCoins (size : Sizes P) (hpk : pk ∘ inl = seed) :
    preKey (setCoins seed x H c) pk x = c ∘ inl := by
  rw [preKey, hpk]
  exact congrArg (· ∘ inl) ((isPart_coins size seed x).get_set H c)

variable (x) in
/-- Decapsulation by a search that skips the point `x`. -/
def recoverExcept (H : P.Hash) (pk : P.PublicKey) (ct : P.Ciphertext) : Option Seed :=
  ((Finset.univ : Finset (Bits (Fin P.m))).toList.find? fun μ =>
    (saltOf ct ⧺ μ) ≠ x ∧ encrypt H pk (saltOf ct ⧺ μ) = ct).map fun μ => preKey H pk (saltOf ct ⧺ μ)

theorem search_congr {α β : Type} (l : List α) {p q : α → Prop} {_ : DecidablePred p}
    {_ : DecidablePred q} {f g : α → β} (test : ∀ a, p a ↔ q a) (value : ∀ a, q a → f a = g a) :
    (l.find? fun a => p a).map f = (l.find? fun a => q a).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a
    · simp [test, h, value a h]
    · rwa [List.find?_cons_of_neg (by simp [test, h]), List.find?_cons_of_neg (by simp [h])]

theorem SameOff.recoverExcept_eq (h : SameOff x H H') : recoverExcept x H' = recoverExcept x H := by
  funext pk ct
  unfold recoverExcept
  exact search_congr _ (fun _ => and_congr_right fun ne => by rw [h.encrypt_eq ne])
    fun _ found => h.preKey_eq found.1 pk

/-- The answer for a ciphertext other than that of `x` does not depend on the stream of `x`. -/
theorem SameOff.recover_eq (h : SameOff x H H') (ne : encrypt H' pk x ≠ ct) :
    recoverBySearch H' pk ct = recoverExcept x H pk ct := by
  rw [← h.recoverExcept_eq]
  unfold recoverBySearch recoverExcept
  exact search_congr _ (fun _ => ⟨fun valid => ⟨fun e => ne (e ▸ valid), valid⟩, And.right⟩)
    fun _ _ => rfl

/-- The end of the tag of a ciphertext. -/
def tagEnd (ct : P.Ciphertext) : Block := fun i => tagOf ct ⟨768 + i, by omega⟩

theorem encrypt_ne (hpk : pk ∘ inl = seed) (h : H (tagInput seed x H) ≠ tagEnd ct) :
    encrypt H pk x ≠ ct := by
  rintro rfl
  refine h (funext fun i => ?_)
  show _ = coins H (pk ∘ inl) x (320 + (768 + i))
  rw [hpk, coins, stream, show (320 + (768 + i.1)) / 1088 = 1 by omega,
    show (320 + (768 + i.1)) % 1088 = i by omega, bitAt_val, tagInput]

end ShannonKEM.KEM.Chain
