import ConstantNoise.Simulation.Uses

/-!
# Different uses have different inputs

So each part of the scheme depends on the oracle only through the outputs for its own uses.
-/

noncomputable section
namespace ConstantNoise
open Parameters

theorem word_inj {i j : ℕ} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) : word i = word j ↔ i = j :=
  ⟨Complexity.bin_injOn hi hj, congrArg word⟩

theorem word_val_inj {l : ℕ} (hl : l ≤ 2 ^ 64) {i j : Fin l} : word i = word j ↔ i = j := by
  rw [word_inj (i.2.trans_le hl) (j.2.trans_le hl), Fin.ext_iff]

namespace Use

def inputLength : Use → ℕ
  | row .. | band .. | offset .. => 384
  | set .. | secret .. | coin .. => 640
  | chain .. => 1024
  | message .. => 832
  | seeds .. => 960
  | key .. => 83607872
  | code .. => 448

theorem length_input (u : Use) : u.input.length = u.inputLength := by
  cases u <;> simp only [input, length_toBits, bitLength_prod, bitLength_array, bitLength_F2, inputLength]
  rw [L_eq, k_eq]

/-- Uses with the same function and the same length have different constants in their last word but one. -/
def domain : Use → Option ℕ
  | set .. => some 10
  | secret .. => some 3
  | coin .. => some 5
  | band .. => some 8
  | offset .. => some 2
  | _ => none

theorem input_of_domain {u : Use} {d : ℕ} (h : u.domain = some d) :
    d < 2 ^ 64 ∧ ∃ (seed : List F2) (i : Str 64), u.input = seed ++ toBits (word d, i) := by
  cases u <;> cases h <;> refine ⟨by norm_num, ?_⟩
  case set s j => exact ⟨toBits s, word j, toBits_prod _ _⟩
  case band s j => exact ⟨toBits s, word j, toBits_prod _ _⟩
  case offset s j => exact ⟨toBits s, word j, toBits_prod _ _⟩
  case secret σ rnd j => exact ⟨toBits σ ++ toBits rnd, word j, by simp only [input, toBits_prod, List.append_assoc]⟩
  case coin σ rnd j => exact ⟨toBits σ ++ toBits rnd, word j, by simp only [input, toBits_prod, List.append_assoc]⟩

theorem domain_eq {u v : Use} (h : u.input = v.input) (d e : ℕ) (hu : u.domain = some d) (hv : v.domain = some e) :
    d = e := by
  obtain ⟨hd, s, i, eu⟩ := input_of_domain hu
  obtain ⟨he, t, j, ev⟩ := input_of_domain hv
  rw [eu, ev] at h
  exact (word_inj hd he).1 (Prod.mk.inj (toBits_injective (List.append_inj' h (by simp only [length_toBits])).2)).1

theorem input_injective {u v : Use} (shake : u.shake = v.shake) (h : u.input = v.input) : u = v := by
  have length : u.inputLength = v.inputLength := by rw [← length_input, h, length_input]
  have same := domain_eq h
  have hn := @word_val_inj n (by rw [n_eq]; norm_num)
  have hL := @word_val_inj L (by rw [L_eq]; norm_num)
  cases u <;> cases v <;> simp only [inputLength, Nat.reduceEqDiff] at length <;>
    simp only [Use.shake, reduceCtorEq] at shake
  case code.code r g i r' g' i' =>
    have e := toBits_injective (α := Str 384 × Str 64) h
    rw [Prod.mk.injEq, word_inj (by omega) (by omega)] at e
    rw [e.1, show g = g' by omega, show i = i' by omega]
  case set.secret | set.coin | secret.set | secret.coin | coin.set | coin.secret | band.offset | offset.band =>
    exact absurd (same _ _ rfl rfl) (by decide)
  all_goals
    simp only [input, toBits_injective.eq_iff] at h
    simpa [hn, hL, word_val_inj] using h

end Use

/-! ## The scheme in terms of the uses -/

variable (H : Hash)

theorem seeds_eq (sk : SecretKey) : seeds H sk = H.get (.seeds sk) := rfl

theorem secretSets_eq (sk : SecretKey) : secretSets H sk = fun j => readSet (H.output (.set (seeds H sk).1 j)) := rfl

theorem matrixA_eq (seedA : Str 256) : matrixA H seedA = fun i => H.get (.row seedA i) := rfl

theorem keyHash_eq (pk : PublicKey) : keyHash H pk = H.get (.key pk) := rfl

theorem publicString_eq (σ : Str 256) :
    publicString H σ = (fun i => H.get (.band σ i), fun i => H.get (.offset σ i)) := rfl

theorem senderSecrets_eq (σ rnd : Str 256) : senderSecrets H σ rnd = fun r => H.get (.secret σ rnd r) := rfl

theorem senderCoins_eq (σ rnd : Str 256) : senderCoins H σ rnd = fun i => H.get (.coin σ rnd i) := rfl

theorem codePlace_block (j : Fin L) (r : Fin 64) : (codePlace j r).1.2.val = (64 * j.modNat.val + r.val) / 42 := by
  have := j.modNat.2.trans_eq P_eq
  rw [codePlace, Fin.val_ofNat]
  omega

theorem innerCode_eq (r₀ : Str 384) : innerCode H r₀ = innerCodeOf fun p => H.get (.code r₀ p.1 p.2) := by
  funext j r
  simp only [innerCodeOf, Hash.get, Hash.output, Use.shake, Use.input, codePlace_block]
  rfl

/-- The input of step `j + 1` of a chain. -/
def Hash.stepInput (ch : Chain) (j : ℕ) : ChainInput := ch.input j (chainBlock H ch.1 ch.2 j)

theorem chainBlock_succ (ch : Chain) (j : ℕ) : chainBlock H ch.1 ch.2 (j + 1) = H.get (.chain (H.stepInput ch j)) := by
  rw [chainBlock]; rfl

def slowParts (ξ : Str 704) : SlowParts := reread (slow H ξ)

/-- Enc, given the matrix and the hash of the public key. -/
def encryptWith (M : KeyMatrix) (h : Str 256) (salt : Salt) (m : Message) : Option (Ciphertext × SharedKey) :=
  let s := slowParts H (messageInput h salt m)
  (compressedBody M m (randomness H s.1 s.2.2.1)).map (headerOf salt (tag H (messageInput h salt m)) s).attach

theorem encrypt_eq (pk : PublicKey) (salt : Salt) (m : Message) :
    encrypt H pk salt m = encryptWith H (matrixM H pk) (keyHash H pk) salt m := by
  simp only [encrypt, encryptWith, slowParts, compressedBody, randomness]
  rfl

theorem encaps_eq (pk : PublicKey) (z : Str 512) {salt : Salt} {bytes : MessageBytes}
    (h : H.get (.message (keyHash H pk) z) = (salt, bytes)) : encaps H pk z = encrypt H pk salt (messageOf bytes) := by
  rw [encaps, show H.shake256 (keyHash H pk, z, word 0) = (salt, bytes) from h]

/-! ## Oracles that differ in few places -/

/-- `H'` differs from `H` only at the inputs of the uses in `S`, and for a step of a chain only in the first block. -/
structure Hash.DiffersOnly (H' H : Hash) (S : Use → Prop) : Prop where
  elsewhere : ∀ f x, (∀ u, S u → ¬ (f = u.shake ∧ x = u.input)) → H' f x = H f x
  later : ∀ x i, 1088 ≤ i → H'.output (.chain x) i = H.output (.chain x) i

namespace Hash.DiffersOnly
variable {H} {H' H'' : Hash} {S S' : Use → Prop}

theorem refl : H.DiffersOnly H S := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable (h : H'.DiffersOnly H S)
include h

theorem mono (le : ∀ u, S u → S' u) : H'.DiffersOnly H S' :=
  ⟨fun f x no => h.elsewhere f x fun u hu => no u (le u hu), h.later⟩

theorem trans (h' : H.DiffersOnly H'' S) : H'.DiffersOnly H'' S :=
  ⟨fun f x no => (h.elsewhere f x no).trans (h'.elsewhere f x no), fun x i hi => (h.later x i hi).trans (h'.later x i hi)⟩

theorem output {u : Use} (no : ¬ S u) : H'.output u = H.output u :=
  h.elsewhere _ _ fun _ hv e => no (Use.input_injective e.1 e.2 ▸ hv)

theorem matrixA {seedA : Str 256} (no : ∀ i, ¬ S (.row seedA i)) : matrixA H' seedA = matrixA H seedA := by
  simp only [matrixA_eq, Hash.get, h.output (no _)]

theorem keyHash {pk : PublicKey} (no : ¬ S (.key pk)) : keyHash H' pk = keyHash H pk := by
  simp only [keyHash_eq, Hash.get, h.output no]

theorem innerCode {r₀ : Str 384} (no : ∀ g i, ¬ S (.code r₀ g i)) : innerCode H' r₀ = innerCode H r₀ := by
  simp only [innerCode_eq, Hash.get, h.output (no _ _)]

theorem publicString {σ : Str 256} (band : ∀ i, ¬ S (.band σ i)) (offset : ∀ i, ¬ S (.offset σ i)) :
    publicString H' σ = publicString H σ := by
  simp only [publicString_eq, Hash.get, h.output (band _), h.output (offset _)]

theorem senderSecrets {σ rnd : Str 256} (no : ∀ r, ¬ S (.secret σ rnd r)) :
    senderSecrets H' σ rnd = senderSecrets H σ rnd := by
  simp only [senderSecrets_eq, Hash.get, h.output (no _)]

theorem senderCoins {σ rnd : Str 256} (no : ∀ i, ¬ S (.coin σ rnd i)) : senderCoins H' σ rnd = senderCoins H σ rnd := by
  simp only [senderCoins_eq, Hash.get, h.output (no _)]

theorem chainBlock (ch : Chain) {count : ℕ} (no : ∀ j < count, ¬ S (.chain (H.stepInput ch j))) :
    chainBlock H' ch.1 ch.2 count = chainBlock H ch.1 ch.2 count := by
  induction count with
  | zero => rfl
  | succ j ih =>
    rw [chainBlock_succ, chainBlock_succ, Hash.stepInput, ih fun i hi => no i (by omega)]
    exact congrArg ofBits (h.output (no j (by omega)))

end Hash.DiffersOnly

/-- The uses of step 2 of Enc. -/
def Use.OfRandomness (r₀ : Str 384) (rnd : Str 256) : Use → Prop
  | .code r _ _ => r = r₀
  | .band σ _ | .offset σ _ => σ = reread r₀
  | .secret σ r _ | .coin σ r _ => σ = reread r₀ ∧ r = rnd
  | _ => False

theorem Hash.DiffersOnly.randomness {H H' : Hash} {S : Use → Prop} (h : H'.DiffersOnly H S) {r₀ : Str 384} {rnd : Str 256}
    (no : ∀ u : Use, u.OfRandomness r₀ rnd → ¬ S u) : randomness H' r₀ rnd = randomness H r₀ rnd := by
  unfold ConstantNoise.randomness
  rw [h.innerCode fun _ _ => no _ rfl, h.publicString (fun _ => no _ rfl) fun _ => no _ rfl,
    h.senderSecrets fun _ => no _ ⟨rfl, rfl⟩, h.senderCoins fun _ => no _ ⟨rfl, rfl⟩]

end ConstantNoise
