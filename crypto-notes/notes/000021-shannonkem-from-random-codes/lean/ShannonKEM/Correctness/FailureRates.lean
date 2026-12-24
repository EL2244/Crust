import ShannonKEM.Correctness.Noise
import ShannonKEM.GeneralForm.Failures
import ShannonKEM.Hashing.KeyGeneration
/-!
# From the message code to the hash function

The bound of `DecryptionFailures.lean` is for uniform masks and uniform bits for the sender's
vectors. A random hash function supplies both: every tag has its own independent masks.
-/
noncomputable section
namespace ShannonKEM.KEM.Correctness
open Sum Params Bridge
variable {P : Params}

section
variable (T : ℕ → ℕ → Bit) (e : Fin P.ℓA → P.SecretVector) (μ : Bits (Fin P.m))

/-- The probability over the sender's vectors that `μ` is not decodable, for the masks `g`. -/
def rateForMasks (g : P.code.Masks) : ℝ :=
  (unif (Bits (Fin (64 * (P.ℓB * P.t))))).pr fun b => ¬ P.code.Decodable (P.code.read g) T
    (P.code.received (P.code.read g) T e (Slots.sampleVectors P.k P.ℓB P.t b) μ) μ

theorem cast_failureProb :
    (P.code.failureProb T P.k P.t e μ : ℝ) = (unif P.code.Masks).ex (rateForMasks T e μ) := by
  rw [Slots.MessageCode.failureProb, cast_avg]
  exact Law.ex_congr _ fun _ => cast_Pr _

/-- The failure probability of a key, for the worst decoding table and message. -/
def keyRate : ℝ :=
  ⨆ p : (ℕ → ℕ → Bit) × Bits (Fin P.m), (unif P.code.Masks).ex (rateForMasks p.1 e p.2)

theorem le_keyRate : (unif P.code.Masks).ex (rateForMasks T e μ) ≤ keyRate e :=
  le_ciSup (f := fun p : (ℕ → ℕ → Bit) × Bits (Fin P.m) => (unif P.code.Masks).ex (rateForMasks p.1
    e p.2)) ⟨1, by rintro _ ⟨p, rfl⟩; exact Law.ex_le_const _ fun _ => Law.pr_le_one _ _⟩ (T, μ)

theorem keyRate_nonneg : 0 ≤ keyRate e :=
  (Law.const_le_ex _ fun _ => Law.pr_nonneg _ _).trans (le_keyRate 0 e 0)

end

/-- The failure probability of a key has mean at most `δ`, and is at most `δ'` if the key passes the
overlap test, as it almost always does. -/
structure KeyRates (P : Params) (δ δ' : ℝ) : Prop where
  mean : (unif (Slots.Samples P.ℓA P.t)).ex (fun x => keyRate (Slots.sampleKey P.k P.overlap x)) ≤ δ
  passing : ∀ x : Slots.Samples P.ℓA P.t, Slots.PassesOverlapTest P.overlap
    (Slots.sampleKey P.k P.overlap x) → keyRate (Slots.sampleKey P.k P.overlap x) ≤ δ'
  rejection : (unif (Slots.Samples P.ℓA P.t)).pr
    (fun x => ¬ Slots.PassesOverlapTest P.overlap (Slots.sampleKey P.k P.overlap x)) ≤ 1 / 2 ^ 384

theorem KeyRates.of_bounds {δ δ' δ'' ε : ℚ}
    (bounds : P.code.FailureBounds P.k P.t P.t P.m P.overlap δ δ' δ'' ε) : KeyRates P δ δ' := by
  obtain ⟨d, bound, mean, passing, -, rejection⟩ := bounds
  have le (x : Slots.Samples P.ℓA P.t) : keyRate (Slots.sampleKey P.k P.overlap x) ≤ d x :=
    ciSup_le fun p => by rw [← cast_failureProb]; exact Rat.cast_le.2 (bound x p.1 p.2)
  refine ⟨(Law.ex_mono _ le).trans ?_, fun x h => (le x).trans (Rat.cast_le.2 (passing x h)), ?_⟩
  · rw [← cast_avg]
    exact Rat.cast_le.2 mean
  · rw [← cast_Pr]
    exact (Rat.cast_le.2 rejection).trans_eq (by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat])

/-- The masks for the first 640 bits of a tag. -/
def maskTable (H : P.Hash) (tag : Bits (Fin 640)) : P.code.Masks := fun s =>
  slice (stream640 H 2 tag)
    (if s.1 < P.slots then (8 * (s.1 / 64) + s.1 % 8) * 1088 + 128 * (s.1 / 8 % 8) else s.1 * 1088)

theorem masks_slice (H : P.Hash) (c : ℕ → Bit) :
    masks H (slice c 320) = P.code.read (maskTable H (slice c 320)) := by
  have : (slice (bitAt (slice c 320 : Bits (Fin 1856))) 0 : Bits (Fin 640)) = slice c 320 :=
    funext fun i => by rw [slice, bitAt_slice _ _ (by omega), Nat.zero_add]; rfl
  rw [masks, this]
  rfl

/-- The numbers fit into the fields of a hash input. -/
structure Fits (P : Params) : Prop where
  message : 64 ≤ P.m ∧ P.m ≤ 264
  key : P.ℓA * P.t ≤ 2 ^ 32
  sender : P.ℓB * P.t ≤ 2 ^ 32
  masks : P.slots + P.code.n ≤ 2 ^ 32

theorem law_maskTable (fits : Fits P) : law (maskTable (P := P)) = unif _ := by
  let start (s : ℕ) :=
    if s < P.slots then (8 * (s / 64) + s % 8) * 1088 + 128 * (s / 8 % 8) else s * 1088
  have := law_streams (P := P) (use := 2) (ι := (Bits (Fin 640) × Fin
      (P.slots + P.code.n)) × Fin 128) (by decide) (fun i => slice (bitAt i.1.1) 0) (fun _ => 0)
      (fun i => slice (bitAt i.1.1) 320 ⧺ slice (bitAt i.1.1) 576) (fun i => start i.1.2 + i.2) (by
      rintro ⟨⟨_, s, hs⟩, i, hi⟩
      have := fits.masks
      simp only [start]
      split <;> omega)
    (by
      rintro ⟨⟨tag, s, hs⟩, i, hi⟩ ⟨⟨tag', s', hs'⟩, i', hi'⟩ seed - point position
      obtain rfl : tag = tag' := eq_of_fields640 fits.message.1 seed point
      obtain ⟨rfl, rfl⟩ : s = s' ∧ i = i' := by
        have block (s i : ℕ) (hi : i < 128) :
            (start s + i) / 1088 = if s < P.slots then 8 * (s / 64) + s % 8 else s := by
          simp only [start]
          split <;> omega
        have blocks :=
          (block s i hi).symm.trans ((congrArg (· / 1088) position).trans (block s' i' hi'))
        simp only [start] at position
        split_ifs at position blocks <;> rw [blocks] at position <;> omega
      rfl)
  exact law_curried (law_curried this)

/-- The failure probability of a message, once the rows and the masks of all tags are fixed. -/
def messageRate (H : P.Hash) (sk : P.SecretKey) (μ : Bits (Fin P.m)) : ℝ :=
  (unif (Bits (Fin 640))).ex fun tag => rateForMasks (decodingTable H sk) sk.vectors μ
    (maskTable H tag)

theorem decodingTable_congr {H H' : P.Hash} (h : Agree 1 H H') :
    decodingTable H = decodingTable H' := by
  unfold decodingTable
  rw [row_congr h]

theorem maskTable_congr {H H' : P.Hash} (h : Agree 2 H H') : maskTable H = maskTable H' := by
  unfold maskTable
  rw [stream640_congr h]

/-- With uniform randomness for the sender, decryption fails at most at that rate. -/
theorem pr_failure_le (X : P.Implementation) (H : P.Hash) (sk : P.SecretKey)
    (x : P.Point) {Ω : Type} [Finite Ω] [Nonempty Ω] (c : Ω → ℕ → Bit)
    (uniform : law (fun ω (i : Fin (2176 + 64 * (P.ℓB * P.t))) => c ω i) = unif _) :
    (unif Ω).pr (fun ω => X.decrypt H sk (encryptWith H (publicKey H sk) x (c ω)) ≠ x ∘ inr) ≤
    messageRate H sk (x ∘ inr) := by
  let split : Bits (Fin (2176 + 64 * (P.ℓB * P.t))) →+ Bits (Fin 640) × Bits
      (Fin (64 * (P.ℓB * P.t))) :=
    { toFun := fun b => (fun i => b ⟨320 + i, by omega⟩, fun i => b ⟨2176 + i, by omega⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have onto : Function.Surjective split := fun p =>
    ⟨fun i => if i.1 < 2176 then bitAt p.1 (i.1 - 320) else bitAt p.2 (i.1 - 2176), Prod.ext
      (funext fun i => (ite_eq_left (show 320 + i.1 < 2176 by omega)).trans (by simp))
      (funext fun i => (ite_eq_right (show ¬ 2176 + i.1 < 2176 by omega)).trans (by simp))⟩
  let Fails (p : Bits (Fin 640) × Bits (Fin (64 * (P.ℓB * P.t)))) : Prop :=
    ¬ P.code.Decodable (P.code.read (maskTable H p.1)) (decodingTable H sk)
      (P.code.received (P.code.read (maskTable H p.1)) (decodingTable H sk) sk.vectors
        (Slots.sampleVectors P.k P.ℓB P.t p.2) (x ∘ inr)) (x ∘ inr)
  calc _ ≤ (unif Ω).pr fun ω => Fails (slice (c ω) 320, slice (c ω) 2176) :=
        Law.pr_mono _ fun ω wrong decodable =>
          wrong (decrypt_of_decodable X H sk x (c ω) (by rw [masks_slice]; exact decodable))
    _ = (unif _).pr Fails :=
      pr_unif_comp ((law_comp uniform split).trans (law_of_surjective split onto)) Fails
    _ = _ := pr_unif_prod Fails

/-- Draw the masks, and then the sender's randomness. The exchange fails at most at the rate of the
key. -/
theorem ex_disagreement_le (fits : Fits P) (X : P.Implementation) (H : P.Hash) (sk : P.SecretKey)
    (x : P.Point) (Agrees : P.Hash → Prop)
    (agrees : ∀ H, X.decrypt H sk (encrypt H (publicKey H sk) x) = x ∘ inr → Agrees H) :
    ((unif P.Hash).ex fun G => (unif P.Hash).pr fun G' => ¬ Agrees (withUse 5 G' (withUse 2 G H))) ≤
      keyRate sk.vectors := by
  have sender (H : P.Hash) :
      (unif P.Hash).pr (fun G => ¬ Agrees (withUse 5 G H)) ≤ messageRate H sk (x ∘ inr) := by
    refine le_trans ?_
      (pr_failure_le X H sk x (fun G : P.Hash => stream G 5 sk.seed (chainSum H sk.seed x) x)
        (law_stream (by decide) _ _ _ (fun i => by have := fits.sender; omega) Fin.val_injective))
    refine Law.pr_mono _ fun G wrong right => wrong (agrees _ ?_)
    rw [encrypt, X.decrypt_congr (agree_withUse 1 5 G H) (agree_withUse 2 5 G H),
      encryptWith_congr (agree_withUse 1 5 G H) (agree_withUse 2 5 G H),
      publicKey_congr (agree_withUse 1 5 G H), coins, chainSum_congr (agree_withUse 6 5 G H),
      stream_congr (agree_withUse_self 5 G H)]
    exact right
  refine (Law.ex_mono _ fun G => sender _).trans
    (le_trans ?_ (le_keyRate (decodingTable H sk) _ (x ∘ inr)))
  simp only [messageRate, fun G => decodingTable_congr (agree_withUse 1 2 G H),
    fun G => maskTable_congr (agree_withUse_self 2 G H)]
  rw [ex_unif_comp (law_maskTable fits) fun g => (unif (Bits (Fin 640))).ex fun tag =>
    rateForMasks (decodingTable H sk) sk.vectors (x ∘ inr) (g tag), Law.ex_comm]
  refine Law.ex_le_const _ fun tag => ?_
  rw [unif_pi fun _ : Bits (Fin 640) => P.code.Masks]
  exact (Law.ex_pi_apply (fun _ : Bits (Fin 640) => unif P.code.Masks) tag _).le

end ShannonKEM.KEM.Correctness
