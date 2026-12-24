import Shared.Cryptography.Noise.Encryption
import OTThreshold.Background.Hidden
import OTThreshold.WeakOT.FromOutputs

/-! # OT, as defined here, follows from a standard assumption

The receiver sends two public keys, a real one in the place of his choice and a random string in the other, and the sender
encrypts one of her bits under each. With Alekhnovich's scheme, which rests on LPN, this is a weak OT that leaks nothing and
errs almost half of the time. Theorem 14.1, and so the threshold, makes an OT of it. So if LPN is hard, then `OTExists` is
true and the hypotheses of those theorems can be met. -/

noncomputable section
namespace OTThreshold.Sanity
open Complexity Cryptography Filter

/-! ## The protocol at one length -/

section
variable {α PK SK CT G R : Type} (gen : G → PK × SK) (encrypt : PK × F2 → R → CT) (decrypt : SK → CT → Option F2)

/-- Moves the first entry of a pair to the place `c`, and that place to the front. -/
def place (c : F2) (x : α × α) : α × α := if c = 0 then x else (x.2, x.1)

/-- The sender uses the first half of her coins, as two bits with the coins to encrypt them. The receiver uses the second
half of his, as a choice, the coins of the real key, and the random key. -/
abbrev Coins (PK G R : Type) := ((F2 × R) × F2 × R) × F2 × G × PK

def keys : Coins PK G R → PK × PK := fun (_, c, g, random) => place c ((gen g).1, random)

def texts : Coins PK G R × PK × PK → CT × CT :=
  fun ((((m₀, r₀), m₁, r₁), _), k₀, k₁) => (encrypt (k₀, m₀) r₀, encrypt (k₁, m₁) r₁)

variable [Finite PK] [Nonempty PK] [Finite G] [Nonempty G] [Finite R] [Nonempty R]

abbrev twoKeys : Source Sent Received :=
  Source.coins (Coins PK G R)
    |>.talk (fun _ y => keys gen y)
    |>.talk (fun x _ => texts encrypt x)
    |>.map (fun (((bits, _), _), _) j => (place j bits).1.1)
      fun (((_, c, g, _), _), texts) => (c, (decrypt (gen g).2 (place c texts).1).getD 0)

/-- The sender's view can be made up from the two keys. -/
def senderView (k : PK × PK) : Law ((Coins PK G R × PK × PK) × CT × CT) := law fun x => ((x, k), texts encrypt (x, k))

theorem ex_forSender (φ : _ → ℝ) : (twoKeys gen encrypt decrypt).forSender.ex φ = (unif F2).ex fun c =>
    ((((law gen).map Prod.fst).prod (unif PK)).map (place c)).ex fun k => (senderView encrypt k).ex fun v => φ (v, c) := by
  simp only [Source.forSender, senderView, Law.ex_map, ex_law]
  rw [Law.ex_prod', ex_unif_pair]
  simp only [keys, Law.ex_const, Law.ex_prod]
  exact (ex_unif_pair _).trans (Law.ex_congr _ fun _ => ex_unif_pair _)

/-- The receiver's view, with the chosen bit, can be made up from the random key and the ciphertext under it. -/
def receiverView (other : PK × CT) : Law (((Coins PK G R × PK × PK) × CT × CT) × F2) :=
  law fun w : ((F2 × R) × F2 × R) × F2 × G × F2 × R =>
    let y : Coins PK G R := (w.1, w.2.1, w.2.2.1, other.1)
    (((y, keys gen y), place w.2.1 (encrypt ((gen w.2.2.1).1, w.2.2.2.1) w.2.2.2.2, other.2)), w.2.2.2.1)

theorem ex_forReceiver (φ : _ → ℝ) : (twoKeys gen encrypt decrypt).forReceiver.ex φ = (unif F2).ex fun m =>
    ((unif PK).bind fun k => (law (encrypt (k, m))).map (k, ·)).ex fun x =>
      (receiverView gen encrypt x).ex fun v => φ (v, m) := by
  have twice (c : F2) (x : (F2 × R) × F2 × R) : place c (place c x) = x := by unfold place; split_ifs <;> rfl
  let reorder : (F2 × G × PK) × F2 × PK × R × ((F2 × R) × F2 × R) × F2 × G × F2 × R ≃ Coins PK G R × Coins PK G R :=
    { toFun := fun (spare, m, k, r, spare', c, g, chosen) => ((place c (chosen, m, r), spare), spare', c, g, k)
      invFun := fun ((x, spare), spare', c, g, k) =>
        (spare, (place c x).2.1, k, (place c x).2.2, spare', c, g, (place c x).1)
      left_inv _ := by simp [twice]
      right_inv _ := by simp [twice] }
  simp only [Source.forReceiver, Law.ex_map, Law.ex_bind, receiverView, ex_law]
  rw [unif_prod_unif, ← ex_unif_equiv reorder, ex_unif_pair]
  refine (Law.ex_congr _ fun _ => ?_).trans (Law.ex_const ..)
  iterate 3 refine (ex_unif_pair _).trans (Law.ex_congr _ fun _ => ?_)
  refine Law.ex_congr _ fun ⟨_, c, _, _⟩ => ?_
  rcases F2.eq_zero_or_one c with rfl | rfl <;> rfl

theorem error_twoKeys {δ : ℝ}
    (correct : ∀ m, ((unif G).ex fun g => (unif R).pr fun r => decrypt (gen g).2 (encrypt ((gen g).1, m) r) ≠ some m) ≤ δ) :
    (twoKeys gen encrypt decrypt).error ≤ δ := by
  classical
  let wrong (g : G) (x : F2 × R) : ℝ := if decrypt (gen g).2 (encrypt ((gen g).1, x.1) x.2) ≠ some x.1 then 1 else 0
  calc _ ≤ (unif (Coins PK G R)).ex fun y => (unif (Coins PK G R)).ex fun x => wrong y.2.2.1 (place y.2.1 x.1).1 := by
        simp only [Source.error, Source.outputs, Law.pr_eq, Law.ex_map, Law.ex_prod']
        refine Law.ex_mono _ fun ⟨_, c, _⟩ => Law.ex_mono _ fun x => ?_
        rcases F2.eq_zero_or_one c with rfl | rfl <;>
          simp only [wrong, place, texts, keys, ite_true, one_ne_zero, ite_false] <;> split_ifs <;> simp_all
    _ ≤ δ := by
      simp only [ex_unif_pair, Law.ex_const]
      refine Law.ex_le_const _ fun c => le_of_eq_of_le ?_ ((unif F2).ex_le_const correct)
      rw [(unif F2).ex_comm (unif G)]
      rcases F2.eq_zero_or_one c with rfl | rfl <;>
        simp only [wrong, place, ite_true, one_ne_zero, ite_false, Law.ex_const, Law.pr_eq]

end

/-! ## Security -/

/-- A bit is hidden if the view can be made up from something that looks the same for both of its values. -/
theorem hidden_of_indistinguishable {X V : ℕ → Type} [∀ κ, Coded (X κ)] [∀ κ, Coded (V κ)] {μ : F2 → ∀ κ, Law (X κ)}
    {K : ∀ κ, X κ → Law (V κ)} {ρ : ∀ κ, Law (V κ × F2)}
    (eq : ∀ κ φ, (ρ κ).ex φ = (unif F2).ex fun b => (μ b κ).ex fun x => (K κ x).ex fun v => φ (v, b))
    (alike : UniformlyIndistinguishable (μ 0) (μ 1)) (hK : PPT K) : Hidden .univ ρ :=
  hidden_iff_guessCorrelation.2 fun D hD => by
    refine negligibleOn_univ.2 <| (alike (fun κ x => (K κ x).bind (D κ)) (by efficient [hK.call, hD.call])).trans_abs_le
      fun κ => le_of_eq ?_
    have signs (b : F2) := Law.ex_bitSign ((μ b κ).bind fun x => (K κ x).bind (D κ)) fun b => b
    simp only [Law.ex_bind] at signs
    simp only [guessCorrelation, eq, Law.ex_const_mul, ex_unif_F2, signs, bitSign_zero, bitSign_one, advantage, abs_abs]
    exact (congrArg _ (by ring)).trans (abs_sub_comm _ _)

/-- The PPT protocol that has the views `μ` keeps the secrets that they keep. -/
theorem exists_secure_protocol {A B : ℕ → Type} [∀ κ, Coded (A κ)] [∀ κ, Coded (B κ)] {μ : ∀ κ, Law (A κ × B κ)} {I : Set ℕ}
    (hμ : Generated μ) {x : ∀ κ, A κ → Sent} {y : ∀ κ, B κ → Received} (hx : Efficient x) (hy : Efficient y)
    (sender : Hidden I fun κ => Source.forSender ⟨μ κ, x κ, y κ⟩)
    (receiver : Hidden I fun κ => Source.forReceiver ⟨μ κ, x κ, y κ⟩) :
    ∃ π : ℕ → Protocol Sent Received, IsPPT π ∧ (Hidden I fun κ => (π κ).source.forSender) ∧
      (Hidden I fun κ => (π κ).source.forReceiver) ∧ ∀ κ, (π κ).source.error = Source.error ⟨μ κ, x κ, y κ⟩ := by
  obtain ⟨π, φ, ψ, hπ, hφ, hψ, image⟩ := hμ.exists_protocol_with_outputs hx hy
  refine ⟨π, hπ, ?_, ?_, fun κ => ?_⟩
  · simp only [Source.forSender, image fun v _ _ r => (v, r.1)]
    exact sender.map hφ
  · simp only [Source.forReceiver, image fun _ v m r => ((v, m r.1), m (1 - r.1))]
    exact receiver.map (g := fun κ (v : B κ × F2) => (ψ κ v.1, v.2)) (by efficient [hψ.call])
  · simp only [Source.error, Source.outputs, image fun _ _ m r => (m, r)]

variable {PK SK CT : ℕ → Type} [∀ κ, Coded (PK κ)] [∀ κ, Bits (PK κ)] [∀ κ, Coded (Idx (PK κ))] [∀ κ, AddCommGroup (PK κ)]
  [∀ κ, LinearBits (PK κ)] [∀ κ, Finite (PK κ)] [∀ κ, Coded (SK κ)] [∀ κ, Coded (CT κ)]

/-- Encryption that is right more often than not gives OT, if its keys look random and a random key hides the message. -/
theorem otExists_of_randomKeys {E : ∀ κ, Encryption (PK κ) (SK κ) F2 (CT κ)} (hE : Encryption.IsEfficient E) {δ : ℝ}
    (lt : δ < 1 / 2) (correct : ∀ᶠ κ in atTop, (E κ).Correct δ)
    (random : Indistinguishable (fun κ => (E κ).gen.map Prod.fst) fun κ => unif (PK κ))
    (hides : UniformlyIndistinguishable (fun κ => (unif (PK κ)).bind fun k => ((E κ).enc k 0).map (k, ·))
      fun κ => (unif (PK κ)).bind fun k => ((E κ).enc k 1).map (k, ·))
    (space : PSpace enc PK := by ptime) (short : Bounded enc PK := by ptime) : OTExists := by
  obtain ⟨r, gen, hr, hgen, gen_eq⟩ := hE.gen
  obtain ⟨s, encrypt, hs, hencrypt, enc_eq⟩ :=
    (ppt_iff.1 hE.enc).common (f := fun (κ : ℕ) (x : PK κ × F2) => (E κ).enc x.1 x.2) (by ptime)
  replace hencrypt : Efficient fun κ => Function.uncurry (encrypt κ) := by efficient
  replace enc_eq (κ : ℕ) (k : PK κ) (m : F2) : (E κ).enc k m = law (encrypt κ (k, m)) := enc_eq κ (k, m)
  replace hr := hr.ptime
  let S (κ : ℕ) := twoKeys (gen κ) (encrypt κ) (E κ).dec
  have sender : Hidden .univ fun κ => (S κ).forSender := by
    refine hidden_of_indistinguishable (fun κ => ex_forSender _ _ _) (Indistinguishable.uniformly ?_)
      (by unfold senderView texts; efficient [hencrypt.call₂])
    simp only [← gen_eq]
    exact ((random.prod (.refl _)).trans ((Indistinguishable.refl _).prod random.symm)).trans
      (.of_eq fun _ => (Law.prod_map_swap ..).symm)
  have receiver : Hidden .univ fun κ => (S κ).forReceiver :=
    hidden_of_indistinguishable (fun κ => ex_forReceiver _ _ _) (by simpa only [enc_eq] using hides)
      (by unfold receiverView keys place; efficient [hencrypt.call₂, hgen.call])
  have generated : Generated fun κ => (S κ).views :=
    ((generated_coins fun κ => Coins (PK κ) (Str (r κ)) (Str (s κ))).bobSends (g := fun κ => keys (gen κ))
      (by unfold keys place; efficient [hgen.call])).aliceSends (f := fun κ => texts (encrypt κ))
      (by unfold texts; efficient [hencrypt.call₂])
  obtain ⟨π, hπ, sender, receiver, error⟩ := exists_secure_protocol generated (x := fun κ => (S κ).outA)
    (y := fun κ => (S κ).outB) (by dsimp only [S, place]; efficient)
    (by dsimp only [S, place]; efficient [hE.dec.call₂, hgen.call]) sender receiver
  refine (weak_ot_from_outputs 0 0 δ le_rfl le_rfl (by norm_num) (by simp; linarith)).2 π hπ _
    ⟨fun f => ((hidden_iff (V := View Unit)).1 sender f).limsupLE,
      fun f => ((hidden_iff (V := View Unit × F2)).1 receiver f).limsupLE, .of_eventually (along_le_atTop ?_)⟩
  filter_upwards [correct] with κ correct
  simp only [Encryption.Correct, Encryption.error, gen_eq, enc_eq] at correct
  exact (error κ).trans_le (error_twoKeys _ _ _ correct)

/-- LPN at the noise rate `O(1 / √k)` gives OT. -/
theorem otExists_of_lpn {η : ℕ → ℝ} {C : ℕ} (hard : DecisionLPN Polynomially η) (pos : 0 < C)
    (low : ∀ᶠ k : ℕ in atTop, k * η k ^ 2 ≤ C) : OTExists := by
  have rounded : DecisionLPN Polynomially (Alekhnovich.rate C) := hard.more_noise <| by
    filter_upwards [low, eventually_ge_atTop (16 * C)] with k low large
    obtain ⟨small, below, -⟩ := Alekhnovich.rate_spec pos large
    exact ⟨(abs_le_of_sq_le_sq' (le_of_mul_le_mul_left (low.trans below) (Nat.cast_pos.2 (by omega)))
      Alekhnovich.rate_pos.le).2, by linarith⟩
  have sparse := rounded.normalForm (((Shared.PolyBounded.const 2).mul .id).add (.const 1))
  have texts (m : F2) : Indistinguishable _ _ :=
    Level.imp sparse (by monotonic) (.of_forall fun _ _ _ h => Alekhnovich.ciphertext_indist h m)
  exact otExists_of_randomKeys (Alekhnovich.isEfficient C) (sub_lt_self _ (by positivity))
    ((eventually_ge_atTop (16 * C)).mono fun _ => Alekhnovich.correct_at_rate pos)
    (Level.imp sparse (by monotonic) (.of_forall fun _ _ _ => Alekhnovich.key_indist))
    ((texts 0).trans (texts 1).symm).uniformly

end OTThreshold.Sanity
