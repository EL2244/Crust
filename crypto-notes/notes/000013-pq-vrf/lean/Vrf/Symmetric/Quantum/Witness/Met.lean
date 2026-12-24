import Vrf.Symmetric.Quantum.Witness.Figures
import Vrf.Symmetric.Quantum.Witness.Budgets
import Vrf.Symmetric.Secret.Proof.Bridge
/-! # The premises of each theorem hold together at nine trees -/
noncomputable section
namespace Vrf.Symmetric.Quantum.Witness
open Classical Vrf.Core Vole Qrom AsconVrf _root_.Vrf.Symmetric.Ideal.Witness
open Common hiding right Block
open Nizk (rom)
section
variable {Q : Type} {R : Q → Type} {a o : Q → Bool} {c : Fin 2 → Q} {φ : ∀ i, R (c i) → Math.F2} {m : Q}
/-- One quantum query on two calls, and then the call m. -/
def thenAsk (c : Fin 2 → Q) (φ : ∀ i, R (c i) → Math.F2) (m : Q) : Prog Q R Prop := sums c φ >>= fun b => (fun _ => b) <$> call m
theorem thenAsk_counted (h : ∀ i, a (c i)) (hm : o m = false) : Counted a o 1 1 1 0 (thenAsk c φ m) :=
  ((sums_holds ..).1 h).bind (n := 0) fun _ => ⟨(congrArg Bool.toNat hm).le, fun _ => trivial⟩
theorem thenAsk_calls (h : ∀ i, o (c i) = false) : Law.Calls o (thenAsk c φ m) 1 :=
  Hop.calls_add (n := 0) (m := 1) (calls_sums h) fun _ => by exact ⟨Bool.toNat_le _, fun _ => trivial⟩
end
/-- The statement for the input i. -/
def at' (i : Fin 2) : St In := ⟨0, if i = 0 then 0 else 1, 0, 0, 0, ()⟩

/-! ## Digests and a key for the coins -/
abbrev keyed := withKey In (Crt.even 9 112) 136 sizes (.keyed () 0) .hashed (digests (S := form.S) form.R form.X) id rfl
/-- The error of hiding is below 2^-13 up to the work 2^100 and 2^64 requests. -/
def Small (ε : (W n W' : ℝ) → ℝ) : Prop := ∀ W n W', 0 ≤ W → W ≤ 2 ^ 100 → 0 ≤ n → n ≤ 2 ^ 64 → 0 ≤ W' → W' ≤ 2 ^ 100 → ε W n W' ≤ 1 / 2 ^ 13
theorem keyed_hides : ∃ ε, form.QHides (digests (S := form.S) form.R form.X) id rfl true ε ∧ Small (ε form.faker.stuck) := by
  have s := leanSizes form (Fintype.card_fin _) le_rfl (by decide) (Real.card_bits 256)
  refine ⟨_, (leanSalted form 128 ⟨meets.1, (constraints In _).2.1, meets.2.1, trivial⟩ rfl (by
    rw [Fintype.card_fin, Real.card_bits]; norm_num)).2, fun W n W' a b c d e f => ?_⟩
  simp only [Fintype.card_fin]
  refine (salted_le card_bits s.1 s.2 (le_of_eq (congrArg (1 / ·) card_bits)) (stuck_nonneg _) (stuck_le sizes rfl rfl rfl ..) a b c d ?_).trans (by norm_num)
  show 0 + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  rw [card_bits, zero_add]
  exact (square_le e f).trans (by norm_num)
/-- The frame of the Ascon VRF suits the hashed proof, which hides with a small error, and a key with an offset has a valid witness. -/
def Suited : Prop := let M := leanFaker form.G sizes (digests (S := form.S) form.R form.X) id rfl form.sa form.co
  let say : form.R.Say := ((), fun _ _ => ())
  Suits M (hashFrame In _) (Vole.Outer.fixed (S := form.S) form.R say).hiding say id (offset · ≠ 0) ∧
    (∃ ε, QHides M (form.tells _ M) true ε ∧ Small ε) ∧ ∃ s w, keyed.rel s w
theorem suited : Suited := by
  obtain ⟨ε, h, s⟩ := keyed_hides
  let k : Keys.Key := (1, 0, 0)
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, keyApart, meets.2.2.2.2.1.honest, meets.2.2.2.2.1.fit⟩, ⟨_, h, s⟩, _, _,
    ((meets.2.2.2.2.1.honest fun | .inl _ => Classical.arbitrary _ | .inr _ => Classical.arbitrary _).2
      ⟨(0, T.one 0 0 k, T.two 0 0 k), 0, fn k 0, 0, 0, ()⟩ k (fun e => ?_) ⟨rfl, rfl⟩ rfl rfl).1⟩
  exact absurd (congrFun e 0) (by decide)
/-- One quantum query on the salts of two statements, and a request for a proof. -/
def onValues : keyed.values.Player Prop := fun _ => thenAsk (fun i => .inl (.inr (.salt (at' i) ()))) (fun _ r => r 0) (.inr (.act (.prove 0 0 ())))
def onOutputs : (keyed.outputs Cipher.Dg).Player Prop := fun _ =>
  thenAsk (fun i => .inl (.inl (.inr (.salt (at' i) ())))) (fun _ r => r 0) (.inr (.act (.prove 0 0 ())))
/-- The premises on a frame, its oracles, its hiding, the law of values and a player. -/
def Told : Prop := keyed.Ok ∧ Quantum.Tabled (Env.random (law direct In)) all ∧ Spread (unif Block) (1 / 2 ^ 320) ∧
  (∃ ε, keyed.Hides Pt.law (hideAt true ε) ∧ Small ε) ∧
  ((∀ k, Counted Sum.isLeft onZ 1 1 1 0 (onValues k)) ∧ Sends Sum.isLeft onValues 1) ∧
  (∀ k, Counted Sum.isLeft (belowOuter onZ) 1 1 1 0 (onOutputs k)) ∧ (∀ k, Counted Sum.isLeft Normal.onHash 1 1 1 0 (onOutputs k)) ∧
    Sends Sum.isLeft onOutputs 1 ∧ AsconVrf.Meets onOutputs 1 1 0 1
theorem told : Told := by
  obtain ⟨ε, h, s⟩ := keyed_hides
  exact ⟨meets.2.2.2.2.1, tabled_law, spread_block, ⟨_, ((forms ..).2.2 _ _ h).1, s⟩,
    ⟨fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩, fun _ => thenAsk_counted (fun _ => rfl) rfl,
    fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl,
    fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩
/-- A tester with one quantum query on two salts and a challenge, and the hashes to points of keys, claims and witnesses. -/
def Testing : Prop :=
  (let A : (keyed.outputs Cipher.Dg).Tester := fun _ =>
      thenAsk (fun i => .inl (.inl (.inr (.salt (at' i) ())))) (fun _ r => r 0) (.inr (.inr (0, 0)));
    Sends Sum.isLeft A 1 ∧ ∀ k, Counted Sum.isLeft (Sum.elim all fun _ => false) 1 1 1 0 (A k)) ∧
  (∀ k, Counted Sum.isLeft (onG points) 1 1 1 0 (onValues k)) ∧ (∀ pk, Law.Calls (Sum.elim points fun _ => false) (keyed.F.read pk) 1) ∧
  (∀ pk c x y, Law.Calls points (keyed.F.claim pk c x y) 1) ∧ ∀ s k, Law.Calls points (keyed.F.witness s k) 0
theorem testing : Testing :=
  have c : (hashFrame In (Hashes In (Crt.even 9 112) 136 sizes (.keyed () 0) .hashed)).Costs _ 1 1 1 0 0 := point_costs
  ⟨⟨fun _ => thenAsk_calls fun _ => rfl, fun _ => thenAsk_counted (fun _ => rfl) rfl⟩, fun _ => thenAsk_counted (fun _ => rfl) rfl,
    c.read, claim_calls _ c, c.witness⟩
/-- One quantum query on both directions of the permutation, and a request for a proof. -/
def onPerm : Calling (keyed.outputs Cipher.Dg) := fun _ => thenAsk (fun i => .inr (i = 0, 0)) (fun _ => bit) (.inl (.inr (.act (.prove 0 0 ()))))
theorem calling : onPerm.Meets 1 1 0 1 ∧ Within 1 1 0 1 := by
  refine ⟨⟨fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩, by norm_num, counts.2.1.trans' ?_, counts.2.2.trans' ?_⟩ <;>
    (unfold Core.work; push_cast; gcongr <;> norm_num)

/-! ## Named hashes and fresh coins -/
abbrev fresh' := whole In (Crt.even 9 112) 136 sent .fresh
abbrev names := named In (Crt.even 9 112) 136 sent .fresh
def namedValues : names.values.Player Prop := fun _ => thenAsk (fun i => .inl (.inr (.salt (at' i) 0))) (fun _ r => r 0) (.inr (.act (.prove 0 0 ())))
def namedOutputs : (names.outputs Cipher.Dg).Player Prop := fun _ =>
  thenAsk (fun i => .inl (.inl (.inr (.salt (at' i) 0)))) (fun _ r => r 0) (.inr (.act (.prove 0 0 ())))
def namedPerm : Calling (names.outputs Cipher.Dg) := fun _ => thenAsk (fun i => .inr (i = 0, 0)) (fun _ => bit) (.inl (.inr (.act (.prove 0 0 ()))))
/-- The same premises for the proof whose hashes see (pk, x, y). -/
def Names : Prop := fresh'.Ok ∧ names.Ok Pt.law 2 ∧
  (∃ ε, freshForm.QHides (digests (S := freshForm.S) _ _) id rfl true ε ∧ fresh'.Hides Pt.law (hideAt true (ε freshForm.faker.stuck)) ∧
    Small (ε freshForm.faker.stuck)) ∧
  ((∀ k, Counted Sum.isLeft onZ 1 1 1 0 (namedValues k)) ∧ (∀ k, Counted Sum.isLeft Sum.isLeft 1 1 1 0 (namedValues k)) ∧ Sends Sum.isLeft namedValues 1) ∧
  ((∀ k, Counted Sum.isLeft (belowOuter onZ) 1 1 1 0 (namedOutputs k)) ∧ (∀ k, Counted Sum.isLeft Normal.onHash 1 1 1 0 (namedOutputs k)) ∧
    Sends Sum.isLeft namedOutputs 1) ∧ namedPerm.Meets 1 1 0 1
theorem names_met : Names := by
  have s := leanSizes freshForm (Fintype.card_fin _) le_rfl (by decide) (Real.card_bits 256)
  have h := (leanSalted freshForm 128 ⟨meets.1, (constraints In _).2.1, fresh.2.2.1, trivial⟩ rfl (by
    rw [Fintype.card_fin, Real.card_bits]; norm_num)).2
  have f := forms In (Crt.even 9 112) 136 sent .fresh .hashed (digests (S := freshForm.S) _ _) id rfl
  refine ⟨f.2.1 trivial, named_ok .., ⟨_, h, (f.2.2 _ _ h).2, fun W n W' a b c d e g => ?_⟩,
    ⟨fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩,
    ⟨fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩,
    fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩
  simp only [Fintype.card_fin]
  refine (salted_le card_bits s.1 s.2 (show (0 : ℝ) ≤ _ by positivity) (stuck_nonneg _) (stuck_le sent rfl rfl rfl ..) a b c d ?_).trans (by norm_num)
  show _ / (Fintype.card (Bits (Fin 256)) : ℝ) + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  have := square_le e g
  have f : n ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ c d 2
  rw [card_bits]; norm_num at this f ⊢; linarith
end Vrf.Symmetric.Quantum.Witness
