import OneWayHelp.World.Implementation
import Shared.Complexity.Math.F2
import Shared.Probability.Part

/-!
# Executions in the random implementation

An execution is described more conveniently by its session and its two addresses than by its two secret keys. This file
makes that change of variables, and collects the ways in which part of a layer can be drawn afresh.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Function

/-- An event is rare if, from any starting point, a random involution is unlikely to lead into it. -/
theorem pr_le_of_involutions {Ω X : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] {E : Ω → Prop} {c : ℝ}
    (g : X → Ω → Ω) (inv : ∀ x, Involutive (g x)) (h : ∀ ω, ((unif X).pr fun x => E (g x ω)) ≤ c) :
    (unif Ω).pr E ≤ c :=
  calc (unif Ω).pr E = (unif X).ex fun x => (unif Ω).pr fun ω => E (g x ω) :=
        ((Law.ex_congr _ fun x => pr_unif_equiv (inv x).toPerm E).trans (Law.ex_const ..)).symm
    _ = (unif Ω).ex fun ω => (unif X).pr fun x => E (g x ω) := Law.ex_comm ..
    _ ≤ c := Law.ex_le_const _ h

variable {κ : Param}

/-! ## The chance of hitting an address -/

theorem pr_str_eq {n : ℕ} (x : Str n) : (unif (Str n)).pr (· = x) = 1 / 2 ^ n := by
  rw [pr_unif_eq, card_str, Nat.cast_pow, Nat.cast_ofNat]

theorem Param.mul_le_pow (κ : Param) (i : ℕ) : 1024 * κ.val ≤ κ.val ^ (i + 2) :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)).trans (κ.pow_succ_ge (i + 1))

/-- There are `2^κ` times as many labels as addresses of Alice, and `2^κ` times as many replies as addresses of Bob. -/
theorem Param.addresses_div (κ : Param) (i : ℕ) :
    ((2 ^ (κ.val ^ (i + 1) - κ.val) : ℕ) : ℝ) * (1 / 2 ^ κ.val ^ (i + 1)) = 1 / 2 ^ κ.val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_self_pow i.succ_ne_zero κ.val)
  rw [show κ.val ^ (i + 1) = κ.val + d from hd, Nat.add_sub_cancel_left, pow_add]
  push_cast
  field_simp

theorem pr_addressA_eq (a : AddressA κ) : (unif (AddressA κ)).pr (· = a) ≤ 1 / 2 ^ κ.val := by
  have : 1024 * κ.val ≤ κ.val ^ 10 := κ.mul_le_pow 8
  exact (pr_str_eq a).trans_le (one_div_pow_le_one_div_pow_of_le one_le_two (by omega))

theorem pr_addressB_eq (b : AddressB κ) : (unif (AddressB κ)).pr (· = b) ≤ 1 / 2 ^ κ.val := by
  have : 1024 * κ.val ≤ κ.val ^ 5 := κ.mul_le_pow 3
  rw [pr_unif_eq, card_addressB, Nat.cast_pow, Nat.cast_ofNat]
  exact one_div_pow_le_one_div_pow_of_le one_le_two (by omega)

/-! ## One session -/

namespace SessionData
variable (D : SessionData κ)

/-- The blocks at an address of Alice. -/
def blocks (a : AddressA κ) (j : Index κ) : Block κ :=
  if D.frame.Safe j then D.frame.code (D.entryA a).1 (pairing κ j).1 else (D.entryA a).2 (pairing κ j).1

/-- The reply that the address `b` of Bob gives to them. -/
def reply (a : AddressA κ) (b : AddressB κ) : Reply κ :=
  bitsAt (D.frame.code (D.entryA a).1) (D.entryB b).1 + (D.entryB b).2

theorem answerA_block (a : SecretA κ) (j : Index κ) : ((D.answerA a).2 j).2 = D.blocks a.1 j :=
  apply_ite Prod.snd ..

theorem answerA_password (a : SecretA κ) (j : Index κ) :
    ((D.answerA a).2 j).1 = (D.frame.table j).getD ((D.frame.passwords + a.2.2) j) := by
  simp only [answerA, Frame.answerA, Frame.list, Frame.table]
  split_ifs <;> rfl

theorem replyTo_answer (a : SecretA κ) (b : AddressB κ) :
    replyTo (D.answerB b) (fun j => ((D.answerA a).2 j).2) = D.reply a.1 b := by
  funext r
  simp [replyTo, answerA_block, blocks, reply, bitsAt, answerB, Frame.answerB, Frame.safeIndex, Frame.Safe]

theorem decode_eq (a : SecretA κ) (m : Reply κ) :
    D.decode a m = (allOf (AddressB κ)).find? fun b => D.reply a.1 b = m := by
  simp only [decode, replyTo_answer]

open Classical in
/-- Add `d` to the pads at the addresses with the property `P`. -/
def shiftPads (P : AddressB κ → Prop) (d : Reply κ) : SessionData κ :=
  { D with entryB := fun b => if P b then ((D.entryB b).1, (D.entryB b).2 + d) else D.entryB b }

variable {P : AddressB κ → Prop} {b : AddressB κ}

theorem shiftPads_shiftPads (P : AddressB κ → Prop) (d : Reply κ) : (D.shiftPads P d).shiftPads P d = D :=
  SessionData.ext rfl rfl <| funext fun b => by by_cases h : P b <;> simp [shiftPads, h, add_add_cancel_right]

theorem answerB_shiftPads (h : ¬P b) (d : Reply κ) : (D.shiftPads P d).answerB b = D.answerB b := by
  simp [answerB, shiftPads, h]

theorem reply_shiftPads_of_not (h : ¬P b) (a : AddressA κ) (d : Reply κ) :
    (D.shiftPads P d).reply a b = D.reply a b := by
  simp [reply, shiftPads, h]

/-- Entries with uniform pads are unlikely to give a prescribed reply, even all of them together. -/
theorem pr_shiftPads_reply (P : AddressB κ → Prop) (a : AddressA κ) (m : Reply κ) :
    ((unif (Reply κ)).pr fun d => ∃ b, P b ∧ (D.shiftPads P d).reply a b = m) ≤ 1 / 2 ^ κ.val := by
  refine (Law.pr_exists_le_card_mul_const (p := 1 / 2 ^ κ.val ^ 5) _ fun b => ?_).trans_eq ?_
  · refine (Law.pr_mono _ fun d ⟨hb, h⟩ => ?_).trans_eq (pr_str_eq (m - D.reply a b))
    rw [← h]
    simp [reply, shiftPads, hb]
  · rw [card_addressB]
    exact κ.addresses_div 4

end SessionData

/-! ## Keys, by session and address -/

namespace Layer
variable (Z : Layer κ) (σ : Session κ) (a : SecretA κ) (b : AddressB κ)

/-- The secret key of Alice that takes part in `σ` with the address, row and masks `a`. -/
def alice : KeyA κ := Z.keyA.symm (σ.1, a)

/-- The secret key of Bob that takes part in `σ` with the address `b`. -/
def bob : KeyB κ := Z.keyB.symm (σ.2, b)

theorem ex_keys (φ : KeyA κ × KeyB κ → ℝ) : (unif (KeyA κ × KeyB κ)).ex φ =
    (unif (Session κ)).ex fun σ => (unif (AddressB κ)).ex fun b => (unif (SecretA κ)).ex fun a =>
      φ (Z.alice σ a, Z.bob σ b) := by
  let e : Session κ × AddressB κ × SecretA κ ≃ KeyA κ × KeyB κ :=
    ((Equiv.refl _).prodCongr (.prodComm _ _)).trans <|
      (Equiv.prodProdProdComm ..).trans (Z.keyA.prodCongr Z.keyB).symm
  rw [← ex_unif_equiv e, ex_unif_pair]
  exact Law.ex_congr _ fun σ => ex_unif_pair _

/-- Bob's reply depends only on the blocks that he requires. -/
theorem message_eq (a : KeyA κ) (b : KeyB κ) :
    Z.toHelper.message a b = (Z.session ((Z.keyA a).1, (Z.keyB b).1)).reply (Z.keyA a).2.1 (Z.keyB b).2 := by
  have enough (y : AnswerB κ) (x : Index κ → Block κ) :
      replyTo y (fun j => ((required y j).map fun _ => x j).getD 0) = replyTo y x := funext fun r => by
    have : ∃ r', (y.2.1 r').1 = (y.2.1 r).1 := ⟨r, rfl⟩
    simp only [replyTo, required, extend_def, dite_eq_left this, Option.map_some, Option.getD_some]
  exact (enough _ _).trans (SessionData.replyTo_answer ..)

@[simp] theorem session_keys : Z.toHelper.session (Z.alice σ a) (Z.bob σ b) = σ := by
  simp [Helper.session, Helper.pkA, Helper.pkB, toHelper, alice, bob]

@[simp] theorem cell_keys : Z.toHelper.cell (Z.alice σ a) (Z.bob σ b) = (a.2.1, b.1) := by
  simp [Helper.cell, toHelper, alice, bob]

@[simp] theorem list_keys :
    Z.toHelper.list (Z.alice σ a, Z.toHelper.pkB (Z.bob σ b)) = ((Z.session σ).answerA a).2 := by
  simp [Helper.pkB, toHelper, answerA, alice, bob]

@[simp] theorem block_keys : Z.toHelper.block (Z.alice σ a) (Z.bob σ b) = (Z.session σ).blocks a.1 :=
  funext fun j => by rw [Helper.block, list_keys, SessionData.answerA_block]

@[simp] theorem password_keys : Z.toHelper.password (Z.alice σ a) (Z.bob σ b) =
    fun j => ((Z.session σ).frame.table j).getD (((Z.session σ).frame.passwords + a.2.2) j) :=
  funext fun j => by rw [Helper.password, list_keys, SessionData.answerA_password]

@[simp] theorem message_keys : Z.toHelper.message (Z.alice σ a) (Z.bob σ b) = (Z.session σ).reply a.1 b := by
  simp [message_eq, alice, bob]

@[simp] theorem dec_keys (m : Reply κ) :
    Z.toHelper.dec (Z.alice σ a, Z.toHelper.pkB (Z.bob σ b), m) = ((Z.session σ).decode a m).map (Z.bob σ) := by
  unfold bob
  simp [Helper.pkB, toHelper, alice]

/-! ## Changing part of a layer -/

/-- One session can be drawn afresh. -/
theorem isPart_session :
    IsPart (fun Z : Layer κ => Z.session σ) fun Z D => { Z with session := update Z.session σ D } :=
  ⟨by simp, by simp, by simp⟩

/-- Add `d` to some pads in each session. -/
def shiftPads (P : Session κ → AddressB κ → Prop) (d : Reply κ) : Layer κ :=
  { Z with session := fun σ => (Z.session σ).shiftPads (P σ) d }

theorem shiftPads_shiftPads (P : Session κ → AddressB κ → Prop) (d : Reply κ) :
    (Z.shiftPads P d).shiftPads P d = Z :=
  Layer.ext rfl rfl (funext fun _ => SessionData.shiftPads_shiftPads ..)

end Layer
end OneWayHelp
