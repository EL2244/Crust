import Vrf.Symmetric.Written.Main
import Vrf.Symmetric.Secret.Witness.Applied
/-! # The bridges on bytes, with numbers -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole AsconVrf Vrf.Ascon
open Common hiding right Block PK
open Cipher (Dg)
open Qrom (Played)

/-- Two users at ν = 4, with at most 2^62 calls and requests of each kind. The error is 2^-41, and the players' chances at an ideal
permutation are at most 2^-37 and 2^-61. -/
def BridgesTwo : Prop := ∀ (s : Size) (In : Type) [Finite In] (bytes : In → Bytes), bytes.Injective → let S := users s bytes 2
  let Γ' := aesSystem (P s In) Stmt.name 0; let Γ := Cipher.system₂ (P s In) (2 * 4); let c := 2 ^ 62
  let C := keyedOn expand In (shared (P s In)); let E := beside (aesWorld In (setting s)) (.fixed (both Ascon.P))
  let I := idealWorld expand In (Cipher.ideal (P s In))
  (∀ A : S.Pub → Prog _ (Two S.Tests fun _ : Bool × Block => Block) Prop, (∀ k, Law.Calls Sum.isRight (A k) c) →
    (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) c) → (∀ k, Law.Calls (onOracle onRequest) (A k) c) →
    (∀ k, Law.Calls (onOracle onChallenge) (A k) c) →
    let A' : Many.Caller expand _ _ _ _ 2 Γ' := (passingLayer _ ((writing s bytes).tester (back s bytes) (crowd s 2) (Hashes.law s))).run A
    let B := A'.lister Γ saltSubjects dress (wary _) True
    S.pseudorandom (world s) (fun _ => (unif Dg).map str) (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
      1 / 2 ^ 41 + C.listingAny 2 E B ∧
    C.listingAny 2 I B ≤ 1 / 2 ^ 37) ∧
  ∀ A : S.Pub → Prog _ (Two (Two (Ans s) S.Reply) fun _ : Bool × Block => Block) Prop, (∀ k, Law.Calls Sum.isRight (A k) c) →
    (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) c) → (∀ k, Law.Calls (onOracle Sum.isRight) (A k) c) →
    let M := Many.simulator (aesFrame In (P s In)) 2 Γ' Γ saltSubjects dress True Dg (unif AsconVrf.PK) (unif Block)
    let A' : Many.Judge expand _ _ _ _ 2 Γ' :=
      (passingLayer _ ((writing s bytes).player (back s bytes) (crowd s 2) (Hashes.law s) Prop)).run A
    let B := A'.listed Γ saltSubjects dress (wary _) True; let D := A'.told Γ saltSubjects dress True
    ((writing s bytes).sim (back s bytes) _ (Hashes.law s) (own s In) (Kept.law s In) M).delta (world s) (fun _ => (unif Dg).map str)
      (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤ 1 / 2 ^ 41 + C.listingAny 2 E B + C.tellingAny 2 E (unif _) (unif _) D ∧
    C.listingAny 2 I B ≤ 1 / 2 ^ 37 ∧ C.tellingAny 2 I (unif _) (unif _) D ≤ 1 / 2 ^ 61
attribute [local irreducible] Cipher.hideErr₂ Cipher.nvHide idealErrAny Law.Calls in
theorem bridgesTwo : BridgesTwo := fun s In _ bytes hb => by
  intro S Γ' Γ c C E I
  have h : Cipher.hideErr₂ (P s In) 4 (c + 2 * 1920) c ≤ 1 / 2 ^ 42 :=
    hide_small In (setting s) (setting_crate s) (setting_wired s) (q := c + 1920) (by norm_num [c]) (by norm_num [c])
  have t : twinErr 2 ≤ 1 / 2 ^ 42 := (Many.twin_le (by norm_num)).trans (by norm_num)
  have v : c * Cipher.nvHide (P s In) ≤ 2 ^ 62 * 2 ^ 23 := Nat.mul_le_mul_left _ (nvHide_le In _ (setting_crate s))
  refine ⟨fun A a₁ a₂ a₃ a₄ => ?_, fun A a₁ a₂ a₃ => ?_⟩
  · intro A' B
    have b := Written.bridge s In bytes 2 4 hb (by omega) A c c c c a₁ a₂ a₃ a₄
    refine ⟨b.1.trans (by linarith), b.2.trans ?_⟩
    generalize c * Cipher.nvHide (P s In) = w at v
    exact (Sharp.errAny_le (u := 2 * c + 2 * c + c + 4) (m := 2) (Q := 2 ^ 90) (by omega) (by omega) (by omega) (by norm_num)).trans
      (by norm_num)
  · intro M A' B D
    have b := Written.deltaBridge s In bytes 2 4 hb (by omega) A c c c a₁ a₂ a₃
    refine ⟨b.1.trans (by linarith), b.2.1.trans ?_, b.2.2.trans ?_⟩
    · generalize c * Cipher.nvHide (P s In) = w at v
      exact (Sharp.errAny_le (u := 2 * c + 3 * c + 4) (m := 2) (Q := 2 ^ 90) (by omega) (by omega) (by omega) (by norm_num)).trans
        (by norm_num)
    · exact (Sharp.errAny_le (u := 2 * c + 2 * c + 2) (m := 2) (Q := 2 ^ 66) (by omega) (by omega) (by omega) (by norm_num)).trans
        (by norm_num)
/-- The typed player of a quantum player on bytes has 2^32 slots in 2^32 layers if that player has, and a simulator that answers
superposition queries still does on bytes. -/
def KeptAt : Prop := ∀ (s : Size) (In : Type) (bytes : In → Bytes), bytes.Injective → let C := writing s bytes
  (∀ A : (users s bytes 2).Player Prop, Played Sum.isLeft Sum.isLeft 1 (2 ^ 32) (2 ^ 32) (2 ^ 64) A →
    Played Sum.isLeft Sum.isLeft 1 (2 ^ 32) (2 ^ 32) (2 ^ 64) ((C.player (back s bytes) (crowd s 2) (Hashes.law s) Prop).run A)) ∧
  (∀ A : (users s bytes 2).Tester, Played Sum.isLeft Sum.isLeft 1 (2 ^ 32) (2 ^ 32) (2 ^ 64) A →
    Played Sum.isLeft Sum.isLeft 1 (2 ^ 32) (2 ^ 32) (2 ^ 64) ((C.tester (back s bytes) (crowd s 2) (Hashes.law s)).run A)) ∧
  ∀ (M : ((crate In (setting s)).system (crowd s 2)).Sim) k, 1 ≤ k → M.Still (fun _ => unif Dg) k →
    (C.sim (back s bytes) _ (Hashes.law s) (own s In) (Kept.law s In) M).Still (fun _ => (unif Dg).map str) k
theorem keptAt : KeptAt := fun s In bytes hb =>
  ⟨fun A => (Written.simulators s In bytes 2 hb).2 A _ _ _ _,
    ((Written.counts _ _ _ _ _ _ _ _ _ _ _ _ _ (faithful s hb)).2 (by rintro ((((_ | _ | _) | _) | _ | (_ | _)) | _) <;> infer_instance)
      (by rintro ((_ | _) | (_ | _)) <;> infer_instance) ⟨()⟩ _ _ _ _).2,
    fun M => (Written.delta _ _ _ _ _ _ _ _ _ _ _ _ _ (faithful s hb) _ _ _ _ M _ (owned s)).2⟩
end Vrf.Symmetric.Coded
