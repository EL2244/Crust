import Vrf.Symmetric.Written.Main
import Vrf.Symmetric.Crate.Proof.IdealFigure
/-! # The bridges on bytes at numbers -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole AsconVrf Vrf.Ascon
open Common hiding right
open Cipher (Dg)

/-- For 2^32 keys and 2^62 calls of each kind, each bound is 2^-35 beside the games at Ascon's permutation. -/
def BridgesAt : Prop := ∀ (s : Size) (In : Type) [Finite In] (bytes : In → Bytes), bytes.Injective →
  let m := 2 ^ 32; let q := 2 ^ 62; let S := users s bytes m
  let Γ' := aesSystem (P s In) Stmt.name 0; let Γ := Cipher.system₂ (P s In) (2 * 2)
  let C := keyedOn expand In (shared (P s In)); let E := beside (aesWorld In (setting s)) (.fixed (both Ascon.P))
  let I := idealWorld expand In (Cipher.ideal (P s In))
  (∀ A : S.Pub → Prog _ (Two S.Tests fun _ : Bool × Block => Block) Prop, (∀ k, Law.Calls Sum.isRight (A k) q) →
    (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) q) → (∀ k, Law.Calls (onOracle onRequest) (A k) q) → (∀ k, Law.Calls (onOracle onChallenge) (A k) q) →
    let A' : Many.Caller expand _ _ _ _ m Γ' := (passingLayer _ ((writing s bytes).tester (back s bytes) (crowd s m) (Hashes.law s))).run A
    let B := A'.lister Γ saltSubjects dress (wary _) True
    S.pseudorandom (world s) (fun _ => (unif Dg).map str) (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
      1 / 2 ^ 35 + C.listingAny m E B ∧ C.listingAny m I B ≤ 1 / 2 ^ 35) ∧
  let M := Many.simulator (aesFrame In (P s In)) m Γ' Γ saltSubjects dress True Dg (unif AsconVrf.PK) (unif Block)
  ∀ A : S.Pub → Prog _ (Two (Two (Ans s) S.Reply) fun _ : Bool × Block => Block) Prop, (∀ k, Law.Calls Sum.isRight (A k) q) →
    (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) q) → (∀ k, Law.Calls (onOracle Sum.isRight) (A k) q) →
    let A' : Many.Judge expand _ _ _ _ m Γ' := (passingLayer _ ((writing s bytes).player (back s bytes) (crowd s m) (Hashes.law s) Prop)).run A
    let B := A'.listed Γ saltSubjects dress (wary _) True; let D := A'.told Γ saltSubjects dress True
    ((writing s bytes).sim (back s bytes) _ (Hashes.law s) (own s In) (Kept.law s In) M).delta (world s) (fun _ => (unif Dg).map str)
      (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤ 1 / 2 ^ 35 + C.listingAny m E B + C.tellingAny m E (unif _) (unif _) D ∧
    C.listingAny m I B ≤ 1 / 2 ^ 35 ∧ C.tellingAny m I (unif _) (unif _) D ≤ 1 / 2 ^ 35

theorem sum_at {x y z : ℝ} (x0 : 0 ≤ x) (w : x ≤ 2 ^ 24) (b : z ≤ (2 ^ 32 : ℕ) / 2 ^ 130)
    (a : y ≤ 1 / 2 ^ 36 + ((2 ^ 62 + 2 ^ 32 * 1920 : ℕ) + 3 * (2 ^ 62 : ℕ) * x) / 2 ^ 131 +
      ((2 : ℕ) * ((2 ^ 62 + 2 ^ 32 * 1920 : ℕ) + 3 * (2 ^ 62 : ℕ) * x) / 2 ^ 128) ^ 2) : y + z ≤ 1 / 2 ^ 35 := by
  push_cast at a b; nlinarith
theorem hide_at (In : Type) (u : Setting) (hc : u.Crate) (hw : u.Wired) :
    Cipher.hideErr₂ (params In u) 2 (2 ^ 62 + 2 ^ 32 * 1920) (2 ^ 62) + twinErr (2 ^ 32) ≤ 1 / 2 ^ 35 := by
  obtain ⟨k, v, lo⟩ := crate_sizes In u hc
  obtain ⟨-, -, -, ch, -, hi, -⟩ := sets In u hc hw
  refine sum_at (Nat.cast_nonneg _) (by exact_mod_cast crate_calls In u hc) (Many.twin_le (by norm_num))
    (hideErr_le _ k v (ch ▸ Nat.le_self_pow (fun e => ?_) 2) lo hi _ _ 2 _ (by norm_num) (.inl ⟨rfl, rfl⟩))
  rw [show (params In u).thr = 2 ^ (u.b - 64) / 9 from rfl, e] at lo; exact absurd lo (by decide)
theorem ideal_at {v n g g' : ℕ} (hv : 2 ^ 32 + 1 ≤ v) (hv' : v ≤ 2 ^ 92) (hn : n ≤ 2 ^ 63) (hg : g ≤ 2 ^ 64) (hg' : g' ≤ 2 ^ 91) :
    idealErrAny (2 ^ 62) v n (2 ^ 32) g g' ≤ 1 / 2 ^ 35 := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 2 ^ 32 + 1 := ⟨v - (2 ^ 32 + 1), by omega⟩
  exact (Sharp.errAny_le (Q := 2 ^ 92) (by omega) (by omega) hv' (by norm_num)).trans (by norm_num)
attribute [local irreducible] Cipher.nvHide in
theorem bridgesAt : BridgesAt := fun s In _ bytes hb => by
  intro m q S Γ' Γ C E I
  have w : Cipher.nvHide (P s In) ≤ 2 ^ 24 := crate_calls In _ (setting_crate s)
  have g : 2 * 2 * (2 ^ 62 + 2 ^ 32 * 640 + 2 ^ 62 * Cipher.nvHide (P s In)) ≤ 2 ^ 91 := by omega
  have e := hide_at In _ (setting_crate s) (setting_wired s)
  refine ⟨fun A a b c d => ?_, fun A a b c => ?_⟩
  · obtain ⟨x, y⟩ := Written.bridge s In bytes m 2 hb two_pos A q q q q a b c d
    exact ⟨x.trans ((add_right_comm ..).trans_le (add_le_add_left e _)), y.trans (ideal_at (by decide) (by decide) (by decide) (by decide) g)⟩
  · obtain ⟨x, y, z⟩ := Written.deltaBridge s In bytes m 2 hb two_pos A q q q a b c
    refine ⟨x.trans ((add_right_comm ..).trans_le (add_le_add_left ((add_right_comm ..).trans_le (add_le_add_left e _)) _)),
      y.trans (ideal_at (by decide) (by decide) (by decide) (by decide) g), z.trans (ideal_at (by decide) (by decide) (by decide) (by decide) (by decide))⟩
end Vrf.Symmetric.Coded
