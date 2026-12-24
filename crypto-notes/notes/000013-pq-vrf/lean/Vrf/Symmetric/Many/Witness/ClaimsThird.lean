import Vrf.Symmetric.Many.Main
/-! # Pins: secrecy with hashed trees and the bridge of the crate for many users, written out -/
noncomputable section
namespace Vrf.Symmetric.Many
open Common hiding right
open Classical Vrf.Core Vole Fintype AsconVrf Vrf.Ascon

/-- For all sizes, numbers of users, bounds on hiding and budgets: the terms of the error and the named reduction. -/
def UsersHashedWritten : Prop := ∀ (In : Type) (m : ℕ) (G : Gadget) (c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent) t ε,
  let a := ((), fun _ _ => ()); let Γ := leanHiding (lean In G c s co t) a
  Γ.Hides Pt.law ε → let S := (hashed In G c s co).system ((hashed In G c s co).lasting m false true)
  ∀ (A : S.Tester) (q n : ℕ), (∀ k, Law.Calls (below Sum.isRight) (A k) q) → (∀ k, Law.Calls onRequest (A k) n) →
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤ ε q n + m / 2 ^ 128 +
      (hashFrame In _).keyed.listingAny m (hashWorld In G c s) (reduction (hashFrame In _) m Γ
        (hashSystem (lean In G c s co 0) a Stmt.name) hashedSubjects dress .none False 0 (unif Cipher.Dg) A) +
      (m / 2 ^ 131 + m.choose 2 / 2 ^ 264)
theorem usersHashedWritten : UsersHashedWritten := fun In m G c s co t ε H A q n a b => Main.hashedSecret In m G c s co t ε H A q n ⟨a, b⟩
/-- For all settings of the crate, numbers of users, list factors and six budgets: both bounds hold for one player, with their terms
written out. -/
def UsersBridgeWritten : Prop := ∀ (In : Type) [Finite In] (m : ℕ) (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let P := params In u; let S := (crate In u).system ((crate In u).lasting m false true)
  ∀ (A : Many.Caller expand _ _ _ _ m (aesSystem P Stmt.name 0)) (h v q n l g : ℕ), (∀ k, Law.Calls Sum.isRight (A k) h) →
    (∀ k, Law.Calls (onOracle (below (Sum.elim points fun _ => false))) (A k) v) → (∀ k, Law.Calls (onOracle (below Sum.isRight)) (A k) q) →
    (∀ k, Law.Calls (onOracle onRequest) (A k) n) → (∀ k, Law.Calls (onOracle onChallenge) (A k) l) →
    (∀ k, Law.Calls (onOracle onOuter) (A k) g) →
    let B := A.lister (Cipher.system₂ P (2 * ν)) saltSubjects dress (wary _) True; let C := keyedOn expand In (AsconVrf.shared P)
    let V : ℝ := (v + q + 2 * n + l + 3 * m + 1 : ℕ); let w := n + l; let N : ℝ := (q + m * 1920 : ℕ) + 3 * n * Cipher.nvHide P
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg)
        (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
      Cipher.crowd P ν n + n * (Cipher.faker P).stuck + n * 148 ^ 2 / 2 ^ 129 + 3 * ν * n * Cipher.keys P / 2 ^ 128 + (ν * N / 2 ^ 128) ^ 2 +
        12 * n * N / 2 ^ 256 + C.listingAny m (beside (aesWorld In u) (.fixed (both Ascon.P))) B + (m / 2 ^ 131 + m.choose 2 / 2 ^ 264) ∧
    C.listingAny m (idealWorld expand In (Cipher.ideal _)) B ≤
      (1.024 * (h + w + m) + (2 * ν * (q + m * 640 + n * Cipher.nvHide P) : ℕ)) / 2 ^ 128 +
      ((g + q + m * 640 : ℕ) + (h + w + m + 1) * (2 * (h + w + m + 1) + 262 * V)) / 2 ^ 320 +
      (w.choose 2 / 2 ^ 192 + V ^ 4 / 2 ^ 552 + V ^ 2 / 2 ^ 320 + m.choose 3 / 2 ^ 256 + m.choose 4 / 2 ^ 416) + m / 2 ^ 234
theorem usersBridgeWritten : UsersBridgeWritten := fun In _ m u _ ν hc hw hν A h v q n l g a b c d e f =>
  Main.crateBridge In m u ν hc hw hν A h v q n l g ⟨a, b, c, d, e, f⟩
end Vrf.Symmetric.Many
