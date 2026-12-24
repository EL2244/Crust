import Vrf.Symmetric.Secret.Proof.Bridge
/-! # Pins: secrecy with hashed trees and the bridge of the crate, written out -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vole Fintype Vrf.Ascon

/-- For all sizes, coins without a key and budgets: the terms of the error, for derived and for fresh coins, and the named reduction. -/
def HashedSecretWritten : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent) t (M : ℝ),
  let F := lean In G c s co t; let a := ((), fun _ _ => ())
  G.Exact → F.co.Unkeyed → 0 < t → 0 < M → Apart F.sa co (2 ^ 128) M → M ≤ card s.D → M ≤ (2 ^ c) ^ G.τ →
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting 1 false true)
  ∀ (A : S.Tester) (q n : ℕ), (∀ k, Law.Calls (below Sum.isRight) (A k) q) → (∀ k, Law.Calls onRequest (A k) n) →
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
      (match co with | .fresh => (n.choose (t + 1) / card s.Sent ^ t : ℝ) | _ => 0) + n * F.faker.stuck +
        4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / M + 1 / 2 ^ 128 + (hashFrame In _).keyed.listing (hashWorld In G c s)
          ((hashFrame In _).reduction (hashSystem (lean In G c s co 0) a Stmt.name) (leanHiding F a) hashedSubjects dress .none False 0
            (unif Cipher.Dg) A)
theorem hashedSecretWritten : HashedSecretWritten := fun In G c s co t M ex hu ht h0 ap hD hC A q n a b => by
  have := hashedSecret In G c s co t M ex hu ht h0 ap hD hC A q n ⟨a, b⟩
  cases co <;> exact this
/-- For all settings of the crate, list factors and six budgets: both bounds hold for one player, with their terms written out. -/
def CrateBridgeWritten : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let P := params In u; let S := (crate In u).system ((crate In u).lasting 1 false true)
  ∀ (A : Caller expand _ _ _ _ (aesSystem P Stmt.name 0)) (h v q n l g : ℕ), (∀ k, Law.Calls Sum.isRight (A k) h) →
    (∀ k, Law.Calls (onOracle (below (Sum.elim points fun _ => false))) (A k) v) → (∀ k, Law.Calls (onOracle (below Sum.isRight)) (A k) q) →
    (∀ k, Law.Calls (onOracle onRequest) (A k) n) → (∀ k, Law.Calls (onOracle onChallenge) (A k) l) →
    (∀ k, Law.Calls (onOracle onOuter) (A k) g) →
    let B := A.lister (Cipher.system₂ P (2 * ν)) saltSubjects dress (wary _) True; let C := keyedOn expand In (shared P)
    let V : ℝ := (v + q + 2 * n + l + 4 : ℕ); let m := n + l; let N : ℝ := (q + 1920 : ℕ) + 3 * n * Cipher.nvHide P
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg)
        (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
      Cipher.crowd P ν n + n * (Cipher.faker P).stuck + n * 148 ^ 2 / 2 ^ 129 + 3 * ν * n * Cipher.keys P / 2 ^ 128 + (ν * N / 2 ^ 128) ^ 2 +
        12 * n * N / 2 ^ 256 + C.listing (beside (aesWorld In u) (.fixed (both Ascon.P))) B ∧
    C.listing (idealWorld expand In (Cipher.ideal _)) B ≤ (1.008 * h + (2 * ν * (q + 640 + n * Cipher.nvHide P) : ℕ)) / 2 ^ 128 +
      ((g + q + 640 : ℕ) + (h + m + 1) * (2 * (h + m) + V)) / 2 ^ 320 + (m.choose 2 / 2 ^ 192 + V ^ 4 / 2 ^ 552 + V ^ 2 / 2 ^ 320) + 1 / 2 ^ 234
theorem crateBridgeWritten : CrateBridgeWritten := fun In _ u _ ν hc hw hν A h v q n l g a b c d e f =>
  crateBridge In u ν hc hw hν A h v q n l g ⟨a, b, c, d, e, f⟩
end Vrf.Symmetric.AsconVrf
