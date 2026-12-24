import Vrf.Symmetric.Statement.Named
import Vrf.Symmetric.Statement.AsconClaims
/-! # The Ascon VRF is pseudorandom if the listing game on Ascon's permutation is hard

The proof evaluates the circuit of the permutation, so this is a reduction to a game on the real permutation. Statement/AsconIdeal.lean
bounds that game for an ideal one. There is one user, and queries are classical. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Fintype

/-! ## The proofs that hash whole statements -/
/-- The slim proof with the simulator of Theorem 3, for offsets that are not zero. -/
def leanHiding (F : LeanForm) (a : F.R.Say) := F.system (Outer.fixed (S := F.S) F.R a).hiding
/-- The checks of Theorem C. -/
def wary (P : Cipher.Params) : Watch (Cipher.V P) P.St (Proof (Cipher.ops P)) := ⟨Cipher.salted, Bool, (Cipher.ops P).verify⟩
/-- Both forms hash names through the points that hold a statement. -/
def Renaming : Prop :=
  (∀ (F : LeanForm) (W K : Type) (U U' : Vole.Outer (S := F.S) F.R F.R.St W K) name M once t (σ : F.R.St → F.R.St) s w, F.sa = .hashed →
    U.st = id → U'.st = id → U.wit = U'.wit → σ (name s) = s →
    (((naming (S := F.S) F.ops name).system M U' once t).prove s w).via (hashedSubjects.relay (fun s => pure (σ s)) call) =
      Option.map dress <$> (F.system U).prove s w) ∧
  ∀ (P : Cipher.Params) name t t' (σ : P.St → P.St) s w, P.shown (name s) = P.shown s → σ (name s) = s →
    ((AsconVrf.aesSystem P name t).prove s w).via (saltSubjects.relay (fun s => pure (σ s)) call) =
      Option.map dress <$> (Cipher.system₂ P t').prove s w

namespace AsconVrf
/-- A tester with u calls of the proof's oracles and n requests. Other calls are free. -/
def Spends {Z M N α Pub J : Type} {In : Type} {R : ((Hash In ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type} (A : Pub → Prog _ R α) (u n : ℕ) : Prop :=
  (∀ k, Law.Calls (below Sum.isRight) (A k) u) ∧ ∀ k, Law.Calls onRequest (A k) n
variable (In : Type)
/-- The reduction for AES trees, whose queries stand for at most 2ν guesses each. -/
def crateLister (u : Setting) (ν : ℕ) := (aesFrame In (params In u)).reduction (aesSystem (params In u) Stmt.name 0)
  (Cipher.system₂ (params In u) (2 * ν)) saltSubjects dress (wary _) True 0 (unif Cipher.Dg)
/-- **The VRF of the crate,** at one parameter set, on a finite set of inputs. The key's 640 calls of AES-256 count three times. -/
def CrateSecret : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let S := (crate In u).system ((crate In u).lasting 1 false true)
  ∀ (A : S.Tester) q n, Spends A q n →
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
      Cipher.hideErr₂ (params In u) ν (q + 1920) n + (aesFrame In _).keyed.listing (aesWorld In u) (crateLister In u ν A)
/-- After at most 2^64 proofs, where N also counts the honest calls. The reduction asks for n + l values, for l challenges, hands in
a guess for each of h calls of H′ and for each salt, and lists 2ν offsets for each call. -/
def CrateFigure : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane] (ν : ℕ) (e : ℝ), u.Crate → u.Wired →
  (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) →
  let S := (crate In u).system ((crate In u).lasting 1 false true); let nv := Cipher.nvHide (params In u)
  ∀ (A : S.Tester) q n, Spends A q n → (n ≤ 2 ^ 64 → let N : ℝ := q + 1920 + 3 * n * nv
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
      e + N / 2 ^ 131 + (ν * N / 2 ^ 128) ^ 2 + (aesFrame In _).keyed.listing (aesWorld In u) (crateLister In u ν A)) ∧
    ∀ l h pk, (∀ k, Law.Calls onChallenge (A k) l) → (∀ k, Law.Calls onOuter (A k) h) → let B := crateLister In u ν A pk
      Law.Calls onValue B (n + l) ∧ Law.Calls onGuess B (h + q + 640) ∧ Ends (·.length ≤ 2 * ν * (q + 640 + n * nv)) B
variable (G : Gadget) (c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent) (t : ℕ)
/-- The reduction for hashed trees, whose queries stand for at most t guesses each. -/
def hashedLister := (hashFrame In _).reduction (hashSystem (lean In G c s co 0) ((), fun _ _ => ()) Stmt.name)
  (leanHiding (lean In G c s co t) ((), fun _ _ => ())) hashedSubjects dress .none False 0 (unif Cipher.Dg)
/-- **With hashed trees,** and coins from the offset or fresh. The offset zero costs 2^-128. -/
def HashedSecret : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (s : Sizes) co t (M : ℝ), let F := lean In G c s co t
  G.Exact → F.co.Unkeyed → 0 < t → 0 < M → Apart F.sa co (2 ^ 128) M → M ≤ card s.D → M ≤ (2 ^ c) ^ G.τ →
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting 1 false true)
  ∀ (A : S.Tester) q n, Spends A q n → let N : ℝ := q + 2 * n * nv F.S F.R
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
      Vole.shared co n t + n * F.faker.stuck + 4 * N ^ 2 / M + 1 / 2 ^ 128 +
        (hashFrame In _).keyed.listing (hashWorld In G c s) (hashedLister In G c s co t A)
/-- At the sizes of lean.py. The reduction lists one offset for each call. -/
def HashedFigure : Prop := ∀ (In : Type) (G : Gadget) (c b : ℕ) (s : Sizes) r, let co := Coins.derived r; let F := lean In G c s co 1
  G.Exact → card s.Salt = 2 ^ 256 → card s.D = 2 ^ 256 → 256 ≤ c * G.τ → 109 ≤ b → b ≤ 128 → card G.Chal = 2 ^ b →
  s.counters = 2 ^ 32 → s.num = 2 ^ (b - 64) / 9 → s.den = 2 ^ 64 →
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting 1 false true)
  ∀ (A : S.Tester) q n, Spends A q n → (let N : ℝ := q + 2 * n * nv F.S F.R
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
      n / 2 ^ 1044 + 4 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 128 + (hashFrame In _).keyed.listing (hashWorld In G c s) (hashedLister In G c s co 1 A)) ∧
    ∀ l h pk, (∀ k, Law.Calls onChallenge (A k) l) → (∀ k, Law.Calls onOuter (A k) h) → let B := hashedLister In G c s co 1 A pk
      Law.Calls onValue B (n + l) ∧ Law.Calls onGuess B h ∧ Ends (·.length ≤ q) B
end AsconVrf
end Vrf.Symmetric
