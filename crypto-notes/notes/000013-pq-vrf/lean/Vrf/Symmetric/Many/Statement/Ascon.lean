import Vrf.Symmetric.Many.Statement.Secrecy
import Vrf.Symmetric.ManyIdeal.Statement
import Vrf.Symmetric.Statement.AsconBridge
/-! # The Ascon VRF for many users, against classical queries

There are m honest users. The counts q and n cover all of them, and no leading term multiplies them by m. -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Common Vrf.Core Vole Fintype AsconVrf Vrf.Ascon

section Forms
variable (In : Type) (m : ℕ)
def crateLister (u : Setting) (ν : ℕ) := reduction (aesFrame In (params In u)) m (Cipher.system₂ (params In u) (2 * ν))
  (aesSystem (params In u) Stmt.name 0) saltSubjects dress (wary _) True 0 (unif Cipher.Dg)
/-- **The VRF of the crate.** The 640 calls of AES-256 for each key count three times. -/
def CrateSecret : Prop := ∀ (In : Type) [Finite In] (m : ℕ) (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let S := (crate In u).system ((crate In u).lasting m false true)
  ∀ (A : S.Tester) q n, Spends A q n →
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
      Cipher.hideErr₂ (params In u) ν (q + m * 1920) n + (aesFrame In _).keyed.listingAny m (aesWorld In u) (crateLister In m u ν A) + twinErr m
variable (G : Gadget) (c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent) (t : ℕ)
def hashedLister := reduction (hashFrame In _) m (leanHiding (lean In G c s co t) ((), fun _ _ => ()))
  (hashSystem (lean In G c s co 0) ((), fun _ _ => ()) Stmt.name) hashedSubjects dress .none False 0 (unif Cipher.Dg)
/-- **With hashed trees,** for each bound ε on hiding, such as those in HashedSecret and HashedFigure. -/
def HashedSecret : Prop := ∀ (In : Type) (m : ℕ) (G : Gadget) (c : ℕ) (s : Sizes) co t ε,
  (leanHiding (lean In G c s co t) ((), fun _ _ => ())).Hides Pt.law ε →
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting m false true)
  ∀ (A : S.Tester) q n, Spends A q n →
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤ ε q n + m / 2 ^ 128 +
      (hashFrame In _).keyed.listingAny m (hashWorld In G c s) (hashedLister In m G c s co t A) + twinErr m
/-- After at most 2^64 proofs and keys, where N also counts the honest calls. -/
def CrateFigure : Prop := ∀ (In : Type) [Finite In] (m : ℕ) (u : Setting) [Finite u.Lane] (ν : ℕ) (e : ℝ), u.Crate → u.Wired →
  (ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) → let S := (crate In u).system ((crate In u).lasting m false true)
  ∀ (A : S.Tester) q n, Spends A q n → (n ≤ 2 ^ 64 → m ≤ 2 ^ 64 → let N : ℝ := q + m * 1920 + 3 * n * Cipher.nvHide (params In u)
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤ e + N / 2 ^ 131 +
      (ν * N / 2 ^ 128) ^ 2 + m / 2 ^ 130 + (aesFrame In _).keyed.listingAny m (aesWorld In u) (crateLister In m u ν A)) ∧
    ∀ l h pk, (∀ k, Law.Calls onChallenge (A k) l) → (∀ k, Law.Calls onOuter (A k) h) → let B := crateLister In m u ν A pk
      Law.Calls onValue B (n + l) ∧ Law.Calls onGuess B (h + q + m * 640) ∧
      Ends (·.length ≤ 2 * ν * (q + m * 640 + n * Cipher.nvHide (params In u))) B
/-- At the sizes of lean.py. -/
def HashedFigure : Prop := ∀ (In : Type) (m : ℕ) (G : Gadget) (c b : ℕ) (s : Sizes) r, let co := Coins.derived r; let F := lean In G c s co 1
  G.Exact → card s.Salt = 2 ^ 256 → card s.D = 2 ^ 256 → 256 ≤ c * G.τ → 109 ≤ b → b ≤ 128 → card G.Chal = 2 ^ b →
  s.counters = 2 ^ 32 → s.num = 2 ^ (b - 64) / 9 → s.den = 2 ^ 64 →
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting m false true)
  ∀ (A : S.Tester) q n, Spends A q n → (m ≤ 2 ^ 64 → let N : ℝ := q + 2 * n * nv F.S F.R
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤ n / 2 ^ 1044 +
      4 * N ^ 2 / 2 ^ 256 + 1.25 * m / 2 ^ 128 + (hashFrame In _).keyed.listingAny m (hashWorld In G c s) (hashedLister In m G c s co 1 A)) ∧
    ∀ l h pk, (∀ k, Law.Calls onChallenge (A k) l) → (∀ k, Law.Calls onOuter (A k) h) → let B := hashedLister In m G c s co 1 A pk
      Law.Calls onValue B (n + l) ∧ Law.Calls onGuess B h ∧ Ends (·.length ≤ q) B
end Forms

/-! ## The reduction meets the bound for an ideal permutation -/
variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂} {m : ℕ}
  {rel rel' : St In → Bits Wit → Prop} (Γ' : Nizk.System rel' V P' (Bits (Fin 128))) (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop)
variable (X e he h₁ h₂ m) in
/-- A tester that also calls a permutation. -/
abbrev Caller := (Fin m → AsconVrf.PK) → Prog _ (Two (users (frame X In e he h₁ h₂) m Γ' Cipher.Dg).Tests fun _ : Bool × Block => Block) Prop
variable {Γ'} (A : Caller X e he h₁ h₂ m Γ')
/-- It computes Ascon's permutation. -/
def Caller.real : (users (frame X In e he h₁ h₂) m Γ' Cipher.Dg).Tester := fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)
/-- The reduction, with the calls of the permutation passed on. -/
def Caller.lister : ((keyedOn X In e).crowd m).values.guessing.Player (List (Fin m × Bits (Fin 128))) :=
  let F := frame X In e he h₁ h₂
  fun pk => ((passing _ (Many.lister F m Γ W once (0 : Block))).run ((passing _ (renamer F m Γ Γ' J rc)).run
    ((passingLayer _ (spy F m Γ' (unif Cipher.Dg))).run A)) pk).via fun
      | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr r) => right (call r)
/-- h calls of P, v hashes to points, q calls of the proof's oracles, n requests, l challenges and g calls of H′. -/
structure Caller.Spends (h v q n l g : ℕ) : Prop where
  (perm : ∀ k, Law.Calls Sum.isRight (A k) h) (points : ∀ k, Law.Calls (onOracle (below (Sum.elim points fun _ => false))) (A k) v)
  (proof : ∀ k, Law.Calls (onOracle (below Sum.isRight)) (A k) q) (request : ∀ k, Law.Calls (onOracle onRequest) (A k) n)
  (challenge : ∀ k, Law.Calls (onOracle onChallenge) (A k) l) (outer : ∀ k, Law.Calls (onOracle onOuter) (A k) g)
/-- **The crate.** One player bounds the advantage at Ascon's permutation, and has a small chance at an ideal one. -/
def CrateBridge : Prop := ∀ (In : Type) [Finite In] (m : ℕ) (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let S := (crate In u).system ((crate In u).lasting m false true)
  ∀ (A : Caller expand _ _ _ _ m (aesSystem (params In u) Stmt.name 0)) h v q n l g, A.Spends h v q n l g →
    let B := A.lister (Cipher.system₂ (params In u) (2 * ν)) saltSubjects dress (wary _) True; let C := keyedOn expand In (shared (params In u))
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A.real ≤
      Cipher.hideErr₂ (params In u) ν (q + m * 1920) n + C.listingAny m (beside (aesWorld In u) (.fixed (both Ascon.P))) B + twinErr m ∧
    C.listingAny m (idealWorld expand In (Cipher.ideal _)) B ≤ idealErrAny h (v + q + 2 * n + l + 3 * m + 1) (n + l) m (g + q + m * 640)
      (2 * ν * (q + m * 640 + n * Cipher.nvHide (params In u)))
/-- **Hashed trees,** for each bound ε on hiding, with t guesses for a query. -/
def HashedBridge : Prop := ∀ (In : Type) (m : ℕ) (G : Gadget) (c : ℕ) (s : Sizes) co t ε, let a := ((), fun _ _ => ())
  let Γ := leanHiding (lean In G c s co t) a; Γ.Hides Pt.law ε →
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting m false true)
  ∀ (A : Caller direct _ _ _ _ m (hashSystem (lean In G c s co 0) a Stmt.name)) h v q n l g, A.Spends h v q n l g →
    let B := A.lister Γ hashedSubjects dress .none False; let C := keyedOn direct In (·.elim)
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A.real ≤
      ε q n + m / 2 ^ 128 + C.listingAny m (beside (hashWorld In G c s) (.fixed (both Ascon.P))) B + twinErr m ∧
    C.listingAny m (idealWorld direct In (.random Pt.law)) B ≤ idealErrAny h (v + q + 2 * n + l + 3 * m + 1) (n + l) m g (t * q)
end Vrf.Symmetric.Many
