import Vrf.Symmetric.Statement.AsconSecret
import Vrf.Symmetric.Statement.AsconIdeal
/-! # The reduction meets the bound for an ideal permutation

A tester may call the permutation as an oracle. The reduction passes these calls on, so one player serves both games: at Ascon's
permutation it bounds the tester's advantage, and at an ideal permutation its chance is small. The assumption is that the two
chances of this named player are close, for fast testers that use the permutation through these calls alone. The games count calls and not
time, and a search over all keys wins at Ascon's permutation with no call (Secret/Witness/Search.lean). The player's simulator also
evaluates Ascon's rounds, as constraints on tags that do not depend on the key. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole
open Quantum (Code)
variable {Q G I J M α β : Type} {R : Q → Type} {RG : G → Type} (RM : M → Type)

/-- The code, with further calls passed on. -/
def passing (c : Code I R α J RG β) : Code I (Two R RM) α J (Two RG RM) β :=
  ⟨c.σ, fun j => left (c.first j), fun | .inl x, s => left (c.host x s) | .inr m, s => (·, s) <$> right (call m), fun a s => left (c.last a s)⟩
def passingLayer (L : Layer I R α J RG β) : Layer I (Two R RM) α J (Two RG RM) β :=
  let up {γ} (p : Prog _ (Two RG L.V) γ) : Prog _ (Two (Two RG RM) L.V) γ := p.via fun | .inl x => left (left (call x)) | .inr z => right (call z)
  { L with first := fun j => up (L.first j), last := fun a s => up (L.last a s)
           host := fun | .inl x, s => up (L.host x s) | .inr m, s => (·, s) <$> left (right (call m)) }
variable {RM}
/-- The further calls are answered by draws. -/
def drawn (d : (m : M) → PMF (RM m)) (p : Prog (Q ⊕ M) (Two R RM) α) : Prog Q R α := p.via fun | .inl x => call x | .inr m => sample (d m)
namespace AsconVrf
open Vrf.Ascon
variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂}
  {rel rel' : St In → Bits Wit → Prop} (Γ' : Nizk.System rel' V P' (Bits (Fin 128))) (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop)
variable (X e he h₁ h₂) in
/-- A tester that also calls a permutation. -/
abbrev Caller := (Fin 1 → PK) → Prog _ (Two ((frame X In e he h₁ h₂).user Γ' Cipher.Dg).Tests fun _ : Bool × Block => Block) Prop
variable {Γ'} (A : Caller X e he h₁ h₂ Γ')
/-- It computes Ascon's permutation. -/
def Caller.real : ((frame X In e he h₁ h₂).user Γ' Cipher.Dg).Tester := fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)
/-- The reduction, with the calls of the permutation passed on. -/
def Caller.lister : (keyedOn X In e).values.guessing.Player (List (Bits (Fin 128))) :=
  let F := frame X In e he h₁ h₂
  fun pk => ((passing _ (F.lister Γ W once (0 : Block))).run ((passing _ (F.renamer Γ' Γ J rc)).run
    ((passingLayer _ (F.spy Γ' (unif Cipher.Dg))).run A)) pk).via fun
      | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr m) => right (call m)
/-- Hashes of seeds and inputs to points. -/
def points : Hash In → Bool | .inl (.point _) | .inr _ => true | _ => false
/-- h calls of P, v hashes to points, q calls of the proof's oracles, n requests, l challenges and g calls of H′. -/
structure Caller.Spends (h v q n l g : ℕ) : Prop where
  (perm : ∀ k, Law.Calls Sum.isRight (A k) h) (points : ∀ k, Law.Calls (onOracle (below (Sum.elim points fun _ => false))) (A k) v)
  (proof : ∀ k, Law.Calls (onOracle (below Sum.isRight)) (A k) q) (request : ∀ k, Law.Calls (onOracle onRequest) (A k) n)
  (challenge : ∀ k, Law.Calls (onOracle onChallenge) (A k) l) (outer : ∀ k, Law.Calls (onOracle onOuter) (A k) g)
/-- The bound of Listing for h calls of P, v hashes, m values, g early guesses and g' listed offsets. -/
def idealErr (h v m g g' : ℕ) : ℝ := 
  (1.008 * h + g') / 2 ^ 128 + (g + (h + m + 1) * (2 * (h + m) + v)) / 2 ^ 320 + rare m v + 1 / 2 ^ 234
/-- **The crate:** the advantage is at most the error of hiding and the chance of the player at Ascon's permutation. -/
def CrateBridge : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let S := (crate In u).system ((crate In u).lasting 1 false true)
  ∀ (A : Caller expand _ _ _ _ (aesSystem (params In u) Stmt.name 0)) h v q n l g, A.Spends h v q n l g →
    let B := A.lister (Cipher.system₂ (params In u) (2 * ν)) saltSubjects dress (wary _) True; let C := keyedOn expand In (shared (params In u))
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A.real ≤
      Cipher.hideErr₂ (params In u) ν (q + 1920) n + C.listing (beside (aesWorld In u) (.fixed (both Ascon.P))) B ∧
    C.listing (idealWorld expand In (Cipher.ideal _)) B ≤
      idealErr h (v + q + 2 * n + l + 4) (n + l) (g + q + 640) (2 * ν * (q + 640 + n * Cipher.nvHide (params In u)))
/-- **Hashed trees,** for each bound ε on hiding, with t guesses for a query. -/
def HashedBridge : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (s : Sizes) co t ε, let a := ((), fun _ _ => ())
  let Γ := leanHiding (lean In G c s co t) a; Γ.Hides Pt.law ε →
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting 1 false true)
  ∀ (A : Caller direct _ _ _ _ (hashSystem (lean In G c s co 0) a Stmt.name)) h v q n l g, A.Spends h v q n l g →
    let B := A.lister Γ hashedSubjects dress .none False; let C := keyedOn direct In (·.elim)
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A.real ≤
      ε q n + 1 / 2 ^ 128 + C.listing (beside (hashWorld In G c s) (.fixed (both Ascon.P))) B ∧
    C.listing (idealWorld direct In (.random Pt.law)) B ≤ idealErr h (v + q + 2 * n + l + 4) (n + l) g (t * q)
end AsconVrf
end Vrf.Symmetric
