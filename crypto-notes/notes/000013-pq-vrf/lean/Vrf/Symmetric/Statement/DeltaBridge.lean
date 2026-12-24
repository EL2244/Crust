import Vrf.Symmetric.Statement.Delta
import Vrf.Symmetric.Statement.AsconBridge
/-! # The two players of δ meet the bounds for an ideal permutation

As in Statement/AsconBridge.lean, the player may call the permutation as an oracle, and the reductions pass these calls on. -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vrf.Ascon
variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂}
  {rel rel' : St In → Bits Wit → Prop} (Γ' : Nizk.System rel' V P' (Bits (Fin 128))) (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop)
variable (X e he h₁ h₂) in
/-- A player that also calls a permutation. -/
abbrev Judge := (Fin 1 → PK) → Prog _ (Two (Two (Two (Two (Ans X In) V) fun _ : (PK × In) × Block => Cipher.Dg)
  ((frame X In e he h₁ h₂).user Γ' Cipher.Dg).Reply) fun _ : Bool × Block => Block) Prop
/-- The calls in the order of the games on a permutation. -/
def arranged {M α : Type} {RM : M → Type} (p : Prog _ (Two (Two (Two (Ans X In) V) RM) fun _ : Bool × Block => Block) α) :
    Prog (Calls In Z ⊕ M) (Two (OnP (V := V) X In) RM) α :=
  p.via fun | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr m) => right (call m)
variable {Γ'} (A : Judge X e he h₁ h₂ Γ')
def Judge.real : ((frame X In e he h₁ h₂).user Γ' Cipher.Dg).Player Prop := fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)
def Judge.held := (passingLayer _ ((frame X In e he h₁ h₂).holder Γ' (unif Cipher.Dg))).run A
def Judge.listed : (keyedOn X In e).values.guessing.Player (List (Bits (Fin 128))) := let F := frame X In e he h₁ h₂
  fun pk => arranged ((passing _ (F.lister Γ W once (0 : Block))).run ((passing _ (F.renamer Γ' Γ J rc)).run fun k => Prod.snd <$> A.held k) pk)
def Judge.told : (keyedOn X In e).tested.Player Prop :=
  fun pk => arranged ((passing _ ((frame X In e he h₁ h₂).teller Γ' Γ J rc once (0 : Block))).run A.held pk)
/-- h calls of P, v hashes to points, q calls of the proof's oracles, n requests and g calls of H′. -/
structure Judge.Spends (h v q n g : ℕ) : Prop where
  (perm : ∀ k, Law.Calls Sum.isRight (A k) h) (points : ∀ k, Law.Calls (onOracle (below (Sum.elim points fun _ => false))) (A k) v)
  (proof : ∀ k, Law.Calls (onOracle (below Sum.isRight)) (A k) q) (request : ∀ k, Law.Calls (onOracle Sum.isRight) (A k) n)
  (outer : ∀ k, Law.Calls (onOracle onOuter) (A k) g)
/-- **The crate.** The telling game is bounded as the listing game with no guess. -/
def CrateDeltaBridge : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let Γ' := aesSystem (params In u) Stmt.name 0; let Γ := Cipher.system₂ (params In u) (2 * ν); let μ := unif Cipher.Dg
  ∀ (A : Judge expand _ _ _ _ Γ') h v q n g, A.Spends h v q n g →
    let B := A.listed Γ saltSubjects dress (wary _) True; let D := A.told Γ saltSubjects dress True
    let C := keyedOn expand In (shared (params In u)); let E := beside (aesWorld In u) (.fixed (both Ascon.P))
    let I := idealWorld expand In (Cipher.ideal (params In u))
    ((aesFrame In _).simulator Γ' Γ saltSubjects dress True _ (unif PK) (unif Block)).delta (beside (aesWorld In u) (.random fun _ => μ))
      (fun _ => μ) A.real ≤ Cipher.hideErr₂ (params In u) ν (q + 1920) n + C.listing E B + C.telling E (unif _) (unif _) D ∧
    C.listing I B ≤ idealErr h (v + q + 3 * n + 4) (2 * n) (g + q + 640) (2 * ν * (q + 640 + n * Cipher.nvHide (params In u))) ∧
    C.telling I (unif _) (unif _) D ≤ idealErr h (v + q + 2 * n + 3) n 0 0
/-- **Hashed trees,** for each bound ε on hiding, with t guesses for a query. -/
def HashedDeltaBridge : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (s : Sizes) co t ε, let a := ((), fun _ _ => ())
  let Γ' := hashSystem (lean In G c s co 0) a Stmt.name; let Γ := leanHiding (lean In G c s co t) a; let μ := unif Cipher.Dg
  Γ.Hides Pt.law ε → ∀ (A : Judge direct _ _ _ _ Γ') h v q n g, A.Spends h v q n g →
    let B := A.listed Γ hashedSubjects dress .none False; let D := A.told Γ hashedSubjects dress False
    let C := keyedOn direct In (·.elim); let E := beside (hashWorld In G c s) (.fixed (both Ascon.P)); let I := idealWorld direct In (.random Pt.law)
    ((hashFrame In _).simulator Γ' Γ hashedSubjects dress False _ (unif PK) (unif Block)).delta (beside (hashWorld In G c s) (.random fun _ => μ))
      (fun _ => μ) A.real ≤ ε q n + 1 / 2 ^ 128 + C.listing E B + C.telling E (unif _) (unif _) D ∧
    C.listing I B ≤ idealErr h (v + q + 3 * n + 4) (2 * n) g (t * q) ∧ C.telling I (unif _) (unif _) D ≤ idealErr h (v + q + 2 * n + 3) n 0 0
end Vrf.Symmetric.AsconVrf
