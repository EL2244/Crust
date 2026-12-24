import MaskedHiding.CompiledProverDefs
/-! Definitions for the resampling lemma for classical queries, the premises of witness indistinguishability, and the witness-indistinguishability game.  DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- an algorithm with calls to O, coins of its own, and samples (x, x') from laws that it names -/
inductive Alg (X Y B Out : Type) : Type
  | done (o : Out) : Alg X Y B Out
  | call (x : X) (k : Y → Alg X Y B Out) : Alg X Y B Out
  | coin (ν : Law B) (k : B → Alg X Y B Out) : Alg X Y B Out
  | samp (ν : Law (X × B)) (k : X × B → Alg X Y B Out) : Alg X Y B Out

namespace Alg
variable {X Y B Out : Type}
/-- in world 1 (w = true) O(x) is drawn afresh after a sample -/
def run [Finite Y] [Nonempty Y] (w : Bool) : Alg X Y B Out → (X → Y) → Law Out
  | done o, _ => ret o
  | call x k, O => run w (k (O x)) O
  | coin ν k, O => ν.bind fun b => run w (k b) O
  | samp ν k, O => ν.bind fun a =>
      if w then (unif Y).bind fun y => run w (k a) (Function.update O a.1 y) else run w (k a) O

/-- n samples are left and c calls are made; each sample has mass μ and follows at most T calls -/
def Ok (μ : ℝ) (T : ℕ) : Alg X Y B Out → ℕ → ℕ → Prop
  | done _, _, _ => True
  | call _ k, n, c => ∀ y, Ok μ T (k y) n (c + 1)
  | coin _ k, n, c => ∀ b, Ok μ T (k b) n c
  | samp ν k, n, c => 0 < n ∧ c ≤ T ∧ (∀ x, (ν.Pr fun a => a.1 = x) ≤ μ) ∧ ∀ a, Ok μ T (k a) (n - 1) c
end Alg

section wi
variable {W Ω Msg Val Nn Sn St J A V : Type} [AddCommGroup A] [AddCommGroup V]
/-- premises of wi_true_coins -/
structure Iop.HypWI [Finite A] (I : Iop W Ω Msg Val Nn Sn St J A V) (m : ℝ) : Prop where
  key : Universal I.key
  salt : ∀ s, I.salt.w s ≤ m
  cols : ∀ w, I.R w → I.Cols (I.P w)
  law : ∀ w w' cs, I.R w → I.R w' → I.InP cs → cs.length ≤ I.n →
    (I.P w).mask.map (fun ω => (I.P w).view ω cs) = (I.P w').mask.map fun ω => (I.P w').view ω cs
end wi

section game
variable {Val Nn Sn St Wd Rc X P0 Out : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
/-- two valid inputs for one statement, answered on input b; H is any fixed function -/
def WI (H : Pts P0 St Wd Sn Nn → Val) (b : Bool)
    (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Σ x, Bool → {w : W x // (I x).R w}) Rc Out) : Law Out :=
  𝒜.play (fun _ => H) (fun t q => realO I K H t ⟨q.1, q.2 b⟩) ()
end game
end MaskedHiding
