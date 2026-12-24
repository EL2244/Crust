import Vrf.Vole.Statement.Quantum
import Vrf.Core.Statement.Scheme
import Vrf.Math.Steady
/-! # A pinned value

A corollary to soundness against quantum queries, for any proof inside a VRF's verifier and any binding of the key. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom
variable {Q X Key : Type} {R : Q → Type} {S : Core.Verifier Q R}

/-- parse gives the statement with its proof, in X, and the value. opens says that a key gives pk, and value is its value. -/
structure Pin (S : Core.Verifier Q R) (X Key : Type) where
  (parse : S.Claim → Prog Q R (X × S.Out)) (check : X → Prog Q R Bool) (untrue : X → Prop)
  (opens : S.PK → Key → Prog Q R Prop) (value : Key → S.PK → S.In → Prog Q R S.Out)
  (plain : (∀ c, NoDraw (parse c)) ∧ (∀ x, NoDraw (check x)) ∧ (∀ k s, NoDraw (opens k s)) ∧ ∀ s k x, NoDraw (value s k x))
namespace Pin
variable (P : Pin S X Key)
/-- The verifier accepts only the value of a statement whose proof passes, and the constraints imply that one key gives
both pk and the value. -/
def Ok : Prop := ∀ g c, let y := val g (P.parse c); NoDraw (S.verify c.1 c.2.1 c.2.2) ∧
  (∀ v, val g (S.verify c.1 c.2.1 c.2.2) = some v → v = y.2 ∧ val g (P.check y.1) = true) ∧
  (¬ P.untrue y.1 → ∃ s, val g (P.opens c.1 s) ∧ val g (P.value s c.1 c.2.1) = y.2)
/-- v*: the value of the only key of pk, and none if pk has no key or several. -/
def star [Fintype Key] (k : S.PK) (x : S.In) : Prog Q R (Option S.Out) := do
  let b ← all (P.opens k); let v ← all fun s => P.value s k x
  pure (if h : ∃! s, b s then some (v h.choose) else none)
/-- pk has two keys. -/
def twice [Fintype Key] (k : S.PK) : Prog Q R Prop := (fun b => ∃ s s', s ≠ s' ∧ b s ∧ b s') <$> all (P.opens k)
/-- T gives the value of the key where pk has one key, and the test two holds where it has two. -/
def Fits (T : S.Truth) (two : S.PK → Prog Q R Prop) : Prop := ∀ g k, NoDraw (two k) ∧
  (∀ x s, (∀ s', val g (P.opens k s') ↔ s' = s) → val g (T.at' k x) = some (val g (P.value s k x))) ∧
  ∀ s s', s ≠ s' → val g (P.opens k s) → val g (P.opens k s') → val g (two k)
/-- The reduction: it checks each claim, and returns the first untrue statement whose proof passes. -/
def liar [Inhabited X] (A : Unit → Prog Q R (List S.Claim)) : Prog Q R X := do
  (← A ()).foldr (fun c w => do
    let y ← P.parse c; if (← P.check y.1) = true ∧ P.untrue y.1 then pure y.1 else w) (pure default)
end Pin
/-- The chance that the list names an ambiguous pk. -/
def ambiguous (two : S.PK → Prog Q R Prop) (E : Env Q R) (A : Unit → Prog Q R (List S.Claim)) : ℝ :=
  E.Pr do Core.anyOf (← A ()) fun c => two c.1
/-- **A pinned value.** Any accepted value other than v* is an untrue statement, or has an ambiguous pk. The reduction
keeps the quantum queries, and adds the calls that check n claims. -/
def Pinned : Prop := ∀ (Q X Key : Type) (R : Q → Type) (S : Core.Verifier Q R) (P : Pin S X Key) [Inhabited X],
  (∀ [Fintype Key], ∃ plain, P.Fits ⟨P.star, plain⟩ P.twice) ∧ ∀ A,
  (∀ E T two, P.Ok → P.Fits T two → Math.Steady E → S.wrong E T A ≤ cheats E (P.liar A) P.check P.untrue + ambiguous two E A) ∧
    ∀ a o j q d h n n₁ n₂, Counted a o j q d h (A ()) → Core.Short n A → (∀ c, Law.Calls o (P.parse c) n₁) →
      (∀ x, Law.Calls o (P.check x) n₂) → Counted a o j q d (h + n * (n₁ + n₂)) (P.liar A)
/-- With adaptive soundness: a list of n claims holds a wrong value with chance at most the bound on soundness, at the calls that
check them, plus the chance of an ambiguous pk. -/
def PinnedBy : Prop := ∀ (Z G Key : Type) (V : Z → Type) (RG : G → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (O : Ops R Z V) E₀ (ε : ℝ)
  (D : R.Doom ε) b (E : Env G RG) a (U : Core.Verifier (Z ⊕ G) (Two V RG)) (P : Pin U (R.St × Proof O) Key) [Inhabited (R.St × Proof O)]
  T two A (q d h n n₁ n₂ : ℕ), O.QSound E₀ D b → Quantum.Tabled E a → Math.Steady (Core.beside E₀ E) → P.Ok → P.Fits T two →
  (∀ x, P.check x = Core.left (O.verify x.1 x.2)) → (∀ x, P.untrue x → D.False x.1 x.2.later.m0 x.2.later.m1) →
  Select.Player a Qrom.all q d h (A ()) → Core.Short n A → (∀ c, Law.Calls Sum.isLeft (P.parse c) n₁) →
  (∀ s π, Law.Calls Qrom.all (O.verify s π) n₂) →
  U.wrong (Core.beside E₀ E) T A ≤ b q d (h + n * (n₁ + n₂)) + ambiguous two (Core.beside E₀ E) A
end Vrf.Vole
