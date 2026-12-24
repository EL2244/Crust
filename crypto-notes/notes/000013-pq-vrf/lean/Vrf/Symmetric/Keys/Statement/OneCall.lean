import Vrf.Qrom.Statement.Plant
/-! # Two calls are necessary (designs/d-symmetric/proofs.md, section 5)

The proved relation makes one call of the primitive. Public hashes are fixed functions, which each field below may read. -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom
variable {Z : Type} {V : Z → Type}

/-- A secret holds the key with the calls that key generation made and their answers (`held`). The relation reads the answer
at one point `pt`. Evaluation may make any calls and draws. -/
structure OneCall (V : Z → Type) where
  (Sec PK In Out Wit : Type) [fin : Fintype Sec] [ne : Nonempty Sec]
  (pk : Sec → PK) (held : Sec → (z : Z) → Option (V z)) (eval : Sec → In → Prog Z V (Out × Wit))
  (pt : PK → In → Out × Wit → Z) (check : (p : PK) → (x : In) → (r : Out × Wit) → V (pt p x r) → Prop)
attribute [instance] OneCall.fin OneCall.ne
namespace OneCall
variable (S : OneCall V)
def Valid (g : Table V) (p : S.PK) (x : S.In) (r : S.Out × S.Wit) : Prop := S.check p x r (g (S.pt p x r))
def Keeps (g : Table V) (σ : S.Sec) : Prop := ∀ z v, S.held σ z = some v → g z = v
/-- Honest witnesses pass, on every table that keeps the answers of key generation. -/
def Complete : Prop := ∀ g σ x, S.Keeps g σ → ∀ r ∈ (fixed g (S.eval σ x)).support, S.Valid g (S.pk σ) x r
/-- The secret alone, with no call, proves a value other than `y` at `x`. -/
def Other (σ : S.Sec) (x : S.In) (y : S.Out) (r : S.Out × S.Wit) : Prop :=
  r.1 ≠ y ∧ ∃ v, S.held σ (S.pt (S.pk σ) x r) = some v ∧ S.check (S.pk σ) x r v
/-- The attacker sees the public key and `n` evaluations. It takes any secret that agrees with them, and evaluates at `x` with
that secret's answers where it has them and the primitive's elsewhere. -/
def attack {n : ℕ} (p : S.PK) (seen : Fin n → S.In × S.Out) (x : S.In) : Prog Z V (S.Out × S.Wit) :=
  let σ := epsilon fun σ => S.pk σ = p ∧ ∀ i r, ¬ S.Other σ (seen i).1 (seen i).2 r
  (S.eval σ x).via fun z => (S.held σ z).elim (call z) pure
/-- The owner has the secret `σ` and the values `y`. Inputs are drawn from `χ`. The attacker predicts the value at a new
input, or proves another value there, or else the owner's secret proves another value at an input that was evaluated. -/
def breaks (g : Table V) (σ : S.Sec) (y : S.In → S.Out) (χ : PMF S.In) (n : ℕ) : ℝ := (Env.fixed g).Pr do
  let xs ← sample (each n fun _ => χ); let x ← sample χ
  let r ← S.attack (S.pk σ) (fun i => (xs i, y (xs i))) x
  pure ((r.1 = y x ∧ ∀ i, xs i ≠ x) ∨ (r.1 ≠ y x ∧ S.Valid g (S.pk σ) x r) ∨ ∃ i r', S.Other σ (xs i) (y (xs i)) r')
end OneCall
/-- **One call is not enough.** At each table and secret, about as many evaluations as the secret has bits, and the calls of one
evaluation, break pseudorandomness or uniqueness. What `Other` names is a valid witness under the owner's table. -/
def TwoCalls : Prop := ∀ (Z : Type) (V : Z → Type) (S : OneCall V), S.Complete → ∀ (n : ℕ),
  (∀ e, (∀ σ x, Law.Calls all (S.eval σ x) e) → ∀ p (seen : Fin n → _) x, Law.Calls all (S.attack p seen x) e) ∧
  (∀ g σ x y r, S.Keeps g σ → S.Other σ x y r → S.Valid g (S.pk σ) x r) ∧
  ∀ g σ y χ (ε ρ : ℝ), 0 ≤ ε → ε ≤ 1 → Spread χ ρ →
    1 - ε - Fintype.card S.Sec * (1 - ε) ^ n - n * ρ ≤ S.breaks g σ y χ n
end Vrf.Symmetric.Keys
