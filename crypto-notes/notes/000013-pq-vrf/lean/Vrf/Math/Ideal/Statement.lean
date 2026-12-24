import Common.Oracle
/-! # Worlds of oracles, ideal permutations and ciphers, and the H-coefficient method -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function

/-- Public oracles whose tables are read from one value `ω`, drawn at the start. -/
structure World where
  (Z : Type) (R : Z → Type) (Ω : Type) (μ : PMF Ω) (g : Ω → (z : Z) → R z)

namespace World
/-- The probability that a game, which may read `ω` to judge, returns a true proposition. -/
def Pr (W : World) (p : W.Ω → Prog W.Z W.R Prop) : ℝ := ((W.μ.bind fun ω => fixed (W.g ω) (p ω)) True).toReal
/-- The world as an environment. -/
def env (W : World) : Env W.Z W.R := ⟨W.Ω, W.μ, fun z ω => .pure (W.g ω z, ω)⟩
/-- Two independent worlds as one. -/
@[reducible] def prod (W W' : World) : World where
  Z := W.Z ⊕ W'.Z
  R := Two W.R W'.R
  Ω := W.Ω × W'.Ω
  μ := do pure (← W.μ, ← W'.μ)
  g ω | .inl z => W.g ω.1 z | .inr z => W'.g ω.2 z
/-- No oracle. -/
@[reducible] def none : World := ⟨Empty, fun _ => Unit, Unit, .pure (), fun _ _ => ()⟩
/-- A random oracle between finite sets. -/
@[reducible] def table (A B : Type) [Fintype A] [Fintype B] [Nonempty B] : World := ⟨A, fun _ => B, A → B, unif _, id⟩
/-- An ideal permutation of `B`, called forwards (`inl`) or backwards (`inr`). -/
@[reducible] def perm (B : Type) [Fintype B] : World :=
  ⟨B ⊕ B, fun _ => B, Equiv.Perm B, unif _, fun P z => z.elim P P.symm⟩
/-- An ideal cipher: an independent ideal permutation for each key. -/
@[reducible] def cipher (K B : Type) [Fintype K] [Fintype B] : World :=
  ⟨K × (B ⊕ B), fun _ => B, K → Equiv.Perm B, unif _, fun E z => z.2.elim (E z.1) (E z.1).symm⟩
end World

/-- A value that a program computes by calls to the oracles. -/
structure Calc (W : World) (α : Type) where
  prog : Prog W.Z W.R α
  val : W.Ω → α
  runs : ∀ ω, fixed (W.g ω) prog = .pure (val ω)

/-! ## Sampling an ideal cipher as it is read -/
section Lazy
variable {K B : Type} [Fintype K] [Fintype B]
/-- The entries (key, input, output) that are fixed so far. -/
abbrev Entries (K B : Type) := List (K × B × B)
/-- The answers that the entries allow: the listed one, or any block that is still free on the other side. -/
def allowed (T : Entries K B) : K × (B ⊕ B) → Finset B
  | (k, .inl x) => if ∃ y, (k, x, y) ∈ T then Finset.univ.filter fun y => (k, x, y) ∈ T
      else Finset.univ.filter fun y => ∀ x', (k, x', y) ∉ T
  | (k, .inr y) => if ∃ x, (k, x, y) ∈ T then Finset.univ.filter fun x => (k, x, y) ∈ T
      else Finset.univ.filter fun x => ∀ y', (k, x, y') ∉ T
/-- The entry that a call and its answer fix. -/
def entry : K × (B ⊕ B) → B → K × B × B | (k, .inl x), y => (k, x, y) | (k, .inr y), x => (k, x, y)
/-- The host that draws each answer uniformly among those allowed. -/
def lazyCipher [Nonempty B] (z : K × (B ⊕ B)) (T : Entries K B) : PMF (B × Entries K B) :=
  (if h : (allowed T z).Nonempty then PMF.uniformOfFinset _ h else unif B).map fun b => (b, entry z b :: T)
/-- The host that reads a whole cipher and lists the entries that were read. -/
def readCipher (E : K → Equiv.Perm B) (z : K × (B ⊕ B)) (T : Entries K B) : PMF (B × Entries K B) :=
  .pure ((World.cipher K B).g E z, entry z ((World.cipher K B).g E z) :: T)
end Lazy
/-- A cipher drawn whole and one drawn as it is read give one joint law of the result and the entries. -/
def LazyCipher : Prop := ∀ (K B α : Type) [Fintype K] [Fintype B] [Nonempty B] (p : Prog (K × (B ⊕ B)) (fun _ => B) α),
  ((World.cipher K B).μ.bind fun E => lawWith (readCipher E) p []) = lawWith lazyCipher p []

/-! ## The H-coefficient method -/
section Coefficient
variable {Z α : Type} {R : Z → Type}
/-- Calls with their answers, the newest first. -/
abbrev Transcript (R : Z → Type) := List (Σ z, R z)
/-- The program with the list of its calls. -/
def transcript (p : Prog Z R α) : Prog Z R (α × Transcript R) :=
  p.serve (fun z L => (fun v => (v, ⟨z, v⟩ :: L)) <$> call z) []
/-- The tables give the answers of the transcript. -/
def Agrees (g : (z : Z) → R z) (τ : Transcript R) : Prop := ∀ e ∈ τ, g e.1 = e.2
end Coefficient
/-- Two worlds on the same calls, each with a further value that the analysis adds to the transcript. If each good pair of
transcript and value is at least `1 - ε` times as likely in the first world as in the second, the advantage is at most `ε` plus the
chance of a bad pair in the second world. -/
def Coefficient : Prop := ∀ (Z : Type) (R : Z → Type) (Ω₀ Ω₁ X : Type) (μ₀ : PMF Ω₀) (μ₁ : PMF Ω₁)
    (g₀ : Ω₀ → (z : Z) → R z) (g₁ : Ω₁ → (z : Z) → R z) (r₀ : Ω₀ → X) (r₁ : Ω₁ → X)
    (Bad : Transcript R → X → Prop) (ε : ℝ), 0 ≤ ε →
  (∀ τ x, ¬ Bad τ x → (1 - ε) * (μ₁.toOuterMeasure {ω | Agrees (g₁ ω) τ ∧ r₁ ω = x}).toReal
    ≤ (μ₀.toOuterMeasure {ω | Agrees (g₀ ω) τ ∧ r₀ ω = x}).toReal) →
  ∀ D : Prog Z R Prop,
    |World.Pr ⟨Z, R, Ω₀, μ₀, g₀⟩ (fun _ => D) - World.Pr ⟨Z, R, Ω₁, μ₁, g₁⟩ fun _ => D|
      ≤ ε + World.Pr ⟨Z, R, Ω₁, μ₁, g₁⟩ fun ω => (fun r => Bad r.2 (r₁ ω)) <$> transcript D

end Vrf.Ideal
