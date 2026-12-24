import LearningDnf.Learning.Classes

/-! # Hard formulas, and their terms -/

noncomputable section
namespace LearningDnf
open Pke Filter

/-- A way to draw a function f from the class C, together with a distribution of the points, such that the labels of up to
2^L independent points are pseudorandom at level L even when the points are visible. Nobody need be able to sample it. -/
structure HardLabels {N : ℕ} (C : Class N) (L : ℕ) : Type 1 where
  /-- The coins that choose the function and the distribution. -/
  Ω : Coins
  /-- The coins that choose one point. -/
  Ξ : Coins
  f : Ω → V N → F2
  point : Ω → Ξ → V N
  mem : ∀ ω, C (f ω)
  random : ∀ (A : Type) [Fintype A], Fintype.card A ≤ 2 ^ L → PseudorandomGiven (2 ^ L) (1 / 2 ^ L)
    (fun (p : Ω × (A → Ξ)) a => point p.1 (p.2 a)) fun p a => f p.1 (point p.1 (p.2 a))

/-- No point is more than B times as likely as under the uniform distribution. -/
def HardLabels.Smooth {N L : ℕ} {C : Class N} (d : HardLabels C L) (B : ℕ) : Prop :=
  ∀ ω x, (law (d.point ω)).pr (· = x) ≤ B / 2 ^ N

/-- The name of a literal or of a constant. -/
abbrev Name (N : ℕ) : Type := Option (Fin N) × F2

def Name.value {N : ℕ} (l : Name N) (x : V N) : F2 := l.1.elim 0 x + l.2

/-- A name has m + 2 bits. -/
theorem Name.fits_in_bits (m : ℕ) : Fintype.card (Name (2 ^ m)) ≤ 2 ^ (m + 2) := by
  have := m.two_pow_pos
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ZMod.card, pow_add]
  omega

/-- The product of the named literals and constants. -/
def termValue {N K : ℕ} (T : Fin K → Name N) (x : V N) : F2 := ∏ k, (T k).value x

/-- A draw is a hard DNF formula on N = 2^m variables together with one short term. Whenever the term holds the label is 1,
and in a quarter of the draws it holds at a fraction 1/(8N) of the points. -/
structure Draw (m L : ℕ) : Type 1 extends HardLabels (IsDnf (2 ^ m)) L where
  term : Ω → Fin (4 * m) → Name (2 ^ m)
  never_errs : ∀ ω x, termValue (term ω) x = 1 → f ω x = 1
  often_good : 1 / 4 ≤ (unif Ω).pr fun ω => 1 / (8 * 2 ^ m) ≤ (law (point ω)).pr fun x => termValue (term ω) x = 1

/-- For all large m there is a draw at level m^γ. -/
def Draws (γ : ℝ) : Prop := ∀ᶠ m : ℕ in atTop, Nonempty (Draw m ⌊(m : ℝ) ^ γ⌋₊)

/-- The same, with distributions that are within a factor N² of the uniform one. -/
def SmoothDraws (γ : ℝ) : Prop := ∀ᶠ m : ℕ in atTop, ∃ d : Draw m ⌊(m : ℝ) ^ γ⌋₊, d.Smooth (4 ^ m)

theorem SmoothDraws.draws {γ : ℝ} (h : SmoothDraws γ) : Draws γ := h.mono fun _ ⟨d, _⟩ => ⟨d⟩

/-- For infinitely many K and all large m, some K-juntas on 2^m variables have labels that are pseudorandom at level K^δ
m. -/
def HardJuntas (δ : ℝ) : Prop :=
  ∃ᶠ K : ℕ in atTop, ∀ᶠ m : ℕ in atTop, Nonempty (HardLabels (IsJunta K (2 ^ m)) (⌊(K : ℝ) ^ δ⌋₊ * m))

end LearningDnf
