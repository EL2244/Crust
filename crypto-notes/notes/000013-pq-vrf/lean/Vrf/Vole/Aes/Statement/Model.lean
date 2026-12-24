import Vrf.Vole.Aes.Statement.Bounds
/-! # The trees in terms of arguments

A node is named by its turns, the last turn first. Its argument is its seed plus its index. The children's arguments are the
cipher value plus fixed functions of the argument and of the place, and the counting uses two properties of these functions. -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators

/-- The share of the points that have a property. -/
def pr {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := 𝔼 ω, if E ω then 1 else 0
/-- Any n ≤ k values of a random function at distinct arguments are as prescribed with chance at most p^n. -/
def Spread {Ω A B : Type} [Fintype Ω] (g : Ω → A → B) (p : ℝ) (k : ℕ) : Prop :=
  ∀ (s : Finset A) (y : A → B), s.card ≤ k → pr (fun ω => ∀ a ∈ s, g ω a = y a) ≤ p ^ s.card

/-- A tree with D levels of turns. -/
structure Form (A : Type) [AddCommGroup A] where
  (D : ℕ) (φ : Bool → A → A) (κ : List Bool → A)
  sides : Injective fun u => φ true u - φ false u
  apart : ∀ b π π', π.length = π'.length → π.length < D → κ (b :: π) = κ (b :: π') → π = π'
/-- One function for each level, and the commitment. -/
structure Tab (A Com : Type) where
  (G : ℕ → A → A) (C : A → Com)
/-- The tables of w' at the places in S, and those of w elsewhere. -/
def Tab.mix {A Com : Type} (S : Option ℕ → Prop) (w w' : Tab A Com) : Tab A Com :=
  ⟨fun t => if S (some t) then w'.G t else w.G t, if S none then w'.C else w.C⟩
/-- Independent tables, each of them spread. -/
structure Rand {Ω A Com : Type} [Fintype Ω] (tab : Ω → Tab A Com) (D : ℕ) (p q : ℝ) (k : ℕ) : Prop where
  law : ∀ S (f : Tab A Com → ℝ), 𝔼 ω, f (tab ω) = 𝔼 ω, 𝔼 ω', f ((tab ω).mix S (tab ω'))
  node : ∀ t, 0 < t → t < D → Spread (fun ω => (tab ω).G t) p 4
  leaf : Spread (fun ω => (tab ω).C) q k

/-- All lists of h turns. -/
def paths : ℕ → Finset (List Bool)
  | 0 => {[]}
  | h + 1 => (paths h).image (· ++ [false]) ∪ (paths h).image (· ++ [true])

namespace Form
variable {A Com : Type} [AddCommGroup A] [Fintype A] (F : Form A) (w : Tab A Com)
/-- The argument of the child b of the node π, whose argument is u. -/
def step (b : Bool) (π : List Bool) (u : A) : A := w.G π.length u + F.φ b u + F.κ (b :: π)
/-- The argument of the node ρ ++ π below π. -/
def arg (π : List Bool) (u : A) : List Bool → A
  | [] => u
  | b :: ρ => F.step w b (ρ ++ π) (arg π u ρ)
/-- The argument u at the node π of height h gives the commitments Γ. -/
def Fits (Γ : List Bool → Com) : ℕ → List Bool → A → Prop
  | 0, π, u => w.C u = Γ π
  | h + 1, π, u => ∀ b, Fits Γ h (b :: π) (F.step w b π u)
def fit (Γ : List Bool → Com) (h : ℕ) (π : List Bool) : ℕ := #{u | F.Fits w Γ h π u}
/-- The openings below π that hide one leaf. -/
def opens (Γ : List Bool → Com) : ℕ → List Bool → ℕ
  | 0, _ => 1
  | h + 1, π => ∑ b, opens Γ h (b :: π) * F.fit w Γ h ((!b) :: π)
/-- Two arguments give the same commitments. -/
def Same : ℕ → List Bool → A → A → Prop
  | 0, _, u, v => w.C v = w.C u
  | h + 1, π, u, v => ∀ b, Same h (b :: π) (F.step w b π u) (F.step w b π v)
def cls (h : ℕ) (π : List Bool) (u : A) : ℕ := #{v | F.Same w h π u v}
/-- π is a node of height h, and not the root. -/
def At (h : ℕ) (π : List Bool) : Prop := π.length + h = F.D ∧ π ≠ []
/-- At height h at most n arguments give the same commitments. -/
def Cap (n h : ℕ) : Prop := ∀ π, F.At h π → ∀ u, F.cls w h π u ≤ n
/-- The three properties of a seed at a node of height h. -/
def OneTwin (h : ℕ) (π : List Bool) (u : A) : Prop := ∀ ρ ∈ paths (h - 1), ∀ ρ' ∈ paths (h - 1),
  2 ≤ F.cls w 1 (ρ ++ π) (F.arg w π u ρ) → 2 ≤ F.cls w 1 (ρ' ++ π) (F.arg w π u ρ') → ρ = ρ'
def NoThree (h : ℕ) (π : List Bool) (u : A) : Prop := ∀ ρ₁ ∈ paths h, ∀ ρ₂ ∈ paths h, ∀ ρ₃ ∈ paths h,
  w.C (F.arg w π u ρ₁) = w.C (F.arg w π u ρ₂) → w.C (F.arg w π u ρ₁) = w.C (F.arg w π u ρ₃) → ρ₁ = ρ₂ ∨ ρ₁ = ρ₃ ∨ ρ₂ = ρ₃
def FewMore (x h : ℕ) (π : List Bool) (u : A) : Prop :=
  #{v | ∃ ρ ∈ paths h, w.C v = w.C (F.arg w π u ρ)} < #((paths h).image fun ρ => w.C (F.arg w π u ρ)) + x
/-- Fact 1's event and rows 2, 4 and 5 of Fact 2 occur nowhere. -/
def Wide (M : ℕ) : Prop := F.Cap w M 0 ∧ F.Cap w 3 1 ∧ F.Cap w 2 2 ∧ F.Cap w 1 3
/-- An ordinary tree, for blocks of 2^l leaves. -/
def Ordinary (M x l : ℕ) : Prop := F.Cap w M 0 ∧ F.Cap w 2 1 ∧ F.Cap w 1 2 ∧
  ∀ h, 2 ≤ h → h ≤ l → ∀ π, F.At h π → ∀ u, F.OneTwin w h π u ∧ F.NoThree w h π u ∧ F.FewMore w x h π u
end Form

/-! ## The steps of the count -/
section
variable {Ω A Com : Type} [Fintype Ω] [AddCommGroup A] [Fintype A] [Fintype Com] (F : Form A) (tab : Ω → Tab A Com) (p q : ℝ) (k : ℕ)
/-- **Fact 1.** -/
def Fact1 : Prop := ∀ M, M + 1 ≤ k →
  pr (fun ω => ¬ F.Cap (tab ω) M 0) ≤ Fintype.card Com * (Fintype.card A * q) ^ (M + 1) / (M + 1).factorial
/-- **Fact 2**, row by row, with x = |A| p in place of 1. -/
def Fact2 : Prop := ∀ (M : ℕ) π, let x := Fintype.card A * p; let c (n h : ℕ) (ω : Ω) := F.Cap (tab ω) n h
  let twins (n h : ℕ) (ω : Ω) := ∃ u, n ≤ F.cls (tab ω) h π u
  (F.At 1 π → pr (fun ω => c M 0 ω ∧ twins 3 1 ω) ≤ (x * M) ^ 2 * (M ^ 2 * p) ∧
    pr (fun ω => c M 0 ω ∧ twins 4 1 ω) ≤ (x * M) ^ 2 * (M ^ 2 * p) ^ 2) ∧
  (F.At 2 π → pr (fun ω => (c M 0 ω ∧ c 3 1 ω) ∧ twins 2 2 ω) ≤ (x * M) ^ 2 * (6 * x * p) ∧
    pr (fun ω => (c M 0 ω ∧ c 3 1 ω) ∧ twins 3 2 ω) ≤ (x * M) ^ 2 * (54 * x * p ^ 2)) ∧
  (F.At 3 π → pr (fun ω => ((c M 0 ω ∧ c 3 1 ω) ∧ c 2 2 ω) ∧ twins 2 3 ω) ≤ (x * M) ^ 2 * (24 * x ^ 2 * p ^ 2))
/-- **Fact 3.** Each chance is summed over the argument u at the node π. -/
def Fact3 : Prop := ∀ π ≠ [], ∀ ρ₁ : List Bool, ρ₁.length + π.length ≤ F.D → let x := Fintype.card A * p
  let a (u : A) (ρ : List Bool) (ω : Ω) := F.arg (tab ω) π u ρ
  (∀ y, ∑ u, pr (fun ω => a u ρ₁ ω = y) ≤ x) ∧ ∀ ρ₂, ρ₁ ≠ ρ₂ → ρ₁.length = ρ₂.length →
    ∑ u, pr (fun ω => a u ρ₁ ω = a u ρ₂ ω) ≤ 2 * x ^ 2 ∧ (∀ y y', ∑ u, pr (fun ω => a u ρ₁ ω = y ∧ a u ρ₂ ω = y') ≤ 3 * x ^ 2 * p) ∧
    ∀ ρ₃, ρ₁ ≠ ρ₃ → ρ₂ ≠ ρ₃ → ρ₁.length = ρ₃.length → ∑ u, pr (fun ω => a u ρ₁ ω = a u ρ₂ ω ∧ a u ρ₁ ω = a u ρ₃ ω) ≤ 3 * x ^ 2 * p
end
def Facts : Prop := ∀ (Ω A Com : Type) [Fintype Ω] [Nonempty Ω] [AddCommGroup A] [Fintype A] [Fintype Com] (F : Form A)
  (tab : Ω → Tab A Com) (p q : ℝ) (k : ℕ), Rand tab F.D p q k → 0 ≤ q → 1 ≤ Fintype.card A * p →
  Fact1 F tab q k ∧ Fact2 F tab p ∧ Fact3 F tab p
/-- **Lemma B**, and the bound 6M·N. -/
def LemmaB : Prop := ∀ (A Com : Type) [AddCommGroup A] [Fintype A] (F : Form A) (w : Tab A Com) (Γ : List Bool → Com) (M : ℕ),
  (∀ x l, F.Ordinary w M x l → 2 ≤ l → l < F.D → M ≤ x → F.opens w Γ F.D [] ≤ usual M x l F.D) ∧
  (F.Wide w M → 3 ≤ F.D → F.opens w Γ F.D [] ≤ 6 * M * 2 ^ F.D)
end Vrf.Vole.Aes
