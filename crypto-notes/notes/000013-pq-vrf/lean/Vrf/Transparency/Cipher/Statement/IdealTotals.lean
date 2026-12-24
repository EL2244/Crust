import Vrf.Transparency.Cipher.Statement.Totals
import Vrf.Transparency.Quantum.Statement.PrimitiveHidden
/-! # The sums of `Totals` bound the games with an ideal primitive

Twelve generations. The error of hiding is at most that of five or six shapes, and `W` bounds the work with the honest calls. For an
ideal permutation the labels count as rounds. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Anchored

/-- Theorem 2 for an ideal permutation, with either size of key. -/
def TotalAlternating : Prop := ∀ (X K S F Z Pf K' : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S]
    [Nonempty S] (inn out : K →+ F) (Γ : (P : Equiv.Perm F) → System (Alternating.labelling (S := S) (Ideal.keyed inn out P)).rel V Pf K')
    T keep cut (E₀ : Env Z V) ε (A : Transparency.Attacker _ X F F K _ (Two (fun _ : Bool × F => F) V) Pf 12) (q d h l D m n : ℕ) (W : ℝ) trees,
  Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out → Whole E₀ → (∀ P, Hides (Γ P) T E₀ keep ε) → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  Spends cut A q d h l D m n → m ≤ 2 ^ 56 → ε q d h n ≤ 5 * shapeErr trees W →
  work q (max d (m + 1 : ℕ)) (h + D * l + 2 * m + 13 : ℕ) ≤ W →
  |Ideal.ideally fun P => advantage _ (Γ P) (world (.random Alternating.keyLaw) (fun _ => unif F) E₀) keep cut (fixAttacker (both P) A)| ≤
    2 * (5 * shapeErr trees W) + 24 * (4 / 2 ^ 184) + 48 * modeFigure 1 W
/-- Theorem 2 for an ideal cipher with keys and blocks of 128 bits. -/
def TotalBlock : Prop := ∀ (X K S B Z Pf K' : Type) (V : Z → Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S]
    [Nonempty S] (p : Block.Padding X B) (H : Env S fun _ => B)
    (Γ : (E : K → Equiv.Perm B) → System (Block.labelling (S := S) E p).rel V Pf K') T keep cut (E₀ : Env Z V) ε
    (A : Transparency.Attacker _ X B B K _ (Two (fun _ : K × Bool × B => B) V) Pf 12) (q d h l D m n : ℕ) (W : ℝ) trees,
  card K = 2 ^ 128 → card B = 2 ^ 128 → Whole H → Whole E₀ → (∀ E, Hides (Γ E) T E₀ keep ε) → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  Spends cut A q d h l D m n → ε q d h n ≤ 5 * shapeErr trees W → work q d (h + 3 * m + 24 : ℕ) ≤ W →
  |Block.ideally fun E => advantage _ (Γ E) (world H (fun x => .pure (p.pad x)) E₀) keep cut (fixAttacker (fun z => both (E z.1) z.2) A)| ≤
    2 * (5 * shapeErr trees W) + 24 * (10 / 2 ^ 128) + 48 * √(W / 2 ^ 128)
/-- Theorem 4 for an ideal permutation, with at most `2^40` entries in all. -/
def TotalHidden : Prop := ∀ (X K S F Sh C Sd Z Pf K' : Type) (V : Z → Type) [Field F] [AddCommGroup K] [AddCommGroup Sh] [Fintype F]
    [Fintype K] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (inn out : K →+ F) (key : F → K) (short : F →+ Sh)
    (Γ : (π : Equiv.Perm F) → System ((Ideal.cipher inn out key short π).rel (S := S)) V Pf K') T keep dig le cutA cut first hidden
    (E₀ : Env Z V) ε (A : Anchored.Attacker X K S F Sh C Pf Sd (Two (fun _ : Bool × F => F) V) 12) (a u l s q d h : ℕ) (W : ℝ) trees,
  let c := Ideal.cipher inn out key short
  let real π b := (anchoredWorld E₀).Pr ((Anchored.labelling (c π).E).real (Γ π)
    (stored keep (sealed (c π) (Anchored.run (c π) dig le cutA cut first hidden b (fixHidden (both π) A)))))
  Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out → Setting F Sh → (unif F).map key = unif K → Whole E₀ →
  (∀ π, Hides (Γ π) T E₀ keep ε) → (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ r, r.length ≤ a → (cutA r).length ≤ s) →
  (∀ r, r.length ≤ a → (cut r).length ≤ s) → Orders A a u l → Asks all q d h A → l ≤ 2 ^ 55 → 12 * a ≤ 2 ^ 40 →
  ε q d h (u + l + 11 * (3 * s + 2)) ≤ 6 * shapeErr trees W → work q (max d (l + 48 * a + 1 : ℕ)) (h + 2 * l + 180 * a + 13 : ℕ) ≤ W →
  |Ideal.ideally fun π => real π false - real π true| ≤
    2 * (6 * shapeErr trees W) + 24 * (4 / 2 ^ 184) + 24 * modeFigure 1 W + 2 * modeFigure 4 W + 2 * (2 ^ 40) ^ 2 / 2 ^ 320
/-- With `2^40` labels as rounds, `2^68` quantum queries at any smaller depth count as the work `2^110`, and half as many stay below
it with `2^66` classical calls. At the depth `2^20` their own work is `2^90`. -/
def Shallow : Prop := (∀ d h : ℝ, 0 ≤ h → 2 ^ 110 ≤ work (2 ^ 68) (max d (2 ^ 40)) h) ∧
  (∀ d : ℝ, d ≤ 2 ^ 40 → work (2 ^ 67) (max d (2 ^ 40)) (2 ^ 66) ≤ 2 ^ 110) ∧ work (2 ^ 68) (2 ^ 20) 0 = 2 ^ 90
end Vrf.Transparency.Post
