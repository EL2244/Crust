import Vrf.Qrom.Statement.Counted
import Common.OracleGames.Statement.ReprogramMany
/-! # Counted players with an input, private oracles and reprogramming

A game's code hands its attacker an input. The attacker's registers are fixed before that input, so the counts must hold
for one attacker at all inputs (Played), where Counted at each input allows one for each. -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum
variable {I Q α : Type} {R : Q → Type}

/-- One attacker, with the counts of Counted, has the law of p i at each input i under every host. -/
def Played (a o : Q → Bool) (j q d h : ℕ) (p : I → Prog Q R α) : Prop :=
  ∃ A : Attacker I Q R α, A.Meets o (Reads a o · j) q d h ∧ ∀ i, Same (p i) (A.shadow i)
/-- Shadows are played, also at a budget for one oracle. So are classical programs and a counted program that ignores
the input. A played program is counted at each input, inputs may be renamed, and counts may grow. -/
def Plays : Prop := ∀ (I Q α : Type) (R : Q → Type) (a o : Q → Bool) (j q d h : ℕ),
  (∀ (A : Attacker I Q R α) c, A.Caps c j q d h → (∀ x, c x → a x) → (∀ x, o x → c x) → Played a o j q d h A.shadow) ∧
  (∀ A : Attacker I Q R α, mass A.start = 1 → (∀ i, Budget a o j (A.tree i) q d h) → Played a o j q d h A.shadow) ∧
  (∀ p : I → Prog Q R α, (∀ i, Law.Calls o (p i) h) → Played a o j q d h p) ∧
  (∀ p : Prog Q R α, Counted a o j q d h p → Played a o j q d h fun _ : I => p) ∧
  ∀ p : I → Prog Q R α, Played a o j q d h p → (∀ i, Counted a o j q d h (p i)) ∧
    (∀ (J : Type) (f : J → I) (p' : J → Prog Q R α), (∀ y, Same (p' y) (p (f y))) → Played a o j q d h p') ∧
    ∀ j' q' d' h', j ≤ j' → q ≤ q' → d ≤ d' → h ≤ h' → Played a o j' q' d' h' p
/-- `Enters` for a played program. The code answers a counted oracle call from k counted calls below, and another oracle
call from none, so a budget for one oracle passes through a game with requests. -/
def Around : Prop := ∀ (I J Q G α β : Type) [Nonempty β] (R : Q → Type) [∀ x, Nonempty (R x)] (RG : G → Type)
  (p : I → Prog Q R α) (c : Code I R α J RG β) a o a' o' j q d h k n₁ n₂ n₃, Played a o j q d h p →
  (∀ x s, a x → ∃ f, Reads a' o' f (if o x then k else 0) ∧ c.host x s = (·, s) <$> f) →
  (∀ i, Law.Spends o' (c.first i) n₁ fun y _ => Law.Own a o' c.host (p y.1) y.2 n₂) → (∀ r s, Law.Calls o' (c.last r s) n₃) →
  Played a' o' (j * k) q d (n₁ + n₂ + n₃ + k * h) (c.run p)
/-- Private random oracles are free, if they have finitely many points or the other oracles have finitely many answers. -/
def Aside : Prop := ∀ (I Q Z α : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (a o : Q → Bool) j q d h,
  Finite Z ∨ (∀ x, a x → Finite (R x)) → let a₂ := Sum.elim a all; let o₂ := Sum.elim o fun _ => false
  (∀ p : I → Prog (Q ⊕ Z) (Two R V) α, Played a₂ o₂ j q d h p → Played a o j q d h fun i => aside ν (p i)) ∧
  ∀ p : Prog (Q ⊕ Z) (Two R V) α, Counted a₂ o₂ j q d h p → Counted a o j q d h (aside ν p)
/-- `Around` and `Aside` together, for a layer. -/
def Layered : Prop := ∀ (I J Q G α β : Type) [Nonempty β] (R : Q → Type) [∀ x, Nonempty (R x)] (RG : G → Type)
  (p : I → Prog Q R α) (L : Layer I R α J RG β) a o (a' o' : G → Bool) j q d h k n₁ n₂ n₃, Played a o j q d h p →
  Finite L.Z ∨ (∀ y, a' y → Finite (RG y)) → let a₂ := Sum.elim a' all; let o₂ := Sum.elim o' fun _ => false
  (∀ x s, a x → ∃ f, Reads a₂ o₂ f (if o x then k else 0) ∧ L.host x s = (·, s) <$> f) →
  (∀ i, Law.Spends o₂ (L.first i) n₁ fun y _ => Law.Own a o₂ L.host (p y.1) y.2 n₂) → (∀ r s, Law.Calls o₂ (L.last r s) n₃) →
  Played a' o' (j * k) q d (n₁ + n₂ + n₃ + k * h) (L.run p)
/-- Mean loads on different oracles combine with the larger one through the budgets: each game has its own planting and
bound W_i ε_i, and these add to at most W ε. Joins takes the larger load only table by table. -/
def Larger : Prop := ∀ (ι : Type) [Fintype ι] (qs ds hs : ι → ℕ) (εs : ι → ℝ) (q d h : ℕ) (ε : ℝ), ∑ i, qs i ≤ q →
  (∀ i, ds i ≤ d) → ∑ i, hs i ≤ h → 0 ≤ ε → (∀ i, εs i ≤ ε) → ∑ i, Core.work (qs i) (ds i) (hs i) * εs i ≤ Core.work q d h * ε
/-- Two families of random oracles side by side are one family. -/
def Besides : Prop := ∀ (Z Z' α : Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
  (ν₂ : (z : Z ⊕ Z') → PMF (Two V V' z)) (p : Prog _ (Two V V') α), (∀ z, ν₂ (.inl z) = ν z) → (∀ z, ν₂ (.inr z) = ν' z) →
  (Core.beside (.random ν) (.random ν')).law p = (Env.random ν₂).law p
/-- Adaptive reprogramming (note 000001, ReprogramRule and ReprogramManyRule) for counted players, with s = j q + h. P bounds
the mean sum of the largest masses of the m drawn points, which is at most m ε if each is at most ε. -/
def Reprograms : Prop := ∀ (X S Y : Type) [Fintype Y] [Nonempty Y] (j q d h m : ℕ), let s : ℝ := j * q + h
  (∀ D : Reprogram.Player X S Y Bool, Counted (· matches .ask _) (· matches .ask _) j q d h D →
    Law.Calls (· matches .set _) D m → (∀ P : ℝ, 0 ≤ P → Reprogram.masses D (fun _ => none) ≤ .ofReal P →
      Reprogram.gap D ≤ min (√(m * s * P) + s * P / 2) (√(s * P) + 2 * s * P)) ∧
    ∀ ε : ℝ, 0 ≤ ε → Reprogram.Sets (.ofReal ε) D m →
      Reprogram.gap D ≤ min (m * √(s * ε) + s * m * ε / 2) (√(s * m * ε) + 2 * s * m * ε)) ∧
  ∀ (D : ReprogramMany.Player X S Y Bool) (ε : ℝ), 0 ≤ ε → Counted (· matches .ask _) (· matches .ask _) j q d h D →
    ReprogramMany.Sets (.ofReal ε) D m → ∀ b,
    Near (ReprogramMany.chance b D) (ReprogramMany.chance (!b) D) √(s * m * ε) (s * m * ε)
end Vrf.Qrom
