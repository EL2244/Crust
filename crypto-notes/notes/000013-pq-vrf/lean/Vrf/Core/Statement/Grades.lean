import Common.Dist
import Vrf.Core.Statement.Scheme
/-! # Grades of uniqueness

An output is read as a set of candidates, and a rejection as the empty set. A *menu* bounds what the owner of any key can get
accepted. Here menus are pinned: functions of key, input and tables. A scheme has a grade at a menu if it meets the grade's
*limits* and `escapes` is small. Fairness also needs a menu of values that does not read the outer hash. -/
noncomputable section
namespace Vrf.Core
open Classical Common
open scoped ENNReal
variable {Q Y : Type} {R : Q → Type}
namespace Verifier
variable (S : Verifier Q R) (E : Env Q R) (list : S.Out → Finset Y)
/-- The candidates of a verdict. -/
def seen (v : Option S.Out) : Finset Y := v.elim ∅ list
structure Menu (Y : Type) where (at' : S.PK → S.In → Prog Q R (Finset Y)) (plain : ∀ k x, NoDraw (at' k x))
/-- **Escape:** an accepted set misses the menu. -/
def escapes (M : S.Menu Y) (A : Unit → Prog Q R (List S.Claim)) : ℝ := E.Pr do
  anyOf (← A ()) fun c => do
    let v ← S.verify c.1 c.2.1 c.2.2; let m ← M.at' c.1 c.2.1; pure ((S.seen list v).Nonempty ∧ Disjoint (S.seen list v) m)
/-- **A fork of lists:** two accepted sets with no common candidate. -/
def splits (A : Unit → Prog Q R (S.Claim × S.Proof)) : ℝ := E.Pr do
  let (c, p) ← A (); let v ← S.verify c.1 c.2.1 c.2.2; let w ← S.verify c.1 c.2.1 p
  pure ((S.seen list v).Nonempty ∧ (S.seen list w).Nonempty ∧ Disjoint (S.seen list v) (S.seen list w))
/-- The verifier's sets have at most `L` members. -/
def Lists (L : ℕ) : Prop := ∀ k x p, Leaves (fun v => (S.seen list v).card ≤ L) (S.verify k x p)
variable {S}
def Menu.Single (M : S.Menu Y) : Prop := ∀ k x, Leaves (·.card ≤ 1) (M.at' k x)
/-- For all tables, keys and inputs, the menu's mean size over the answer at the inner hash's point is at most `s`. -/
def Menu.Mean (M : S.Menu Y) (inner : S.PK → S.In → Q) (ν : (z : Q) → PMF (R z)) (s : ℝ) : Prop := ∀ g k x,
  mean (ν (inner k x)) (fun u => mean (fixed (Function.update g (inner k x) u) (M.at' k x)) (·.card)) ≤ .ofReal s
/-- The menu of a pair does not read the inner hash at other pairs. -/
def Menu.Local (M : S.Menu Y) (inner : S.PK → S.In → Q) : Prop := ∀ g k x k' x' u, (k', x') ≠ (k, x) →
  fixed (Function.update g (inner k' x') u) (M.at' k x) = fixed g (M.at' k x)
end Verifier
namespace Scheme
variable (S : Scheme Q R) (E : Env Q R)
/-- The limits of **gapped(δ)**. **Exact** is gapped at a negligible rate, such as `2^-128`. Outputs are their own candidates. -/
def Gapped (M : S.Menu S.Out) (δ : ℝ) : Prop := M.Single ∧ ∀ x a, S.gapAt E x a ≤ δ
/-- The limits of **listed(δ, L)**, with failures at rate `η`. An output is fixed by its candidates. -/
def Listed (list : S.Out → Finset Y) (M : S.Menu Y) (η δ : ℝ) (L : ℕ) : Prop :=
  Function.Injective list ∧ M.Single ∧ S.Lists list L ∧ ∀ x a, S.gapAt E x a ≤ η ∧
    E.Pr (do let k ← S.keygen; (fun y => (S.seen list y).card ≠ 1) <$> S.eval k.1 k.2 x) ≤ δ
/-- The outputs that an honest owner gets accepted on `x` by one proof for each member of `tries`, each from the key `k`. -/
def finds (tries : List S.Aux) (k : S.PK × S.SK) (x : S.In) : Prog Q R (Finset S.Out) := tries.foldr (fun a w => do
  let v ← (← S.prove k.1 k.2 x a).1.1.elim (pure none) (S.verify k.1 x); pure (v.toFinset ∪ (← w))) (pure ∅)
/-- The limits of **counted(ε)**, on random oracles: an honest owner finds at least `s` outputs on average, and the menu of a stateless
prover is local, with mean size at most `(1 + ε) s`. Each pair of key and input has its own point of the inner hash. The length
of `tries` is the owner's cost, which each claim fixes. -/
def Counted (ν : (z : Q) → PMF (R z)) (M : S.Menu S.Out) (inner : S.PK → S.In → Q) (tries : List S.Aux) (s ε : ℝ) : Prop :=
  0 < s ∧ S.Stateless ∧ Function.Injective (Function.uncurry inner) ∧ M.Local inner ∧ M.Mean inner ν ((1 + ε) * s) ∧
    ∀ x, .ofReal s ≤ mean ((Env.random ν).law do S.finds tries (← S.keygen) x) (·.card)
end Scheme
end Vrf.Core
