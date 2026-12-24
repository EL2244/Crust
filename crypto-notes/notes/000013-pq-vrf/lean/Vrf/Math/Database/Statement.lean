import Quantum.Statement.Rules
import Quantum.Textbook.Statement
/-! # The database lemma

A player queries a random oracle from X to Y. The game keeps the entries of the classical calls `look`, and the player wins
if they have a property that is kept when a list grows. One new random answer gives the property with chance at most δ.
The property may read a state, which starts at a draw w and moves at the calls `step`, such as the registration of keys
and a later beacon. After Chung, Fehr, Huang and Liao (Eurocrypt 2021, Corollary 4.2, Lemma 5.6 and Theorem 5.17). Each
query of a quantum player counts alone, so the bounds have no form with depth. -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Quantum.Textbook
variable {X Y K B σ ι Q α : Type} {R : Q → Type}

/-- A list of points with their answers. -/
abbrev Entries (X Y : Type) := Finset (X × Y)
/-- No point has two answers. -/
def Table (D : Entries X Y) : Prop := ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b
/-- ask and look give the value at a point, and look is recorded. step k moves the state, and shows a draw. -/
inductive Call (X K : Type) | ask (x : X) | look (x : X) | step (k : K)
abbrev Call.Reply (Y B : Type) : Call X K → Type | .ask _ | .look _ => Y | .step _ => B
/-- wins is the property. load s i counts entries of a kind i, and a list is heavy once a load reaches top. -/
structure Game (X Y K B σ ι : Type) where
  (start : PMF σ) (draw : σ → K → PMF B) (next : σ → K → B → σ)
  (wins : σ → Entries X Y → Prop) (load : σ → ι → Entries X Y → ℕ) (top : ℕ)
variable [Fintype Y] [Nonempty Y] (Γ : Game X Y K B σ ι)
def Game.Heavy (s : σ) (D : Entries X Y) : Prop := ∃ i, Γ.top ≤ Γ.load s i D
/-- A table of fewer than N entries, and a point that it does not hold. -/
def Fresh (N : ℕ) (D : Entries X Y) (x : X) : Prop := Table D ∧ D.card < N ∧ ∀ y, (x, y) ∉ D
/-- On tables of at most N entries: a new answer wins with chance δ unless the table is heavy, it raises a load by at most
one and with chance η, and a step wins with chance ε and keeps the loads. -/
structure Game.Ok (N : ℕ) (δ η ε : ℝ) : Prop where
  empty : ∀ s ∈ Γ.start.support, ¬ Γ.wins s ∅ ∧ ∀ i, Γ.load s i ∅ = 0
  grows : ∀ s D D', Table D' → D ⊆ D' → (Γ.wins s D → Γ.wins s D') ∧ ∀ i, Γ.load s i D ≤ Γ.load s i D'
  rare : ∀ s D x, Fresh N D x → ¬ Γ.wins s D → ¬ Γ.Heavy s D → pr (unif Y) (fun y => Γ.wins s (insert (x, y) D)) ≤ δ
  slow : ∀ s D x i, Fresh N D x → (∀ y, Γ.load s i (insert (x, y) D) ≤ Γ.load s i D + 1) ∧
    pr (unif Y) (fun y => Γ.load s i D < Γ.load s i (insert (x, y) D)) ≤ η
  late : ∀ s D k, Table D → D.card ≤ N → (∀ b i, Γ.load (Γ.next s k b) i D = Γ.load s i D) ∧
    (¬ Γ.wins s D → pr (Γ.draw s k) (fun b => Γ.wins (Γ.next s k b) D) ≤ ε)
def answer : (c : Call X K) → σ × Entries X Y → Prog X (fun _ => Y) (c.Reply Y B × σ × Entries X Y)
  | .ask x, u => (·, u) <$> call x
  | .look x, u => (fun y => (y, u.1, insert (x, y) u.2)) <$> call x
  | .step k, u => (fun b => (b, Γ.next u.1 k b, u.2)) <$> sample (Γ.draw u.1 k)
/-- The chance of E on the last state and the record. The player sees the first state. -/
def chance (P : σ → Prog (Call X K) (Call.Reply Y B) Unit) (E : σ → Entries X Y → Prop) : ℝ :=
  pr (random do let s ← sample Γ.start; Prod.snd <$> (P s).serve (answer Γ) (s, ∅)) fun u => E u.1 u.2
/-- The rule on an adversary p whose oracle calls o marks. A relay answers such a call by at most one ask or one call of a
side oracle, makes at most n asks and looks of its own, and takes at most m steps. e bounds the chance of a win, and e'
that of a heavy record. |ι| is at most J. -/
def Resists (o : Q → Bool) (p : Prog Q R α) (n m N J top : ℕ) (δ η ε e e' : ℝ) : Prop :=
  ∀ (X Y K B σ ι : Type) [Fintype Y] [Nonempty Y] [Fintype ι] (Γ : Game X Y K B σ ι) (H : σ → Relay R (Call.Reply (X := X) (K := K) Y B)),
    Γ.Ok N δ η ε → Fintype.card ι ≤ J → Γ.top = top →
    (∀ s, (H s).Fits o (· matches .ask _) (fun c => !c matches .step _) p 1 n ∧ Law.Calls (· matches .step _) ((H s).run p) m) →
    let P s := (fun _ => ()) <$> (H s).run p
    chance Γ P Γ.wins ≤ e ∧ chance Γ P Γ.Heavy ≤ e'
/-- A classical program with q calls, so N = q + n queries in all. -/
def Counted : Prop := ∀ (Q α : Type) (R : Q → Type) o (p : Prog Q R α) (q n m J top : ℕ) (δ η ε : ℝ),
  Law.Calls o p q → 0 ≤ δ → 0 ≤ η → 0 ≤ ε → 0 < top → let N := q + n; let b := J * (N.choose top * η ^ top)
  Resists o p n m N J top δ η ε (N * δ + m * ε + b) b
/-- A quantum adversary with q queries in superposition and h classical ones, so N = q + h + n. Each query adds at most
√(10 δ) to the root of the chance, and the root b of the weight of heavy tables. -/
def Quantum : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o (q d h n m J top : ℕ) (δ η ε : ℝ),
  A.Caps o 1 q d h → 0 ≤ δ → 0 ≤ η → 0 ≤ ε → 0 < top → let N := q + h + n; let b := √J * (N.choose top * √(10 * η) ^ top)
  Resists o (A.shadow ()) n m N J top δ η ε ((N * (√(10 * δ) + b) + √(m * ε)) ^ 2) (b ^ 2)
def Claim : Prop := Counted ∧ Quantum
end Vrf.Database
