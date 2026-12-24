import Vrf.Nizk.Statement
/-! # Lucky answers of random oracles

The classical core of Fiat–Shamir, round by round. A player calls random oracles, and a table holds the answers so far. An
answer may carry a digest, and a point may name digests, so that entries link into chains and trees. A game says which
tables are won. If one call wins with chance at most ε, unless a digest comes late or twice, then q calls win with chance at
most q ε, and the digests add a term in q². A call also reveals the other points of its cell. So a win may read other
points of the oracle, up to finite tables that count as known to the player. -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Nizk Function
variable {G Z D α : Type} {RG : G → Type} {V : Z → Type}

/-- The chance of an event. -/
def chance (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {a | E a}).toReal
/-- The answers that are known. -/
abbrev Table (V : Z → Type) := (z : Z) → Option (V z)
def Grows (T T' : Table V) : Prop := ∀ z v, T z = some v → T' z = some v
/-- The result of a program that draws nothing and finds all its answers in the table. -/
def look (T : Table V) : Prog Z V α → Option α
  | .ret a => some a
  | .draw .. => none
  | .ask z k => (T z).bind fun v => look T (k v)
/-- A list of queries as a table. -/
def table (L : Log V) : Table V := L.foldr (fun e T => update T e.1 (some e.2)) fun _ => none

/-- The digest that an answer carries, and the digests that a point names. -/
structure Links (V : Z → Type) (D : Type) where
  (head : (z : Z) → V z → Option D) (names : Z → Finset D)
namespace Links
variable (Λ : Links V D)
def Has (T : Table V) (z : Z) (d : D) : Prop := ∃ v, T z = some v ∧ Λ.head z v = some d
/-- Two points have one digest. -/
def Clash (T : Table V) : Prop := ∃ z z' d, z ≠ z' ∧ Λ.Has T z d ∧ Λ.Has T z' d
/-- T' extends T, and no new digest lies in A or is named by a point of T. -/
def Quiet (A : Finset D) (T T' : Table V) : Prop :=
  Grows T T' ∧ ∀ z d, T z = none → Λ.Has T' z d → d ∉ A ∧ ∀ x, T x ≠ none → d ∉ Λ.names x
/-- The point that has the digest d. -/
def pre (T : Table V) (d : D) : Option Z := if h : ∃ z, Λ.Has T z d then some h.choose else none
/-- The point has no part in links. -/
def Loose (z : Z) : Prop := Λ.names z = ∅ ∧ ∀ v, Λ.head z v = none
end Links

/-- A call of z reveals the points of its cell, in their order. -/
structure Game (V : Z → Type) (D : Type) extends Links V D where
  (cell : Z → List Z) (Won : Table V → Prop)
/-- Calls the points of a list. -/
def read : List Z → Prog Z V Unit | [] => pure () | z :: l => call z >>= fun _ => read l
/-- The table after these calls. -/
def reveal (ν : (z : Z) → PMF (V z)) (l : List Z) (T : Table V) : PMF (Table V) :=
  (lawWith (Env.random ν).answer (read l) T).map Prod.snd
namespace Game
variable (Γ : Game V D) (ν : (z : Z) → PMF (V z))
/-- Each cell is known wholly or not at all. -/
def Ready (T : Table V) : Prop := ∀ z, T z ≠ none → ∀ x ∈ Γ.cell z, T x ≠ none
/-- Cells hold their points and are closed, and the empty table is not won. Each digest has a chance of at most γ, a point names at most k digests, at most c points of a cell are not loose, and
a cell wins with chance at most ε if its digests are new and were not named before. -/
structure Ok (ε γ : ℝ) (k c : ℕ) : Prop where
  spread : ∀ z d, chance (ν z) (Γ.head z · = some d) ≤ γ
  few : ∀ z, (Γ.names z).card ≤ k
  self : ∀ z, z ∈ Γ.cell z
  closed : ∀ z, ∀ x ∈ Γ.cell z, Γ.cell x ⊆ Γ.cell z
  small : ∀ z, ((Γ.cell z).filter fun x => ¬ Γ.Loose x).length ≤ c
  start : ¬ Γ.Won fun _ => none
  rare : ∀ T z, Γ.Ready T → ¬ Γ.Clash T → ¬ Γ.Won T → T z = none → chance (reveal ν (Γ.cell z) T) (fun T' =>
    Γ.Won T' ∧ ¬ Γ.Clash T' ∧ Γ.Quiet ((Γ.cell z).toFinset.biUnion Γ.names) T T') ≤ ε
/-- The oracles of `rom`, where a call reveals its cell first, with a mark that is set once the table is won or has a clash. -/
def env (E : Env G RG) : Env (G ⊕ Z) (Two RG V) where
  σ := E.σ × Table V × Prop
  start := E.start.map (·, fun _ => none, False)
  answer
    | .inl g, u => (E.answer g u.1).map fun r => (r.1, r.2, u.2)
    | .inr z, u => (reveal ν (Γ.cell z) u.2.1).bind fun T => ((Env.random ν).answer z T).map fun r =>
        (r.1, u.1, r.2, u.2.2 ∨ Γ.Won r.2 ∨ Γ.Clash r.2)
/-- The result with the last table and the mark. -/
def run (E : Env G RG) (p : World RG V α) : PMF (α × Table V × Prop) :=
  (Γ.env ν E).start.bind fun u => (lawWith (Γ.env ν E).answer p u).map fun r => (r.1, r.2.2)
end Game
/-- The bound for q calls. -/
def bound (ε γ : ℝ) (k c q : ℕ) : ℝ := q * ε + (k + 1 / 2) * (c * q) ^ 2 * γ

/-- Revealing more changes no result, and the mark is rare. -/
def Lucky : Prop := ∀ (G Z D α : Type) (RG : G → Type) (V : Z → Type) (Γ : Game V D) ν (E : Env G RG) (p : World RG V α),
  (Γ.run ν E p).map Prod.fst = (rom E ν).law p ∧
  ∀ ε γ k c q, Γ.Ok ν ε γ k c → 0 ≤ ε → 0 ≤ γ → Law.Calls Sum.isRight p q → chance (Γ.run ν E p) (·.2.2) ≤ bound ε γ k c q

/-! ## One challenge at a time -/
/-- lucky T z v says that the answer v at z ends a doomed transcript, which is read from z and T. It may follow the digests
that z names, and may read the points also z, which are revealed before z, are loose and are never lucky. -/
structure Luck (V : Z → Type) (D : Type) extends Links V D where
  (also : Z → List Z) (lucky : Table V → (z : Z) → V z → Prop)
namespace Luck
variable (Λ : Luck V D) (ν : (z : Z) → PMF (V z))
def game : Game V D :=
  { Λ with cell := fun z => Λ.also z ++ [z], Won := fun T => ∃ z v, T z = some v ∧ Λ.lucky T z v }
structure Ok (ε γ : ℝ) (k : ℕ) : Prop where
  spread : ∀ z d, chance (ν z) (Λ.head z · = some d) ≤ γ
  few : ∀ z, (Λ.names z).card ≤ k
  side : ∀ z, ∀ x ∈ Λ.also z, Λ.Loose x ∧ Λ.also x = [] ∧ ∀ T v, ¬ Λ.lucky T x v
  steady : ∀ T T' z v, Λ.game.Ready T → (∀ x ∈ Λ.also z, T x ≠ none) → Λ.Quiet (Λ.names z) T T' →
    Λ.lucky T' z v → Λ.lucky T z v
  rare : ∀ T z, Λ.game.Ready T → ¬ Λ.Clash T → ¬ Λ.game.Won T → (∀ x ∈ Λ.also z, T x ≠ none) → T z = none →
    chance (ν z) (Λ.lucky T z) ≤ ε
end Luck
def Single : Prop := ∀ (Z D : Type) (V : Z → Type) (Λ : Luck V D) ν ε γ k, 0 ≤ ε → Λ.Ok ν ε γ k → Λ.game.Ok ν ε γ k 1

/-! ## Proof systems -/
variable {S W P K : Type} {rel : S → W → Prop} (N : System rel V P K) (Γ : Game V D)
/-- The log lies in the table, and holds each entry that only its own call reveals. -/
def Game.Logs (L : Log V) (T : Table V) : Prop :=
  Grows (table L) T ∧ ∀ z, (∀ x, z ∈ Γ.cell x → x = z) → table L z = T z
/-- On a table that is not won, an accepted proof is of a true statement. -/
def Game.Ends : Prop := ∀ s π T, Γ.Ready T → ¬ Γ.Clash T → ¬ Γ.Won T → look T (N.verify s π) = some true → ∃ w, rel s w
/-- On a table that is not won, an accepted proof gives a witness, for each log with this table, in any order. -/
def Game.Yields : Prop := ∀ s π T L, Γ.Ready T → ¬ Γ.Clash T → ¬ Γ.Won T → Γ.Logs L T →
  look (table L) (N.verify s π) = some true → ∃ w ∈ N.extract L s π, rel s w
/-- The simulator programs only points of its statement, which the check of no other statement reads. -/
def Apart : Prop := ∃ own : S → Z → Bool,
  (∀ s u, Leaves (fun r => ∀ z, N.set r.2 z = N.set u z ∨ own s z) (N.simulate s u)) ∧
  ∀ s s' π, ¬ N.same s s' → Law.Calls (own s) (N.verify s' π) 0
def Systems : Prop := ∀ (S W Z P K D : Type) (V : Z → Type) (rel : S → W → Prop) (N : System rel V P K) (Γ : Game V D)
  ν ε γ k c t np nv ns, Γ.Ok ν ε γ k c → 0 ≤ ε → 0 ≤ γ → N.Lawful t np nv ns →
  let e := fun q n m => if n = 0 ∨ Apart N then bound ε γ k c (q + n * ns + m * nv) else 1
  (Γ.Ends N → N.Sound ν (fun q => bound ε γ k c (q + nv)) ∧ N.SimSound ν e) ∧ (Γ.Yields N → N.Extracts ν e)

/-! ## Fresh cells -/
/-- A cell of new points has independent uniform answers. -/
def Fresh : Prop := ∀ (Z I : Type) (V : Z → Type) [Fintype I] (ν : (z : Z) → PMF (V z)) (e : I → Z) (l : List Z)
  (T : Table V) [∀ i, Fintype (V (e i))] [∀ i, Nonempty (V (e i))], Injective e → (∀ i, ν (e i) = unif _) →
  (∀ z, z ∈ l ↔ ∃ i, e i = z) → (∀ i, T (e i) = none) →
  (reveal ν l T).map (fun T' i => T' (e i)) = (unif ((i : I) → V (e i))).map (fun g i => some (g i)) ∧
  ∀ T' ∈ (reveal ν l T).support, ∀ z ∉ l, T' z = T z

/-! ## A chain of digests -/
/-- The first state hashes the statement, and each later one the digest of the last state and a message. A state gives
a digest, and a challenge if it is valid, by one test for all rounds. A counter for grinding is a part of the message. -/
structure Chain (S M C Y D : Type) where
  (digest : Y → D) (pick : Y → Option C) (doomed : S → List (M × C) → Prop)
namespace Chain
variable {M C Y : Type} (X : Chain S M C Y D)
/-- The transcript that the messages give from the digest d on, the newest move first. -/
def walk : D → List (M × C) → List M → Prog (S ⊕ D × M) (fun _ => Y) (Option (List (M × C)))
  | _, t, [] => pure (some t)
  | d, t, m :: l => do
    let y ← call (Sum.inr (d, m))
    (X.pick y).elim (pure none) fun c => walk (X.digest y) ((m, c) :: t) l
/-- The player names a statement with a doomed start, and messages that lead out of the doomed set. -/
def escapes (B : World RG (fun _ : S ⊕ D × M => Y) (S × List M)) : World RG (fun _ : S ⊕ D × M => Y) Prop := do
  let x ← B
  let t ← own (call (Sum.inl x.1) >>= fun y => X.walk (X.digest y) [] x.2)
  pure (X.doomed x.1 [] ∧ ∃ t' ∈ t, ¬ X.doomed x.1 t')
end Chain
def Chained : Prop := ∀ (G S M C Y D : Type) (RG : G → Type) (X : Chain S M C Y D) (ν : PMF Y) (E : Env G RG) B
  (ε γ : ℝ) (q n : ℕ), 0 ≤ ε → 0 ≤ γ → (∀ d, chance ν (X.digest · = d) ≤ γ) →
  (∀ s t m, X.doomed s t → chance ν (fun y => ∃ c ∈ X.pick y, ¬ X.doomed s ((m, c) :: t)) ≤ ε) →
  Law.Calls Sum.isRight B q → Leaves (·.2.length ≤ n) B → (rom E fun _ => ν).Pr (X.escapes B) ≤ bound ε γ 1 1 (q + n + 1)
/-- Grinding: for an answer with an independent part that must pass a test, the chance of a valid bad challenge is the product. -/
def Grinding : Prop := ∀ (A C : Type) (μ : PMF A) (κ : PMF C) (ok : A → Prop) (bad : C → Prop),
  chance (μ.bind fun a => κ.map (a, ·)) (fun y => ok y.1 ∧ bad y.2) = chance μ ok * chance κ bad
def Claim : Prop := Lucky ∧ Single ∧ Systems ∧ Fresh ∧ Chained ∧ Grinding
end Vrf.Rounds
