import Vrf.Core.Statement.Work
/-! # Privacy of pointers and snapshots (section 4)

A name `x` includes its generation, so both hashes take it. The hashes are random oracles. The first label of `x` is its position
`pos x` in the snapshot if it has one, and else its VRF value, here a random function that only the server calls. The attacker picks
the commitments, and sees each label and record as it is made. The trees are functions of these. -/
noncomputable section
namespace Vrf.Transparency.Salted
open Classical Common Function
variable {X Salt C Y D : Type}

/-- The points of the record hash and of the pointer hash. -/
abbrev Point (X Salt C : Type) := Salt × X × ℕ × C ⊕ Salt × X × ℕ
abbrev Hashes (X Salt C Y D : Type) : Point X Salt C → Type := Two (fun _ => D) fun _ => Y
/-- These, and the first labels. Records have the law `ρ`, and labels outside the snapshot the law `μ`. -/
abbrev Oracles (X Salt C Y D : Type) : Point X Salt C ⊕ X → Type := Two (Hashes X Salt C Y D) fun _ => Y
def laws (pos : X → Option Y) (ρ : PMF D) (μ : PMF Y) : (z : Point X Salt C ⊕ X) → PMF (Oracles X Salt C Y D z)
  | .inl (.inl _) => ρ | .inl (.inr _) => μ | .inr x => (pos x).elim μ .pure
/-- The attacker's calls. `U` is what an update names. -/
inductive Call (X Salt C U : Type) | hash (z : Point X Salt C) | put (u : U) | lookup (x : X)
/-- An update shows a label and a record. A lookup shows the first label, and the salts and commitments from version 0 on. -/
abbrev Reply (Y D : Type) {U : Type} (f : Type → Type) : Call X Salt C U → Type
  | .hash z => Hashes X Salt C Y D z | .put _ => f (Y × D) | .lookup _ => f (Y × List (Salt × C))
abbrev Player (X Salt C Y D : Type) := Prog (Call X Salt C (X × C)) (Reply Y D id) Prop

/-- The label of version `l.length`, after the versions `l`, for any way `ask` to call the oracles. -/
def label {G : Type} {A : G → Type} (ask : (z : _) → Prog G A (Oracles X Salt C Y D z)) (x : X) (l : List (Salt × C)) : Prog G A Y :=
  l.getLast?.elim (ask (.inr x)) fun a => ask (.inl (.inr (a.1, x, l.length - 1)))
variable [Fintype Salt] [Nonempty Salt]
/-- **The server** keeps the salts and commitments of each name. -/
def server : (c : Call X Salt C (X × C)) → (X → List (Salt × C)) →
    Prog _ (Oracles X Salt C Y D) (Reply Y D id c × (X → List (Salt × C)))
  | .hash z, s => (·, s) <$> call (Sum.inl z)
  | .put (x, c), s => do
    let y ← label call x (s x); let a ← sample (unif Salt); let d : D ← call (Sum.inl (Sum.inl (a, x, (s x).length, c)))
    pure ((y, d), update s x (s x ++ [(a, c)]))
  | .lookup x, s => (fun y => ((y, s x), s)) <$> label call x []
variable (pos : X → Option Y) (ρ : PMF D) (μ : PMF Y)
def real (A : Player X Salt C Y D) : ℝ := (Env.random (laws pos ρ μ)).Pr (Prod.fst <$> A.serve server fun _ => [])

/-! ## The simulator -/
/-- What the simulator hears: a hash, an update with the name only if it is `told`, or a lookup with the commitments, labels and
records of the name's updates since its last lookup. -/
inductive Leak (X Salt C Y D : Type) | hash (z : Point X Salt C) | put (told : Option X) | lookup (x : X) (news : List (C × Y × D))
abbrev Leak.Reply : Leak X Salt C Y D → Type
  | .hash z => Hashes X Salt C Y D z | .put _ => Y × D | .lookup .. => Y × List (Salt × C)
/-- The directory between the attacker and the simulator. It holds the names whose next label is known, at first those of the
snapshot, and the updates that no lookup has opened. -/
def leaks : (c : Call X Salt C (X × C)) → Set X × List (X × C × Y × D) →
    Prog _ (Leak.Reply (X := X) (Salt := Salt) (C := C) (Y := Y) (D := D)) (Reply Y D id c × Set X × List (X × C × Y × D))
  | .hash z, t => (·, t) <$> call (Leak.hash z)
  | .put (x, c), t => (fun r : Y × D => (r, t.1 \ {x}, t.2 ++ [(x, c, r)])) <$> call (Leak.put (if x ∈ t.1 then some x else none))
  | .lookup x, t => (·, insert x t.1, t.2.filter (·.1 ≠ x)) <$> call (Leak.lookup x ((t.2.filter (·.1 = x)).map (·.2)))
/-- The value that opened records force on a point. -/
def forced (o : X → List (Salt × C × Y × D)) : (z : Point X Salt C ⊕ X) → Option (Oracles X Salt C Y D z)
  | .inl (.inl (a, x, i, c)) => (o x)[i]?.bind fun r => if r.1 = a ∧ r.2.1 = c then some r.2.2.2 else none
  | .inl (.inr (a, x, i)) => (o x)[i]?.bind fun r => if r.1 = a then (o x)[i + 1]?.map (·.2.2.1) else none
  | .inr x => (o x)[0]?.map (·.2.2.1)
/-- The programmed oracles: forced values, and else those below. -/
def programmed (o : X → List (Salt × C × Y × D)) (z : Point X Salt C ⊕ X) : Prog _ (Oracles X Salt C Y D) (Oracles X Salt C Y D z) :=
  (forced o z).elim (call z) pure
/-- **The simulator** makes each record, and each label of which it is not told, a random string. It draws the salts at a lookup. -/
def simulator : (c : Leak X Salt C Y D) → (X → List (Salt × C × Y × D)) →
    Prog _ (Oracles X Salt C Y D) (c.Reply × (X → List (Salt × C × Y × D)))
  | .hash z, o => (·, o) <$> programmed o (.inl z)
  | .put told, o => do
    let y ← told.elim (sample μ) fun x => label (programmed o) x ((o x).map fun r => (r.1, r.2.1))
    (fun d => ((y, d), o)) <$> sample ρ
  | .lookup x news, o => do
    let o := update o x (o x ++ (← news.mapM fun r => (·, r) <$> sample (unif Salt)))
    (fun y => ((y, (o x).map fun r => (r.1, r.2.1)), o)) <$> label (programmed o) x []
def ideal (A : Player X Salt C Y D) : ℝ := (Env.random (laws pos ρ μ)).Pr
  (Prod.fst <$> (Prod.fst <$> A.serve leaks ({x | pos x ≠ none}, [])).serve (simulator ρ μ) fun _ => [])
/-- **Simulation.** Against `q` calls of the hashes the simulator errs by at most `q` over the number of salts. -/
def Simulated : Prop := ∀ (X Salt C Y D : Type) [Fintype Salt] [Nonempty Salt] (pos : X → Option Y) (ρ : PMF D) (μ : PMF Y)
  (A : Player X Salt C Y D) (q : ℕ), Law.Calls (· matches .hash _) A q →
  |real pos ρ μ A - ideal pos ρ μ A| ≤ q / Fintype.card Salt

/-! ## Two sequences of updates -/
abbrev Chooser (X Salt C Y D : Type) := Prog (Call X Salt C ((X × C) × X × C)) (Reply Y D Option) Prop
omit [Fintype Salt] [Nonempty Salt] in
/-- The bit `b` picks one of two updates. If they differ, their names are barred from lookups. Two different names are refused if
the next label of either is known. The state holds the known and the barred names, and does not depend on the bit. -/
def picks (b : Bool) : (c : Call X Salt C ((X × C) × X × C)) → Set X × Set X →
    Prog (Call X Salt C (X × C)) (Reply Y D id) (Reply Y D Option c × Set X × Set X)
  | .hash z, t => (·, t) <$> call (Call.hash z)
  | .put (u, u'), t => if u.1 ≠ u'.1 ∧ (u.1 ∈ t.1 ∨ u'.1 ∈ t.1) then pure (none, t) else
      (fun r => (some r, t.1 \ {u.1}, if u = u' then t.2 else t.2 ∪ {u.1, u'.1})) <$> call (Call.put (if b then u' else u))
  | .lookup x, t => if x ∈ t.2 then pure (none, t) else (fun r => (some r, insert x t.1, t.2)) <$> call (Call.lookup x)
def game (b : Bool) (A : Chooser X Salt C Y D) : ℝ :=
  real pos ρ μ (Prod.fst <$> A.serve (picks b) ({x | pos x ≠ none}, ∅) : Prog ..)
/-- **Privacy of pointers.** The advantage is at most `2q` over the number of salts, which is `q/2^127` for salts of 16 bytes. -/
def Privacy : Prop :=
  (∀ (X Salt C Y D : Type) [Fintype Salt] [Nonempty Salt] (pos : X → Option Y) (ρ : PMF D) (μ : PMF Y)
    (A : Chooser X Salt C Y D) (q : ℕ), Law.Calls (· matches .hash _) A q →
    |game pos ρ μ false A - game pos ρ μ true A| ≤ 2 * q / Fintype.card Salt) ∧
  ∀ q : ℕ, (2 * q / Fintype.card (Fin 16 → Fin 256) : ℝ) = q / 2 ^ 127
end Vrf.Transparency.Salted
