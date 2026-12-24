import Vrf.Qrom.Statement.Plant
import Quantum.Textbook.Statement
/-! # Hiding (designs/d-symmetric/proofs.md, section 2), and close samples -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
open scoped ENNReal
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type}

/-- Two games on one probability space: the tables V below, a first state, and a host for each game. The second game is
host false. At an oracle call `hit` says that the answers may differ, and at a message it is the classical event after
which the games may differ. -/
structure Games (R : Q → Type) (V : Z → Type) where
  (σ : Type) (start : Prog Z V σ) (host : Bool → (x : Q) → σ → Prog Z V (R x × σ)) (hit : σ → Q → Prog Z V Prop)
namespace Games
variable (G : Games R V) (E : Env Z V) (a o : Q → Bool)
/-- Oracle calls are answered from the state and the tables. The hosts agree off `hit`, and at oracle calls that do not count. -/
def Ok : Prop := (∀ b x s, a x → ∃ f, NoDraw f ∧ G.host b x s = (·, s) <$> f) ∧ (∀ s x, NoDraw (G.hit s x)) ∧
  ∀ g x s, (a x ∧ ¬ o x) ∨ fixed g (G.hit s x) = .pure False → fixed g (G.host true x s) = fixed g (G.host false x s)
/-- The chance that the last test passes in game b. -/
def chance (b : Bool) (p : Prog Q R α) (out : α → G.σ → Prog Z V Prop) : ℝ :=
  E.Pr do let r ← p.serve (G.host b) (← G.start); out r.1 r.2
/-- The second game, which also notes whether the event has come. -/
def watch (x : Q) (u : G.σ × Prop) : Prog Z V (R x × G.σ × Prop) := do
  let e ← if a x then pure False else G.hit u.1 x
  let r ← G.host false x u.1
  pure (r.1, r.2, u.2 ∨ e)
/-- The chance of the event in the second game. -/
def event (p : Prog Q R α) : ℝ := E.Pr do let r ← p.serve (G.watch a) (← G.start, False); pure r.2.2
/-- In the second game no program, of any size, names a point with different answers before the event with a chance above ε. -/
def Hidden (ε : ℝ) : Prop := ∀ P : Prog Q R Q, E.Pr (do
  let r ← P.serve (G.watch a) (← G.start, False); let e ← G.hit r.2.1 r.1; pure (a r.1 ∧ o r.1 ∧ ¬ r.2.2 ∧ e)) ≤ ε
end Games

/-- **The hiding lemma.** E is any mixture of tables, such as random oracles, a drawn cipher or nothing. Close gives the
additive form h ε + 2 sqrt(j q d ε) and both root forms, with the chance of the event added to h ε. -/
def Hide : Prop := ∀ (Q Z α : Type) (R : Q → Type) (V : Z → Type) (G : Games R V) (E : Env Z V) (p : Prog Q R α) out
  a o j q d h (ε : ℝ), 0 ≤ ε → Tabled E all → G.Ok a o → G.Hidden E a o ε → Counted a o j q d h p →
  Textbook.Close (G.chance E true p out) (G.chance E false p out) (2 * √(j * q * d * ε)) (h * ε + G.event E a p) ∧
    |G.chance E true p out - G.chance E false p out| ≤ √(Core.work (j * q) d h * ε) + G.event E a p
/-- An environment that holds its tables in its state is such a mixture. -/
def StillTabled : Prop := ∀ (Z : Type) (V : Z → Type) (E : Env Z V) a, Still a E.answer → Tabled E a

/-! ## Three ways to show that points are hidden -/
/-- A secret w is drawn at the start and the second game does not read it. Then the share of the w that hit one point
is what counts. -/
def Unread : Prop := ∀ (Q Z W σ : Type) (R : Q → Type) (V : Z → Type) (E : Env Z V) (ω : PMF W) (start : Prog Z V σ)
  (host : (x : Q) → σ → Prog Z V (R x × σ)) (host' : (x : Q) → W × σ → Prog Z V (R x × W × σ))
  (hit : W × σ → Q → Prog Z V Prop) (a o : Q → Bool) (ε : ℝ), 0 ≤ ε →
  Tabled E all → (∀ g s x, a x → o x → mean ω (fun w => fixed g (hit (w, s) x) True) ≤ .ofReal ε) →
  Games.Hidden ⟨W × σ, do pure (← sample ω, ← start),
    fun b x u => if b then host' x u else (fun r => (r.1, u.1, r.2)) <$> host x u.2, hit⟩ E a o ε
/-- The second game reads the draw w through `view w` alone. Given the view k, a point is hit with chance `share k` at most,
and ε is the mean share. -/
def Given : Prop := ∀ (Q Z W K σ : Type) (R : Q → Type) (V : Z → Type) (E : Env Z V) (ω : PMF W) (view : W → K)
  (start : K → Prog Z V σ) (host : K → (x : Q) → σ → Prog Z V (R x × σ))
  (host' : (x : Q) → W × σ → Prog Z V (R x × W × σ)) (hit : W × σ → Q → Prog Z V Prop) (a o : Q → Bool)
  (share : K → ℝ≥0∞) (ε : ℝ), 0 ≤ ε → Tabled E all → mean ω (fun w => share (view w)) ≤ .ofReal ε →
  (∀ k g s x, a x → o x → mean ω (fun w => ind (view w = k) * fixed g (hit (w, s) x) True) ≤
    share k * mean ω fun w => ind (view w = k)) →
  Games.Hidden ⟨W × σ, do let w ← sample ω; pure (w, ← start (view w)),
    fun b x u => if b then host' x u else (fun r => (r.1, u.1, r.2)) <$> host (view u.1) x u.2, hit⟩ E a o ε
/-- Secrets that are shown one by one. A point x names one cell of the random oracles below. The second game reads a
cell only as it shows it, a shown cell stays shown and hides nothing, and a share ε of a cell's values hits a point. So
ε bounds one point, however many cells there are. -/
def Cells : Prop := ∀ (Q Z : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (G : Games R V)
  (cell : Q → Z) (shown : G.σ → Z → Prop) (a o : Q → Bool) (ε : ℝ), 0 ≤ ε → (∀ s x, NoDraw (G.hit s x)) →
  Leaves (fun r => ∀ x, cell x ∈ r.2 → shown r.1 (cell x)) (logged G.start) →
  (∀ y s, Leaves (fun r => ∀ x, cell x ∈ r.2 ∨ shown s (cell x) → shown r.1.2 (cell x)) (logged (G.host false y s))) →
  (∀ g s x, a x → o x → shown s (cell x) → fixed g (G.hit s x) = .pure False) →
  (∀ g s x, a x → o x → mean (ν (cell x)) (fun v => fixed (update g (cell x) v) (G.hit s x) True) ≤ .ofReal ε) →
  G.Hidden (.random ν) a o ε

/-- The hiding lemma for two tables on one draw. The second table is a function of the view, and the event may read the draw. -/
def HideTables : Prop := ∀ (Z W K α : Type) (V : Z → Type) (ω : PMF W) (view : W → K) (tab : W → Table V) (tab' : K → Table V)
  (p : Prog Z V α) win o j q d h (ε : ℝ), 0 ≤ ε → Counted all o j q d h p → (∀ w z, ¬ o z → tab w z = tab' (view w) z) →
  (∀ k z, mean ω (fun w => ind (view w = k ∧ tab w z ≠ tab' k z)) ≤ .ofReal ε * mean ω fun w => ind (view w = k)) →
  let P := wins ω tab p win; let P' := wins ω (fun w => tab' (view w)) p win
  Textbook.Close P P' (2 * √(j * q * d * ε)) (h * ε) ∧ |P - P'| ≤ √(Core.work (j * q) d h * ε)

/-! ## Close samples -/
/-- Oracles with an independent sample at each point. If ν holds the share 1 - ε of ν' at each counted point, the
advantage is at most h ε + 2 sqrt(j q d ε), and so sqrt(W ε). If the laws are within statistical distance ε, it is at most
twice that. -/
def CloseSamples : Prop := ∀ (Z : Type) (V : Z → Type) (ν ν' : (z : Z) → PMF (V z)) (p : Prog Z V Prop) o j q d h (ε : ℝ),
  0 ≤ ε → Counted all o j q d h p → (∀ z, ¬ o z → ν z = ν' z) →
  let gap := |(Env.random ν).Pr p - (Env.random ν').Pr p|
  ((∀ z v, .ofReal (1 - ε) * ν' z v ≤ ν z v) →
    gap ≤ h * ε + 2 * √(j * q * d * ε) ∧ gap ≤ √(Core.work (j * q) d h * ε)) ∧
  ((∀ z, statDist (ν z) (ν' z) ≤ ε) →
    gap ≤ 2 * (h * ε + 2 * √(j * q * d * ε)) ∧ gap ≤ 2 * √(Core.work (j * q) d h * ε))
end Vrf.Qrom
