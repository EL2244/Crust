import Vrf.Nizk.Statement
import Vrf.Qrom.Statement.Hide
import Vrf.Math.Tape
/-! # Cells that are opened late

Tools for simulators against quantum queries. A desk answers queries from a table and from what it has written, and serves
requests by a kernel that reads the table. -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal

/-! ## The engine -/
section Engine
variable {Q K α : Type} {R : Q → Type} {C : K → Type}
abbrev Over {Z : Type} (V : Z → Type) := (z : Z) → Option (V z)
def fill (T : Over C) (c : Table C) : Table C := fun k => (T k).getD (c k)
/-- Oracle calls read all cells (early) or the state alone (late). Messages may open cells. -/
structure Game (R : Q → Type) (C : K → Type) where
  (τ : Type) (start : τ) (early : (x : Q) → τ → Table C → R x) (late : (x : Q) → τ → R x)
  (step : (x : Q) → τ → Prog K C (R x × τ)) (Inv : τ → Over C → Prop) (bad : τ → Prop)
variable (Γ : Game R C) (a o : Q → Bool) [Fintype K] (ν : (k : K) → PMF (C k))
def Game.first (p : Prog Q R α) : PMF (α × Γ.τ) := (pi ν).bind fun c =>
  lawWith (fun x t => if a x then .pure (Γ.early x t c, t) else fixed c (Γ.step x t)) p Γ.start
def Game.second (p : Prog Q R α) : PMF (α × Γ.τ × Over C) :=
  lawWith (fun x u => if a x then .pure (Γ.late x u.1, u) else
    (lawWith (Env.random ν).answer (Γ.step x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) p (Γ.start, fun _ => none)
structure Game.Ok (ε : ℝ) : Prop where
  start : Γ.Inv Γ.start fun _ => none
  keeps : ∀ x t T, ¬ a x → Γ.Inv t T → ∀ r ∈ (lawWith (Env.random ν).answer (Γ.step x t) T).support, Γ.Inv r.1.2 r.2
  stays : ∀ x t, ¬ a x → Γ.bad t → Leaves (fun r => Γ.bad r.2) (Γ.step x t)
  free : ∀ x t c, a x → ¬ o x → Γ.early x t c = Γ.late x t
  rare : ∀ x t T, a x → o x → Γ.Inv t T → ¬ Γ.bad t →
    mean (pi ν) (fun c => ind (Γ.early x t (fill T c) ≠ Γ.late x t)) ≤ .ofReal ε
end Engine
/-- Off bad states the two games differ by √(W ε), whatever the number of cells. -/
def Engine : Prop := ∀ (Q K α : Type) (R : Q → Type) (C : K → Type) [Fintype K] (Γ : Game R C) (a o : Q → Bool) ν
  (p : Prog Q R α) (out : α → Γ.τ → Prop) (j q d h : ℕ) (ε : ℝ), 0 ≤ ε → Γ.Ok a o ν ε → Counted a o j q d h p →
  |(mean (Γ.first a ν p) fun r => ind (out r.1 r.2 ∧ ¬ Γ.bad r.2)).toReal -
    (mean (Γ.second a ν p) fun r => ind (out r.1 r.2.1 ∧ ¬ Γ.bad r.2.1)).toReal| ≤ √(Core.work (j * q) d h * ε)

/-! ## Desks -/
variable {G Z St P K : Type} {RG : G → Type} {V : Z → Type}
/-- The reply to a request, the slot that it takes, what it writes, and a flag for a failure. -/
structure Out (V : Z → Type) (P K : Type) where (reply : Option P) (key : Option K) (writes : Over V) (flag : Prop)
abbrev Book (V : Z → Type) (St P K : Type) := List (St × Out V P K)
def view (l : Book V St P K) (g : Table V) : Table V := fun z => (l.findSome? (·.2.writes z)).getD (g z)
/-- A slot is taken twice, or a flag is set. -/
def Bad (l : Book V St P K) : Prop := ¬ (l.filterMap (·.2.key)).Nodup ∨ ∃ y ∈ l, y.2.flag
def desk (side : Table RG) (once : Prop) (g : Table V) (serve : St → PMF (Out V P K)) :
    (c : Ask G Z St Unit) → Book V St P K → PMF (c.Reply RG V P × Book V St P K)
  | .other x, l => .pure (side x, l)
  | .hash z, l => .pure (view l g z, l)
  | .prove s _, l => match l.find? fun y => decide (once ∧ y.1 = s) with
    | some y => .pure (y.2.reply, l)
    | none => (serve s).map fun r => (r.reply, (s, r) :: l)
/-- The result and the book, for a table of law τ. -/
def play {α : Type} (side : Table RG) (once : Prop) (τ : PMF (Table V)) (serve : Table V → St → PMF (Out V P K))
    (p : Asker RG V St Unit P α) : PMF (α × Book V St P K) := τ.bind fun g => lawWith (desk side once g (serve g)) p []
def won (μ : PMF (Prop × Book V St P K)) : ℝ := (mean μ fun r => ind r.1).toReal
def lost {α : Type} (μ : PMF (α × Book V St P K)) : ℝ := (mean μ fun r => ind (Bad r.2)).toReal
def Plays {α : Type} (j q d h : ℕ) (p : Asker RG V St Unit P α) : Prop :=
  Counted (fun c => !(c matches .prove ..)) (· matches .hash _) j q d h p

/-- With n requests, each of which spoils a good book of length i with chance η + i δ at most. -/
def Spoils : Prop := ∀ (G Z St P K α : Type) (RG : G → Type) (V : Z → Type) side once τ (serve : Table V → St → PMF (Out V P K))
  (p : Asker RG V St Unit P α) (n : ℕ) (η δ : ℝ), 0 ≤ η → 0 ≤ δ → Law.Calls (· matches .prove ..) p n →
  (∀ g s, mean (serve g s) (fun r => ind r.flag) ≤ .ofReal η) →
  (∀ g s (l : Book V St P K), (once → ∀ y ∈ l, y.1 ≠ s) → (∀ y ∈ l, y.2 ∈ (serve g y.1).support) →
    mean (serve g s) (fun r => ind (∃ k ∈ r.key, ∃ y ∈ l, k ∈ y.2.key)) ≤ l.length * .ofReal δ) →
  lost (play side once τ serve p) ≤ n * η + n ^ 2 / 2 * δ
/-- Kernels with one law on a set of tables give one game, and other tables cost their chance. -/
def Congr : Prop := ∀ (G Z St P K : Type) (RG : G → Type) (V : Z → Type) side once (τ : PMF (Table V))
  (serve serve' : Table V → St → PMF (Out V P K)) (p : Asker RG V St Unit P Prop) (good : Table V → Prop),
  (∀ g s, good g → serve g s = serve' g s) →
  |won (play side once τ serve p) - won (play side once τ serve' p)| ≤ (mean τ fun g => ind (¬ good g)).toReal

/-- Points belong to slots. A request picks a slot k with a note r, from points of no slot. On the left it draws coins x. On
the right it draws a cell w. With a further cell u, which is never shown, plant gives the coins and the table of the left. -/
structure Slots (V : Z → Type) (St P K : Type) where
  (N X W U : Type) (slot : Z → Option K) (pick : Table V → St → PMF (Option (K × N)))
  (coins : K → PMF X) (cell : K → PMF W) (rest : K → PMF U) (plant : K → W → U → Table V → X × Table V)
  (stuck : W → Prop) (left : K → N → St → X → Table V → PMF (Option P × Over V))
  (both : K → N → St → W → Table V → PMF (Option P × Over V × Over V))
namespace Slots
variable (Γ : Slots V St P K)
def Near (k : K) (g g' : Table V) : Prop := ∀ z, Γ.slot z = some k ∨ Γ.slot z = none → g z = g' z
def serveL (g : Table V) (s : St) : PMF (Out V P K) := (Γ.pick g s).bind fun y => y.elim (.pure ⟨none, none, fun _ => none, False⟩)
  fun y => (Γ.coins y.1).bind fun x => (Γ.left y.1 y.2 s x g).map fun r => ⟨r.1, some y.1, r.2, False⟩
def serveR (g : Table V) (s : St) : PMF (Out V P K) := (Γ.pick g s).bind fun y => y.elim (.pure ⟨none, none, fun _ => none, False⟩)
  fun y => (Γ.cell y.1).bind fun w => (Γ.both y.1 y.2 s w g).map fun r => ⟨r.1, some y.1, r.2.2, Γ.stuck w⟩
/-- The shares are asked on good tables alone. -/
structure Ok (τ : PMF (Table V)) (good : Table V → Prop) (ε : ℝ) : Prop where
  law : ∀ k, ((Γ.cell k).bind fun w => (Γ.rest k).bind fun u => τ.map (Γ.plant k w u)) = (Γ.coins k).bind fun x => τ.map (x, ·)
  pick : ∀ g g', (∀ z, Γ.slot z = none → g z = g' z) → Γ.pick g = Γ.pick g'
  reads : ∀ k w u g g', Γ.Near k g g' → (Γ.plant k w u g).1 = (Γ.plant k w u g').1 ∧ Γ.Near k (Γ.plant k w u g).2 (Γ.plant k w u g').2
  writes : ∀ k w u g z, Γ.slot z ≠ some k → (Γ.plant k w u g).2 z = g z
  near : ∀ k r s x g g', Γ.Near k g g' → Γ.left k r s x g = Γ.left k r s x g'
  agree : ∀ g s k r, some (k, r) ∈ (Γ.pick g s).support → ∀ w ∈ (Γ.cell k).support, ∀ u ∈ (Γ.rest k).support, ¬ Γ.stuck w →
    Γ.left k r s (Γ.plant k w u g).1 (Γ.plant k w u g).2 = (Γ.both k r s w g).map fun y => (y.1, y.2.1)
  own : ∀ k r s w g, ∀ y ∈ (Γ.both k r s w g).support, ∀ z, (Γ.slot z = none → y.2.1 z = y.2.2 z) ∧
    ∀ k', Γ.slot z = some k' → k' ≠ k → y.2.1 z = none ∧ y.2.2 z = none
  before : ∀ k g z, good g → Γ.slot z = some k →
    mean (Γ.cell k) (fun w => mean (Γ.rest k) fun u => ind ((Γ.plant k w u g).2 z ≠ g z)) ≤ .ofReal ε
  after : ∀ g s k r, some (k, r) ∈ (Γ.pick g s).support → ∀ w ∈ (Γ.cell k).support, ¬ Γ.stuck w → good g →
    ∀ y ∈ (Γ.both k r s w g).support, ∀ z, Γ.slot z = some k →
    mean (Γ.rest k) (fun u => ind ((y.2.1 z).getD ((Γ.plant k w u g).2 z) ≠ (y.2.2 z).getD (g z))) ≤ .ofReal ε
end Slots
/-- **Planting by slots.** -/
def Plants : Prop := ∀ (G Z St P K : Type) [Fintype K] (RG : G → Type) (V : Z → Type) side once τ good (Γ : Slots V St P K)
  (p : Asker RG V St Unit P Prop) (j q d h : ℕ) (ε : ℝ), 0 ≤ ε → Γ.Ok τ good ε → Plays j q d h p →
  |won (play side once τ Γ.serveL p) - won (play side once τ Γ.serveR p)| ≤
    √(Core.work (j * q) d h * ε) + lost (play side once τ Γ.serveR p) + (mean τ fun g => ind (¬ good g)).toReal

/-- The table with the points that S marks read from B. -/
def patch (S : Z → Prop) (B g : Table V) : Table V := fun z => if S z then B z else g z
/-- **Fresh prefixes.** A request draws a uniform y in D, and reads the points with the prefix y and points with no prefix. On
the right these points are new from then on. -/
def Prefixes : Prop := ∀ (G Z St P K D : Type) [Fintype Z] [Fintype D] [Nonempty D] (RG : G → Type) (V : Z → Type) side once
  (ν : (z : Z) → PMF (V z)) (pre : Z → Option D) (f : Table V → St → D → PMF (Out V P K)) (p : Asker RG V St Unit P Prop)
  (j q d h n : ℕ), Plays j q d h p → Law.Calls (· matches .prove ..) p n →
  (∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y) →
  (∀ g s y, ∀ r ∈ (f g s y).support, ∀ z y', pre z = some y' → y' ≠ y → r.writes z = none) →
  |won (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p) -
    won (play side once (pi ν) (fun g s => (unif D).bind fun y => (pi ν).bind fun B =>
      (f (patch (pre · = some y) B g) s y).map fun r =>
        { r with writes := fun z => (r.writes z).or (if pre z = some y then some (B z) else none) }) p)| ≤
    √(Core.work (j * q) d h * (n / Fintype.card D)) + n ^ 2 / 2 / Fintype.card D
/-- **Coins under a key.** The points kp κ s hold the coins, and nothing else reads them. -/
def Keyed : Prop := ∀ (G Z St P K U Key X : Type) [Fintype Z] [Fintype U] [Fintype Key] [Nonempty Key] (RG : G → Type)
  (V : Z → Type) side (ν : (z : Z) → PMF (V z)) (ξ : PMF X) (kp : Key → St → Z) (read : (κ : Key) → (s : St) → V (kp κ s) → X)
  (owner : St → U) (f : Table V → St → X → PMF (Out V P K)) (p : Asker RG V St Unit P Prop) (j q d h : ℕ),
  Plays j q d h p → (∀ κ s κ' s', kp κ s = kp κ' s' → κ = κ' ∧ s = s') → (∀ κ s, (ν (kp κ s)).map (read κ s) = ξ) →
  (∀ g g' s x, (∀ z, (∀ κ s, z ≠ kp κ s) → g z = g' z) → f g s x = f g' s x) →
  |won ((unif (U → Key)).bind fun κ => play side True (pi ν) (fun g s => f g s (read _ s (g (kp (κ (owner s)) s)))) p) -
    won (play side True (pi ν) (fun g s => ξ.bind (f g s)) p)| ≤ √(Core.work (j * q) d h * (1 / Fintype.card Key))

/-! ## Renaming -/
/-- New values at points that the rest of the table names leave the law as it was. -/
def Overwrite : Prop := ∀ (Z I : Type) [Fintype Z] [Fintype I] (V : Z → Type) (ν : (z : Z) → PMF (V z)) (S : Z → Prop)
  (pos : Table V → I → Z), (∀ g, Injective (pos g)) → (∀ g i, S (pos g i)) → (∀ g g', (∀ z, ¬ S z → g z = g' z) → pos g = pos g') →
  ((pi ν).bind fun g => (pi fun i => ν (pos g i)).map fun y z =>
    if e : ∃ i, pos g i = z then e.choose_spec ▸ y e.choose else g z) = pi ν
/-- Two hosts that agree through a map of states until a bad state, which stays bad. -/
def Until : Prop := ∀ (Q α σ σ' : Type) (R : Q → Type) (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → σ' → PMF (R x × σ'))
  (f : σ' → σ) (Inv bad : σ' → Prop) (p : Prog Q R α) (φ : α × σ → ℝ≥0∞) s, Inv s →
  (∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2 ∧ (bad s → bad r.2)) →
  (∀ x s, Inv s → ¬ bad s → (h' x s).map (Prod.map id f) = h x (f s)) → (∀ r, φ r ≤ 1) →
  mean (lawWith h' p s) (fun r => φ (r.1, f r.2) * ind (¬ bad r.2)) ≤ mean (lawWith h p (f s)) φ ∧
  mean (lawWith h p (f s)) φ ≤ mean (lawWith h' p s) (fun r => φ (r.1, f r.2) * ind (¬ bad r.2)) + mean (lawWith h' p s) fun r => ind (bad r.2)
end Vrf.Late
