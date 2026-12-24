import Vrf.Hash.Delay.Statement
import Vrf.Core.Statement.System
/-! # The simulator of a system whose secrets form a family

The honest parties of S draw secrets and then act with no further draw. Each output is a tip. A layout says which values each
history of acts shows, and gives the public data, the state and the answers as functions of the values. Its simulator draws
all values itself, and needs the table of outputs only where the values inside a point are known. -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X ι Y : Type} (S : System X fun _ => Y)

/-- The history is the list of acts, newest first, each with the bit that says whether it was carried out. -/
structure Layout (ι : Type) where
  (F : Family X ι S.Entry Y) (out : Y ≃ S.Out) (pub : (ι → Y) → S.Pub) (state : (ι → Y) → List (S.Act × Bool) → S.σ)
  (shown : List (S.Act × Bool) → Set ι) (defined : List (S.Act × Bool) → S.Entry → Bool)
  (agrees : List (S.Act × Bool) → S.Act → Bool) (ans : List (S.Act × Bool) → (a : S.Act) → (ι → Y) → S.Ans a)
  keeps : ∀ l a v, S.done a (ans l a v) = agrees l a
  blind : IsEmpty S.Peek
variable {S} (Λ : Layout S ι) [Fintype ι] [Fintype Y] [Nonempty Y]
/-- The layout describes the code of S under each fixed hash g, shows only what it lists, and opens a tip only with its entry. -/
structure Layout.Fits : Prop where
  start : ∀ g (sol : (ι → Y) → ι → Y), (∀ s, Λ.F.Solves g s (sol s)) →
    fixed g S.start = (unif (ι → Y)).map fun s => (Λ.pub (sol s), Λ.state (sol s) [])
  output : ∀ g s v l e, Λ.F.Solves g s v → fixed g (S.output (Λ.pub v) e (Λ.state v l)) =
    .pure (if Λ.defined l e then some (Λ.out (g (Λ.F.point (.inr e) v))) else none)
  act : ∀ g s v l a, Λ.F.Solves g s v →
    fixed g (S.act (Λ.pub v) a (Λ.state v l)) = .pure (Λ.ans l a v, Λ.state v ((a, Λ.agrees l a) :: l))
  pub : ∀ v v', (∀ i, Λ.F.Known ∅ i → v i = v' i) → Λ.pub v = Λ.pub v'
  ans : ∀ l a v v', (∀ i, Λ.F.Known (Λ.shown ((a, Λ.agrees l a) :: l)) i → v i = v' i) → Λ.ans l a v = Λ.ans l a v'
  none : Λ.shown [] = ∅
  grows : ∀ l a, Λ.shown l ⊆ Λ.shown (a :: l)
  opens : ∀ l e, Λ.F.Open (Λ.shown l) (.inr e) → System.Opened l e
/-- **The simulator.** It keeps the values w and the history, and has a random oracle of its own on X. Only its calls are counted,
and not its search for the name of a point. -/
def Layout.sim : S.Sim where
  τ := (ι → Y) × List (S.Act × Bool)
  Z := X
  V _ := Y
  ν _ := unif Y
  start := (fun w => (Λ.pub w, w, [])) <$> sample (unif (ι → Y))
  oracle x t := (·, t) <$> (Λ.F.read t.1 (Λ.shown t.2) x).via fun
    | .inl x => .ask (.inl (.inr x)) .ret
    | .inr e => .ask (.inr e) fun y => .ret (y.elim (Classical.arbitrary Y) Λ.out.symm)
  defined e t := pure (Λ.defined t.2 e)
  agrees a t := pure (Λ.agrees t.2 a, t)
  act a b t := pure (Λ.ans t.2 a t.1, t.1, (a, b) :: t.2)
  peek p := Λ.blind.elim p
  keeps a t := Λ.keeps t.2 a t.1
/-- The chances of a yes in the real game and in the ideal game of M are close. Outputs are uniform. -/
def Ideal (M : S.Sim) [Fintype S.Out] [Nonempty S.Out] (A : S.Player Prop) (x e : ℝ) : Prop :=
  let E := Env.random fun _ : X => unif Y
  Close (S.real E A) (E.Pr ((M.game fun _ => unif S.Out).run A ())) x e
/-- A quantum attacker with q queries in d layers and h classical ones plays A. A classical program is the case q = d = 0. -/
def Plays {I Q α : Type} {R : Q → Type} (o : Q → Bool) (q d h : ℕ) (A : I → Prog Q R α) : Prop :=
  ∃ B : Attacker I Q R α, B.Caps o 1 q d h ∧ ∀ i, Same (A i) (B.shadow i)
def PlaysAll : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool),
  (∀ (A : I → Prog Q R α) h, (∀ i, Law.Calls o (A i) h) → Plays o 0 0 h A) ∧
  ∀ (A : Attacker I Q R α) q d h, A.Caps o 1 q d h → Plays o q d h A.shadow
/-- The bound counts the attacker's oracle calls alone. Requests for outputs and acts are free. The ideal game answers an
oracle call from one value, with no draw and no trace. -/
def Simulated : Prop := ∀ (X ι Y : Type) (S : System X fun _ => Y) [Fintype ι] [Fintype Y] [Nonempty Y] [Fintype S.Out]
  [Nonempty S.Out] (Λ : Layout S ι) ε δ, Λ.F.Ok ε δ → Λ.Fits → Λ.sim.Still (fun _ => unif S.Out) 1 ∧
  ∀ (A : S.Player Prop) (q d h : ℕ), Plays Sum.isLeft q d h A → Ideal Λ.sim A (2 * √(q * d * δ)) (h * δ + ε)
/-- The same for an attacker whose yes counts only if the public data meet C, such as salts that differ. -/
def SimulatedOn : Prop := ∀ (X ι Y : Type) (S : System X fun _ => Y) [Fintype ι] [Fintype Y] [Nonempty Y] [Fintype S.Out]
  [Nonempty S.Out] (Λ : Layout S ι) ε δ₀ δ (C : S.Pub → Prop), Λ.F.Ok ε δ₀ → Λ.F.Hidden (fun v => C (Λ.pub v)) δ → Λ.Fits →
  ∀ (A : S.Player Prop) (q d h : ℕ), Plays Sum.isLeft q d h A →
    Ideal Λ.sim (fun k => (C k ∧ ·) <$> A k) (2 * √(q * d * δ)) (h * δ + ε)
end Vrf.Hash.Delay
