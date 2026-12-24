import Vrf.Core.Statement.Pins
/-! # Pins for all systems: measures, logs, each step of each game, and each goal at each state -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Vrf.Core.System

/-- Mass is the chance of a draw and spread bounds each point. Side by side, a call changes the state of its own side alone. -/
def Masses : Prop := (∀ (α : Type) (p : PMF α), (∀ T, mass p T = Env.closed.Pr ((· ∈ T) <$> sample p)) ∧
    ∀ ε, Spread p ε ↔ ∀ a, mass p {a} ≤ ε) ∧
  ∀ (Q Q' : Type) (R : Q → Type) (R' : Q' → Type) (E : Env Q R) (E' : Env Q' R'),
    (∀ (Ω α : Type) (ω : PMF Ω) g (p : Prog Q R α), (table ω g).law p = ω.bind fun w => fixed (g w) p) ∧ ∀ s s',
    (∀ x, (beside E E').answer (.inl x) (s, s') = (E.answer x s).bind fun r => .pure (r.1, r.2, s')) ∧
    ∀ x, (beside E E').answer (.inr x) (s, s') = (E'.answer x s').bind fun r => .pure (r.1, s, r.2)
/-- Acts, open entries and fresh entries by recursion on the history, and the marked calls. -/
def Logs : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) (l : S.Log) (h : List (S.Act × Bool)) (e : S.Entry),
  (acts ([] : S.Log) = [] ∧ (∀ a r, acts (⟨.act a, r⟩ :: l) = (a, S.done a r) :: acts l) ∧
    (∀ e r, acts (⟨.output e, r⟩ :: l) = acts l) ∧ ∀ p r, acts (⟨.peek p, r⟩ :: l) = acts l) ∧
  ((Opened [] e ↔ S.opens [] e) ∧ ∀ a, Opened (a :: h) e ↔ S.opens (a :: h) e ∨ Opened h e) ∧
  ((Fresh [] e ↔ ¬ S.opens [] e) ∧ (∀ e' r, Fresh (⟨.output e', r⟩ :: l) e ↔ e' ≠ e ∧ Fresh l e) ∧
    (∀ a r, Fresh (⟨.act a, r⟩ :: l) e ↔ ¬ S.opens ((a, S.done a r) :: acts l) e ∧ Fresh l e) ∧
    ∀ p r, Fresh (⟨.peek p, r⟩ :: l) e ↔ Fresh l e) ∧
  (∀ c, S.mark c ↔ c.isLeft ∨ ∃ p, c = .inr (.peek p)) ∧ ∀ c, S.markTest c ↔ c.isLeft ∨ ∃ p, c = .inr (.inl (.peek p))
/-- One start gives the player its public data and the parties their state. Outputs and acts are logged, and acts alone change
the state. -/
def RealSteps : Prop := ∀ (Q α : Type) (R : Q → Type) (S : System Q R),
  (∀ E (win : S.Goal α) A, S.chance E win A = E.Pr do let y ← S.start; let r ← (A y.1).serve S.host (y.1, y.2, []); win r.1 r.2) ∧
  (∀ E A, S.real E A = E.Pr do let y ← S.start; Prod.fst <$> (A y.1).serve S.bare.host y) ∧ ∀ k s l,
  (∀ e, S.host (.inr (.output e)) (k, s, l) = (do let y ← S.output k e s; pure (y, k, s, ⟨.output e, y⟩ :: l)) ∧
    S.bare.host (.inr (.output e)) (k, s) = do let y ← S.output k e s; pure (y, k, s)) ∧
  (∀ a, S.host (.inr (.act a)) (k, s, l) = (do let (r, s') ← S.act k a s; pure (r, k, s', ⟨.act a, r⟩ :: l)) ∧
    S.bare.host (.inr (.act a)) (k, s) = do let (r, s') ← S.act k a s; pure (r, k, s')) ∧
  ∀ p, S.host (.inr (.peek p)) (k, s, l) = (do let r ← S.peek k p s; pure (r, k, s, l)) ∧
    S.bare.host (.inr (.peek p)) (k, s) = do let r ← S.peek k p s; pure (r, k, s)
/-- At each state where the outputs are given by a table, prediction and prediction in time hold exactly under their stated conditions. -/
def Guesses : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) k s (o : S.Entry → Option S.Out), (∀ e, S.output k e s = pure (o e)) →
  (∀ n g l, S.predicts n g (k, s, l) = pure (∃ i < n, ∃ e y, g[i]? = some (e, y) ∧ o e = some y ∧ Fresh l e)) ∧
  ∀ l, S.foretells () (k, s, l) = pure (∃ e y l', ⟨.act (.inr (e, y)), ()⟩ :: l' <:+ l ∧ o e = some y ∧ Fresh l' e)
/-- Requests pass to the real game. Each challenge is noted, and in the drawn world each entry has its own draw from its own law. -/
def TestSteps : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) μ,
  (∀ b A, (S.test μ b).run A () = do
    let y ← S.start; let (a, s, C, _) ← (A y.1).serve (S.tested μ b) ((y.1, y.2, []), ∅, fun _ => none)
    pure (a ∧ C ⊆ {e | Fresh s.2.2 e})) ∧
  (∀ E A, S.pseudorandom E μ A + E.Pr ((S.test μ false).run A ()) = E.Pr ((S.test μ true).run A ())) ∧ ∀ s C d,
  (∀ b c, S.tested μ b (.inr (.inl c)) (s, C, d) = do let (r, s') ← S.host (.inr c) s; pure (r, s', C, d)) ∧ ∀ e,
  S.tested μ true (.inr (.inr e)) (s, C, d) = (do let y ← S.output s.1 e s.2.1; pure (y, s, insert e C, d)) ∧
  S.tested μ false (.inr (.inr e)) (s, C, d) = do
    match ← S.output s.1 e s.2.1, d e with
    | none, _ => pure (none, s, insert e C, d)
    | some _, some u => pure (some u, s, insert e C, d)
    | some _, none => do let u ← sample (μ e); pure (some u, s, insert e C, fun e' => if e' = e then some u else d e')
/-- A simulator's code reads the table at open entries alone. It starts with no act, decides on an act before the act opens anything, and
its word and state are kept. The table has the law `μ`, and δ has no sign. -/
def IdealSteps : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) (M : S.Sim) μ, let G := M.game μ
  (∀ (α : Type) l g (p : S.Reads M.V α), fixed g (M.under l p) = fixed (fun
    | .inl (.inl x) => g (.inl x) | .inl (.inr z) => g (.inr (.inl z))
    | .inr e => if Opened l e then some (g (.inr (.inr e))) else none) p) ∧
  ((∀ z, G.ν (.inl z) = M.ν z) ∧ ∀ e, G.ν (.inr e) = μ e) ∧
  (∀ A, G.run A () = aside G.ν do let y ← M.under [] M.start; Prod.fst <$> (A y.1).serve G.host (y.2, [])) ∧
  (∀ t l, (∀ x, G.host (.inl x) (t, l) = do let (r, t') ← M.under l (M.oracle x t); pure (r, t', l)) ∧
    (∀ e, G.host (.inr (.output e)) (t, l) = do
      match ← M.under l (M.defined e t) with
      | true => do let y ← right (right (call e)); pure (some y, t, l)
      | false => pure (none, t, l)) ∧
    (∀ a, G.host (.inr (.act a)) (t, l) = do
      let (b, t') ← M.under l (M.agrees a t); let (r, t'') ← M.under ((a, b) :: l) (M.act a b t'); pure (r, t'', (a, b) :: l)) ∧
    ∀ p, G.host (.inr (.peek p)) (t, l) = do let r ← M.under l (M.peek p t); pure (r, t, l)) ∧
  (∀ E A, let x := S.real E A; let y := E.Pr (G.run A ()); M.delta E μ A = max x y - min x y) ∧
  ∀ k, M.Still μ k ↔ ∀ c s, c.isLeft ∨ (∃ p, c = .inr (.peek p)) → ∃ f, Law.Plain (fun _ => true) f k ∧ G.host c s = (·, s) <$> f
/-- A simulator's word is the truth about its answer, and any code with a true word is a simulator. -/
def Word : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) (M : S.Sim),
  let true' (agrees : S.Act → M.τ → S.Reads M.V (Bool × M.τ)) (act : (a : S.Act) → Bool → M.τ → S.Reads M.V (S.Ans a × M.τ)) :=
    ∀ a t, Leaves (fun b => Leaves (fun r => S.done a r.1 ↔ b.1) (act a b.1 b.2)) (agrees a t)
  true' M.agrees M.act ∧ ∀ agrees act, (h : true' agrees act) → ∃ h', ({ M with agrees, act, keeps := h' } : S.Sim).act = act
/-- The outer hash at all programs, and what the derived systems keep of a system. -/
def Derived : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R),
  (∀ V (g : (z : Q ⊕ J × V) → Two R (fun _ => Y) z) j v, let f x := g (.inl x); fixed g (outer Y j v) = (fixed f v).bind fun
    | none => .pure none | some v => (fixed f j).map fun j => some (g (.inr (j, v)))) ∧
  (∀ (cell : En → S.Entry) (name : S.Pub → En → Prog Q R J), let H := S.hashed Y cell name
    H.start = left S.start ∧ H.done = S.done ∧ (∀ l e, H.opens l e ↔ S.opens l (cell e)) ∧ ∀ k s,
      (∀ e, H.output k e s = outer Y (name k e) (S.output k (cell e) s)) ∧ (∀ a, H.act k a s = left (S.act k a s)) ∧
      ∀ p : S.Peek, H.peek k p s = left (S.peek k p s)) ∧
  (let C := S.checked; C.start = S.start ∧ C.output = S.output ∧ C.act = S.act ∧ C.done = S.done ∧ C.opens = S.opens ∧
    ∀ k e y s o, S.output k e s = pure o → C.peek k (e, y) s = pure (decide (o = some y))) ∧
  let G := S.guessing; G.start = S.start ∧ G.output = S.output ∧ G.peek = S.peek ∧
    (∀ k s, (∀ a, G.act k (.inl a) s = S.act k a s) ∧ ∀ g, G.act k (.inr g) s = pure ((), s)) ∧ (∀ a r, G.done (.inl a) r = S.done a r) ∧
    ∀ (l : List (S.Act × Bool)) l', l'.filter (·.1.isLeft) = l.map (Prod.map .inl id) → G.opens l' = S.opens l
end Vrf.Core.Pins
