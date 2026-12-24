import Vrf.Qrom.Statement.Played
import Vrf.Core.Statement.Laws
/-! # One hash on strings in place of typed tables

A model calls its oracles at typed *points* Q, such as the matrix for a seed, and a *table* gives each point its answer. Code calls
one hash on *strings* S, such as inputs of SHAKE256. A bridge reads each point from strings, and answers each string from points
and private oracles. If both ways give one law, an attacker on strings is an attacker on the model. This is indifferentiability
with a named simulator (Maurer, Renner and Holenstein, 2004). Each game here runs one attacker once, so the simulator may keep a state. -/
noncomputable section
namespace VrfRefine.Raw
open Classical Common Quantum Vrf.Core
variable {S Q C I J α β : Type} {B : S → Type} {R : Q → Type} {RC : C → Type}

/-- Honest code gets the answer at a point by `read`. A reduction answers a call at a string by `back`, from points, private
random oracles Z and a state. -/
structure Bridge (B : S → Type) (R : Q → Type) where
  (σ Z : Type) (V : Z → Type) (ζ : (z : Z) → PMF (V z)) (start : σ)
  read : (x : Q) → Prog S B (R x)
  back : (s : S) → σ → Prog (Q ⊕ Z) (Two R V) (B s × σ)
namespace Bridge
variable (b : Bridge B R)
/-- **The reduction,** for an attacker that calls strings alone. -/
def layer : Layer I B α I R α := ⟨b.σ, b.Z, b.V, b.ζ, fun i => pure (i, b.start), b.back, fun a _ => pure a⟩
/-- The bridge beside further calls, such as requests or a cipher, which pass unchanged. -/
def beside (RC : C → Type) : Bridge (Two B RC) (Two R RC) where
  σ := b.σ; Z := b.Z; V := b.V; ζ := b.ζ; start := b.start
  read | .inl x => left (b.read x) | .inr c => call (R := Two B RC) (.inr c)
  back | .inl s, t => (b.back s t).via fun
          | .inl x => call (R := Two (Two R RC) b.V) (.inl (.inl x)) | .inr z => call (R := Two (Two R RC) b.V) (.inr z)
       | .inr c, t => (·, t) <$> call (R := Two (Two R RC) b.V) (.inl (.inr c))
/-- The reduction for an attacker that also makes requests. -/
abbrev turn (A : I → Prog (S ⊕ C) (Two B RC) α) : I → Prog (Q ⊕ C) (Two R RC) α := (b.beside RC).layer.run A

/-- A program on strings and points, where strings are the oracle. -/
def real (p : Prog (S ⊕ Q) (Two B R) α) : Prog S B α := p.via fun | .inl s => call s | .inr x => b.read x
/-- The same program, where points are the oracle. -/
def ideal (p : Prog (S ⊕ Q) (Two B R) α) : Prog Q R α := aside b.ζ (Prod.fst <$> p.serve (fun
  | .inl s, t => b.back s t | .inr x, t => (·, t) <$> call (R := Two R b.V) (.inl x)) b.start)
variable (E : Env S B) (F : Env Q R)
/-- No program tells the two apart. -/
def Exact : Prop := ∀ (α : Type) (p : Prog (S ⊕ Q) (Two B R) α), E.law (b.real p) = F.law (b.ideal p)
/-- No program with n marked calls tells them apart by more than ε. -/
def Within (m : S ⊕ Q → Bool) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ p : Prog (S ⊕ Q) (Two B R) Prop, Law.Calls m p n → |E.Pr (b.real p) - F.Pr (b.ideal p)| ≤ ε
/-- An answer costs at most k calls of points and l calls in all, with no draw and no change of state. So it can be computed in
superposition. -/
def Still (k l : ℕ) : Prop := ∀ s t, ∃ f, Vrf.Qrom.Reads Vrf.Qrom.all Sum.isLeft f k ∧ Law.Plain (fun _ => true) f l ∧ b.back s t = (·, t) <$> f
/-- A call at s costs at most k calls of points that m marks, and none if m' does not mark s. -/
def Costs (m' : S → Bool) (m : Q → Bool) (k : ℕ) : Prop := ∀ s t, Law.Calls (onBelow m) (b.back s t) (if m' s then k else 0)
end Bridge
/-- Fixed tables: points have the answers g, and strings the answers G. -/
def frozen (G : (s : S) → B s) (g : (x : Q) → R x) : Bridge B R :=
  ⟨Unit, Empty, fun _ => Unit, nofun, (), fun x => pure (g x), fun s t => pure (G s, t)⟩

/-! ## Games and parties whose calls are answered by h -/
variable (h : (x : Q) → Prog S B (R x))
/-- The game's code hands each oracle call of the attacker on. -/
def Passes (c : Code I (Two R RC) α J R β) : Prop := ∀ x s, c.host (.inl x) s = (·, s) <$> call x
/-- The game on strings: the attacker calls them, and the code's own calls are answered by h. -/
def through (c : Code I (Two R RC) α J R β) : Code I (Two B RC) α J B β :=
  ⟨c.σ, fun j => (c.first j).via h, fun | .inl s, t => (·, t) <$> call s | .inr m, t => (c.host (.inr m) t).via h,
    fun a t => (c.last a t).via h⟩
/-- The game as one program: the attacker calls strings, and the code calls points. -/
def joint (B : S → Type) (c : Code I (Two R RC) α J R β) : Code I (Two B RC) α J (Two B R) β :=
  ⟨c.σ, fun j => right (c.first j), fun
    | .inl s, t => (·, t) <$> call (R := Two B R) (.inl s) | .inr m, t => right (c.host (.inr m) t), fun a t => right (c.last a t)⟩
/-- Parties, true outputs and menus with the same change. -/
@[reducible] def system (T : System Q R) : System S B := { T with
  start := T.start.via h, output := fun k e s => (T.output k e s).via h, act := fun k a s => (T.act k a s).via h,
  peek := fun k p s => (T.peek k p s).via h }
@[reducible] def tag (T : Tag Q R) : Tag S B := { T with
  keygen := T.keygen.via h, eval := fun k s x => (T.eval k s x).via h, request := fun k => (T.request k).via h,
  reply := fun s r => (T.reply s r).via h, check := fun w r => (T.check w r).via h,
  prove := fun s l x a => (T.prove s l x a).via h, verify := fun v x p => (T.verify v x p).via h }
@[reducible] def ring (T : Ring Q R) : Ring S B := { T with
  keygen := T.keygen.via h, eval := fun s x => (T.eval s x).via h, prove := fun s l x m a => (T.prove s l x m a).via h,
  verify := fun l x m p => (T.verify l x m p).via h }
variable {h}
def truth {K X Y : Type} (plain : ∀ x, NoDraw (h x)) (T : Truth Q R K X Y) : Truth S B K X Y :=
  ⟨fun k x => (T.at' k x).via h, fun k x => Hop.noDraw_via (T.plain k x) plain⟩
def menu {V : Verifier Q R} {Y : Type} (plain : ∀ x, NoDraw (h x)) (M : V.Menu Y) : (V.via h).Menu Y :=
  ⟨fun k x => (M.at' k x).via h, fun k x => Hop.noDraw_via (M.plain k x) plain⟩

/-! ## Simulators -/
namespace Bridge
variable (b : Bridge B R) {Z D : Type} {V : Z → Type} {W : D → Type}
/-- A simulator's code, with its calls of points read from strings. -/
def lift (p : Prog (Q ⊕ Z) (Two R V) α) : Prog (S ⊕ Z ⊕ b.Z) (Two B (Two V b.V)) α := p.via fun
  | .inl x => left (b.read x) | .inr z => call (R := Two B (Two V b.V)) (.inr (.inl z))
/-- The same for code that also reads outputs. -/
def liftReads (p : Prog ((Q ⊕ Z) ⊕ D) (Two (Two R V) W) α) : Prog ((S ⊕ Z ⊕ b.Z) ⊕ D) (Two (Two B (Two V b.V)) W) α := p.via fun
  | .inl y => left (b.lift (call y)) | .inr e => call (R := Two (Two B (Two V b.V)) W) (.inr e)
/-- The laws of the private oracles of simulator and bridge. -/
def laws (ν : (z : Z) → PMF (V z)) : (z : Z ⊕ b.Z) → PMF (Two V b.V z) | .inl z => ν z | .inr z => b.ζ z
/-- An answer at a string, where `oracle` answers points and `own` the bridge's private oracles. -/
def answer {G τ : Type} {RG : G → Type} (oracle : (x : Q) → τ → Prog G RG (R x × τ)) (own : (z : b.Z) → Prog G RG (b.V z))
    (s : S) (u : τ × b.σ) : Prog G RG (B s × τ × b.σ) := (fun r => (r.1.1, r.2, r.1.2)) <$>
  (b.back s u.2).serve (fun | .inl x, t => oracle x t | .inr z, t => (·, t) <$> own z) u.1
/-- **The simulator on strings** runs the model's simulator behind the bridge. -/
def sim {T : System Q R} (M : T.Sim) : (system b.read T).Sim where
  τ := M.τ × b.σ; Z := M.Z ⊕ b.Z; V := Two M.V b.V; ν := b.laws M.ν
  start := (fun r => (r.1, r.2, b.start)) <$> b.liftReads M.start
  oracle := b.answer (fun x t => b.liftReads (M.oracle x t)) fun z => left (call (R := Two B (Two M.V b.V)) (.inr (.inr z)))
  defined e u := b.liftReads (M.defined e u.1)
  agrees a u := (fun r => (r.1, r.2, u.2)) <$> b.liftReads (M.agrees a u.1)
  act a y u := (fun r => (r.1, r.2, u.2)) <$> b.liftReads (M.act a y u.1)
  peek p u := b.liftReads (M.peek p u.1)
  keeps a u := by
    have via {α β : Type} {P : α → Prop} {P' : β → Prop} {p : T.Reads M.V α} (hp : Leaves P p) (f : α → β) (e : ∀ a, P a → P' (f a)) :
        Leaves P' (f <$> b.liftReads p) := by
      induction p with
      | ret a => exact e a hp
      | draw l k ih => exact fun c => ih c (hp c)
      | ask x k ih =>
        show Leaves P' (f <$> (_ >>= _)); rw [_root_.map_bind]
        exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (hp r)
    exact via (M.keeps a u.1) _ fun r hr => via hr _ fun _ e => e
/-- The same for a blind simulator of a ring. -/
def blind {T : Ring Q R} {n : ℕ} (M : T.Blind n) : (ring b.read T).Blind n where
  τ := M.τ × b.σ; Z := M.Z ⊕ b.Z; V := Two M.V b.V; ν := b.laws M.ν
  start := (fun r => (r.1, r.2, b.start)) <$> b.lift M.start
  oracle := b.answer (fun x t => b.lift (M.oracle x t)) fun z => call (R := Two B (Two M.V b.V)) (.inr (.inr z))
  prove l x m a y u := (fun r => (r.1, r.2, u.2)) <$> b.lift (M.prove l x m a y u.1)
end Bridge
end VrfRefine.Raw
