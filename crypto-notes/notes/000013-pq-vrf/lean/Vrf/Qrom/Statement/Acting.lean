import Vrf.Qrom.Statement.Wrappers
import Vrf.Qrom.Statement.TreePins
/-! # Adv_chk as Core's game, and pins of the reductions of the normal form around attackers that make calls -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right

/-- A predictor with checks and gap tests, played against Core's system with checks. A gap test runs defined. A check that is not wide is
passed on at open entries alone. -/
def unprobed {Q : Type} {R : Q → Type} {S : System Q R} [IsEmpty S.Peek] (W : Valued S) (defined : S.Pub → S.Entry → Prog Q R Bool) :
    Code S.Pub (Two R (probed W true).Reply) (Option (S.Entry × S.Out)) S.Pub (Two R S.checked.Reply) (List (S.Entry × S.Out)) :=
  ⟨S.Pub × List (S.Act × Bool), fun k => pure (k, k, []), fun
    | .inl x, s => (·, s) <$> left (call x)
    | .inr (.output c), s => (·, s) <$> right (call (R := S.checked.Reply) (.output c))
    | .inr (.act a), s => (fun r => (r, s.1, (a, S.done a r) :: s.2)) <$> right (call (R := S.checked.Reply) (.act a))
    | .inr (.peek (.inl (.inl p))), _ => isEmptyElim p
    | .inr (.peek (.inl (.inr c))), s => (·, s) <$> left (defined s.1 c)
    | .inr (.peek (.inr g)), s => if g.1 ∨ System.Opened s.2 g.2.1 then (·, s) <$> right (call (R := S.checked.Reply) (.peek g.2))
        else pure (false, s), fun g _ => pure g.toList⟩
/-- **Adv_chk is Core's prediction with checks,** if values are outputs, gaps are public and the system has no other peeks. The code answers
a call in superposition from one such call, or from one run of defined. -/
def Unprobed : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) [IsEmpty S.Peek] (W : Valued S) defined,
  (∀ E B, Tabled E all → W.val = S.output → (∀ g k c s, fixed g (Option.isSome <$> S.output k c s) = fixed g (defined k c)) →
    (probed W true).chance E (guesses W true) B = S.checked.chance E (S.checked.predicts 1) ((unprobed W defined).run B)) ∧
  ∀ k, (∀ pk c, Law.Plain all (defined pk c) k) → Law.Pointwise (probed W true).mark S.checked.mark (max k 1) (unprobed W defined).host

/-- The three layers pass oracle calls, acts and peeks on, with their replies. An output is H′ at the value, or a cell of the table if the
value exists. At an entry's name `toChecks` makes one check, and reads the entry's cell if it says yes. -/
def Relayed : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J)
  (μ : PMF Y) any wide k, let V := toValues cell name μ; let C := toChecks W cell name μ any wide; let T := toRandom cell name μ
  (∀ x, V.host (.inl (.inl x)) k = .ask (.inl (.inl x)) (fun y => .ret (y, k)) ∧ C.host (.inl (.inl x)) k = .ask (.inl (.inl x)) (fun y => .ret (y, k)) ∧
    T.host (.inl (.inl x)) k = .ask (.inl (.inl x)) fun y => .ret (y, k)) ∧
  (∀ a, V.host (.inr (.act a)) k = .ask (.inl (.inr (.act a))) (fun y => .ret (y, k)) ∧
    C.host (.inr (.act a)) k = .ask (.inl (.inr (.act a))) (fun y => .ret (y, k)) ∧ T.host (.inr (.act a)) k = .ask (.inl (.inr (.act a))) fun y => .ret (y, k)) ∧
  (∀ p, V.host (.inr (.peek p)) k = .ask (.inl (.inr (.peek p))) (fun y => .ret (y, k)) ∧
    C.host (.inr (.peek p)) k = .ask (.inl (.inr (.peek (.inl (.inl p))))) (fun y => .ret (y, k)) ∧
    T.host (.inr (.peek p)) k = .ask (.inl (.inr (.peek p))) fun y => .ret (y, k)) ∧
  ∀ e, (V.host (.inr (.output e)) k = .ask (.inl (.inr (.output (cell e)))) fun v : Option S.Out =>
      v.elim (.ret (none, k)) fun v => .ask (.inr (name k e, v)) fun y => .ret (some y, k)) ∧
    (T.host (.inr (.output e)) k = .ask (.inl (.inr (.output (cell e)))) fun v : Option S.Out =>
      v.elim (.ret (none, k)) fun _ => .ask (.inr (.inr e)) fun y => .ret (some y, k)) ∧
    (C.host (.inr (.output e)) k = .ask (.inl (.inr (.peek (.inl (.inr (cell e)))))) fun b : Bool =>
      if b then .ask (.inr (.inr e)) fun y => .ret (some y, k) else .ret (none, k)) ∧
    ∀ v, Injective (name k) → C.host (.inl (.inr (name k e, v))) k = .ask (.inl (.inr (.peek (.inr (wide, cell e, v))))) fun b : Bool =>
      .ask (.inr (if b then .inr e else .inl (name k e, v))) fun y : Y => .ret (y, k)
/-- The guesser hands in the attacker's own call of H′ and then tests it at open entries. It hands in nothing at an act, whose reply it passes on.
A tester's challenge becomes a request for the same output. -/
def Handed : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J)
  (μ : PMF Y) k, let G := guesser W cell name μ
  G.first k = pure (k, k) ∧ (∀ a, G.last a k = pure ()) ∧ (∀ a, G.host (.inr (.act a)) k = .ask (.inl (.inr (.act (.inl a)))) fun y => .ret (y, k)) ∧
  (∀ e v, Injective (name k) → G.host (.inl (.inr (name k e, v))) k = .ask (.inl (.inr (.act (.inr (cell e, v))))) fun _ =>
    .ask (.inl (.inr (.peek (.inr (false, cell e, v))))) fun b : Bool =>
      .ask (.inr (if b then .inr e else .inl (name k e, v))) fun y : Y => .ret (y, k)) ∧
  ∀ e (f : Option S.Out → Prop), asked (T := S) (fun _ => .ask (.inr (.inr e)) fun y => .ret (f y)) k = .ask (.inr (.output e)) fun y => .ret (f y)

namespace Trees.Pins
open Vole (Shape Rel)
def EachSubject (P : ∀ {Q Z : Type} {R : Q → Type} {V : Z → Type} {S : System Q R} {Sh : Shape} {Rl : Rel Sh.K Sh.Wit Sh.Pad}
    (_ : Subject S Rl) (_ : Prover Rl V), Prop) : Prop := ∀ Q Z R V (S : System Q R) Sh Rl X Γ, @P Q Z R V S Sh Rl X Γ
/-- Let the value of `c` be the reply to a peek. A proof is that of `kept` on this value and the cell of `c`. A hash that names no statement is passed
on. One that names a statement of `c` alone is a planted answer if there is one, and is passed on if no proof was kept. -/
def Answers : Prop := EachSubject fun {_ _ _ _ S _ _} X Γ => ∀ k c p (v : S.Seen p → X.Val), X.look k c = .ask (.inr p) (fun r => .ret (v r)) →
  let kept r y : Prog _ (Two (Two _ S.Seen) (Own X Γ)) _ := right (left (Γ.kept (X.st k c (v r), X.say (X.st k c (v r))) y))
  (answers X Γ k (.inr c) = .ask (.inl (.inr p)) fun r => .ask (.inr (.inr c)) fun y => Option.map (·.proof) <$> kept r y) ∧
  ∀ z, ((∀ c v, ¬ Γ.names z (X.st k c v)) → answers X Γ k (.inl z) = .ask (.inr (.inl z)) .ret) ∧
    ∀ v₀, Γ.names z (X.st k c v₀) → (∀ c' v', Γ.names z (X.st k c' v') → c' = c) →
      ∃ f : _ → _ → Prog _ _ _, answers X Γ k (.inl z) = (.ask (.inl (.inr p)) fun r => .ask (.inr (.inr c)) fun y => kept r y >>= f r) ∧ ∀ r,
        f r none = .ask (.inr (.inl z)) .ret ∧ ∀ m, (∀ a, Γ.F.install m.plan m.v.h z = some a → f r (some m) = .ret a) ∧
          (Γ.F.install m.plan m.v.h z = none → (Γ.T.guess m z = none → f r (some m) = .ask (.inr (.inl z)) .ret) ∧
            ∀ δ, Γ.T.guess m z = some δ → f r (some m) = left (X.test k c (v r) δ) >>= fun w =>
              (w.bind (Γ.T.tell m · z)).elim (.ask (.inr (.inl z)) .ret) .ret)
/-- The reduction searches nothing at either end, passes calls and requests on with their replies, and sends a hash that names no statement to
its private oracle. -/
def Relays : Prop := EachSubject fun X Γ => ∀ k, let L := nearby X Γ
  L.first k = pure (k, k) ∧ (∀ a, L.last a k = pure a) ∧ (∀ x, L.host (.inl (.inl x)) k = .ask (.inl (.inl x)) fun y => .ret (y, k)) ∧
  (∀ e, L.host (.inr (.output e)) k = .ask (.inl (.inr (.output e))) fun y => .ret (y, k)) ∧
  (∀ a, L.host (.inr (.act a)) k = .ask (.inl (.inr (.act a))) fun y => .ret (y, k)) ∧
  (∀ p, L.host (.inr (.peek (.inl p))) k = .ask (.inl (.inr (.peek p))) fun y => .ret (y, k)) ∧
  (∀ z, L.ν (.inl z) = Γ.ν z ∧
    ((∀ c v, ¬ Γ.names z (X.st k c v)) → L.host (.inl (.inr z)) k = .ask (.inr (.inl z)) fun y => .ret (y, k))) ∧ ∀ c, L.ν (.inr c) = Γ.cell
/-- The simulator gives the replies and states of M. It reads the table of outputs where M does, and passes on a hash that names no statement. -/
def Follows : Prop := EachSubject fun {_ _ _ _ S _ _} X Γ => ∀ (M : S.Sim) k t e, let N := simulator X Γ M
  let read {β : Type} (f : Option S.Out → β) : S.Reads M.V β := .ask (.inr e) fun y => .ret (f y)
  (∀ f, M.start = read f → N.start = .ask (.inr e) fun y => .ret ((f y).1, f y)) ∧
  (∀ x f, M.oracle x t = read f → N.oracle (.inl x) (k, t) = .ask (.inr e) fun y => .ret ((f y).1, k, (f y).2)) ∧
  (∀ c f, M.defined c t = read f → N.defined c (k, t) = .ask (.inr e) fun y => .ret (f y)) ∧
  (∀ a f, M.agrees a t = read f → N.agrees a (k, t) = .ask (.inr e) fun y => .ret ((f y).1, k, (f y).2)) ∧
  (∀ a b f, M.act a b t = read f → N.act a b (k, t) = .ask (.inr e) fun y => .ret ((f y).1, k, (f y).2)) ∧
  (∀ p f, M.peek p t = read f → N.peek (.inl p) (k, t) = .ask (.inr e) fun y => .ret (f y)) ∧
  (∀ z, (∀ c v, ¬ Γ.names z (X.st k c v)) → N.oracle (.inr z) (k, t) = .ask (.inl (.inl (.inr z))) fun y => .ret (y, k, t)) ∧
  (∀ z, N.ν (.inl z) = M.ν z) ∧ ∀ c, N.ν (.inr c) = Γ.cell
end Trees.Pins
end Vrf.Qrom.Normal
