import Quantum.Lift.Statement.Floors
import Vrf.Core.Statement.Controls
import Vrf.Core.Statement.PinsScheme
import Vrf.Core.Statement.Laws
/-! # Pins on the notions that the laws name

A law with a weaker notion in its conclusion, or a narrower one in its premise, is still true. Each notion is fixed here by what it means
for all code, or by the exact point at which small code meets it. -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum

/-! ## Environments -/
/-- Agreement reads the last state and each first state. An oracle that draws afresh at each call is not whole. -/
def Agrees : Prop := let E : Env Unit fun _ => Bool := ⟨Bool, .pure false, fun _ s => .pure (s, !s)⟩
  ¬ Agree E (makes [()] ()) (pure ()) ∧ Agree E (makes [(), ()] ()) (pure ()) ∧ ¬ Agree E (call ()) (makes [()] false) ∧
  ¬ Whole (read .closed fun _ : Unit => sample bit)

/-! ## Code around attackers -/
/-- What the notions say of all code. Played: the circuit keeps the counts with routines of `j k` calls, and on tables its shadow wins as
often as the game. Lifted: counts, live calls and law. Judged: the game is a run of the attacker and a verdict. -/
def Meanings : Prop := ∀ (I Q G α β : Type) (R : Q → Type) (RG : G → Type) o k,
  (∀ c : Code I R α Unit RG Prop, Played c o k ↔ ∀ (A : Attacker I Q R α) j q d h, A.Caps o j q d h →
    (A.inside c).Meets (fun _ => false) (Law.Plain (fun _ => true) · (j * k)) q d 0 ∧
    ∀ E, Tabled E (fun _ => true) → E.Pr (c.run A.shadow ()) = E.Pr ((A.inside c).shadow ())) ∧
  (∀ L : Layer I R α Unit RG Prop, (PlayedAside L o k ↔ Played ⟨L.σ, L.first, L.host, L.last⟩ o k) ∧ (PlayedAside L o k →
    ∀ (E : Env G RG) A, E.Pr (L.run A ()) = (beside E (.random L.ν)).Pr (Code.run ⟨L.σ, L.first, L.host, L.last⟩ A ()))) ∧
  (∀ (c : Code I R α Unit RG β) a n A, Lifted c o a n A ↔ ∀ q d h, A.Caps o 1 q d h →
    (A.inside c).Meets (fun _ => false) (Law.Plain a · 1) q d 0 ∧ (∀ j, ((A.inside c).tree j).Live a A.start (n + h)) ∧
    ∀ j, Same (c.run A.shadow j) ((A.inside c).shadow j)) ∧
  (∀ (f : α → Prog Q R β) (A : I → _) i, (thenDo f).run A i = A i >>= f) ∧
  ∀ game : Env Q R → (Unit → Prog Q R α) → ℝ, (Judged game ↔ ∃ f, ∀ E A, game E A = E.Pr (A () >>= f)) ∧
    (Judged game → ∃ c, PlayedBy (c.run · ()) (fun _ => true) c ∧ ∀ E A, game E A = E.Pr (c.run A ()))
/-- Code that answers a call `x` by `n` calls at `g x`. -/
def spends (n : ℕ) (g : Bool → Bool) : Code Unit Floors.Bit Prop Unit Floors.Bit Prop :=
  ⟨Unit, fun _ => pure ((), ()), fun x s => (·, s) <$> makes (List.replicate n (g x)) 0, fun a _ => pure a⟩
/-- Such code is played from `n` values on, lifts if it makes one marked call, and relays if it makes one call at the named point. -/
def Spending : Prop := ∀ n g,
  (∀ k, Played (spends n g) (fun _ => true) k ↔ n ≤ k) ∧
  (∀ a y, Lifted (spends n fun _ => y) (fun _ => true) a 0 (Floors.twice (call true) True) ↔ n = 0 ∨ n = 1 ∧ a y) ∧
  (Relays (spends n id) id 0 ↔ n ≤ 1) ∧ (∀ f on, Relays (spends 1 g) f 0 on ↔ ∀ x, on (g x) → f x = g x) ∧
  ∀ f, Relays (spends 1 g) f 0 ↔ f = g
/-- Costs are met from the calls of key generation, evaluation and proof on, and verification is not counted. -/
def Costing : Prop := ∀ a b c e k w : ℕ, let calls {α : Type} n (x : α) : Prog Unit (fun _ => Bool) α := makes (List.replicate n ()) x
  let S : Scheme Unit fun _ => Bool :=
    { PK := Unit, In := Unit, Out := Unit, Proof := Unit, SK := Unit, Aux := Unit, Leak := Unit, keygen := calls a ((), ()),
      eval := fun _ _ _ => calls b none, prove := fun _ _ _ _ => calls c ((none, ()), ()), verify := fun _ _ _ => calls e none }
  S.Costs k w ↔ a ≤ k ∧ b ≤ w ∧ c ≤ w

/-! ## Derived systems and schemes -/
/-- Other code replaces each routine, and further oracles leave each routine as it is. -/
def Routines : Prop := ∀ (Q G : Type) (R : Q → Type) (RG : G → Type),
  (∀ (S : System Q R) a b c d, let S' := S.recode a b c d; let W := S.wider RG
    S'.start = a ∧ S'.output = b ∧ S'.act = c ∧ S'.peek = d ∧ S'.done = S.done ∧ S'.opens = S.opens ∧ W.start = left S.start ∧
    W.done = S.done ∧ W.opens = S.opens ∧ ∀ k s, (∀ e, W.output k e s = left (S.output k e s)) ∧ (∀ x, W.act k x s = left (S.act k x s)) ∧
      ∀ p, W.peek k p s = left (S.peek k p s)) ∧
  (∀ (S : Verifier Q R) v, (S.recode v).verify = v) ∧
  (∀ (S : Scheme Q R) g e p v, let S' := S.recode g e p v; S'.keygen = g ∧ S'.eval = e ∧ S'.prove = p ∧ S'.verify = v) ∧
  (∀ (S : Ring Q R) g e p v, let S' := S.recode g e p v; S'.keygen = g ∧ S'.eval = e ∧ S'.prove = p ∧ S'.verify = v) ∧
  ∀ (S : Tag Q R) g e q r c p v, let S' := S.recode g e q r c p v
    S'.keygen = g ∧ S'.eval = e ∧ S'.request = q ∧ S'.reply = r ∧ S'.check = c ∧ S'.prove = p ∧ S'.verify = v
/-- The lone user keeps the rules of the crowd. A fork is two claims, at no call. A tester's or a
predictor's call becomes the request of the same kind. -/
def Requests : Prop := ∀ (Q : Type) (R : Q → Type),
  (∀ (S : Scheme Q R) (U : S.Users), let V := Scheme.alone U
    V.n = 1 ∧ V.shows = U.shows ∧ V.corrupt = U.corrupt ∧ V.asked = U.asked ∧ V.theft = U.theft ∧ ∀ i x a,
      Scheme.toAlone U (.output (i, x)) = .output (0, x) ∧ Scheme.toAlone U (.act (.prove i x a)) = .act (.prove 0 x a) ∧
      Scheme.toAlone U (.act (.corrupt i)) = .act (.corrupt 0)) ∧
  (∀ (S : Verifier Q R) A, S.pair.run A () = (fun ((k, x, p), p') => [(k, x, p), (k, x, p')]) <$> A ()) ∧
  ∀ S : System Q R, (∀ x, Laws.asked S (.inl x) = .inl x) ∧ (∀ c, Laws.asked S (.inr (.inl c)) = .inr c) ∧
    (∀ e, Laws.asked S (.inr (.inr e)) = .inr (.output e) ∧ S.plainAsk (.output e) = .output e) ∧
    (∀ a, S.plainAsk (.act a) = .act (.inl a)) ∧ ∀ p, S.plainAsk (.peek p) = .peek p
/-- A list gives an output exactly if it has one member, in evaluation and in verification alike. -/
def Refuses : Prop := ∀ (X Y Z : Type), (∀ (m : Finset Z) z, Verifier.only m = some z ↔ m = {z}) ∧
  ∀ (y v : X → Option Y) (list : Y → Finset Z) x, let S := (plain y v).refusing list
    S.eval () () x = pure ((y x).bind fun u => Verifier.only (list u)) ∧
        S.verify () x () = pure ((v x).bind fun u => Verifier.only (list u))
/-- Between systems that are equal in value, goals, prediction, the real game, tests and δ keep their values. -/
def Values : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R) (S : System Q R) a b c d, Laws.Equal E S a b c d →
  let S' : System Q R := { S with start := a, output := b, act := c, peek := d }
  (∀ (α : Type) (win win' : S.Goal α) A, (∀ x s, Agree E (win x s) (win' x s)) → S.chance E win A = S'.chance E win' A) ∧
  (∀ n A, S.chance E (S.predicts n) A = S'.chance E (S'.predicts n) A) ∧ (∀ A, S.real E A = S'.real E A) ∧
  (∀ μ A, S.pseudorandom E μ A = S'.pseudorandom E μ A) ∧
  ∀ M : S.Sim, ∃ M' : S'.Sim, ∀ μ, M'.game μ = M.game μ ∧ ∀ A, M.delta E μ A = M'.delta E μ A
/-- In the left-or-right game each request gets its true answer, and a pair gets the proof of its side if the ring, of any length, holds
both keys. Any number of pairs may be named, if repeats agree. -/
def Passing : Prop := (∀ (Q : Type) (R : Q → Type) (S : Ring Q R) n b s, let ask := call (R := Two R (S.system n false).Reply)
    (∀ c, Prod.fst <$> (S.side n b).host (.inr (.inl c)) s = ask (.inr c)) ∧ ∀ i j l x m a,
      Prod.fst <$> (S.side n b).host (.inr (.inr ((i, j), l, x, m, a))) s =
        if s.1 i ∈ l ∧ s.1 j ∈ l then ask (.inr (.act (.prove (if b then j else i) l x m a))) else pure none) ∧
  circle.Matched 3 [((0, 1), 5), ((1, 2), 5), ((2, 0), 5)] ∧ ¬ circle.Matched 3 [((0, 1), 5), ((1, 2), 5), ((2, 1), 5)]
/-- Whole samples show all. -/
def Rounding : Prop := ∀ (Q A : Type) (R : Q → Type) (E : Env Q R) [CommRing A] [Fintype A] (m k : ℕ) (χ : PMF (Fin k → A)),
  ∀ (ψ : PMF (Fin m → A)) D, mlwe E χ ψ D = mlweShown E χ ψ (fun u => u) D

/-! ## Terms and premises that the laws need -/
/-- A refusal counts at any user, and a given proof does not. The term for refusals is reached. A reduction from prediction leaves open
entries alone. With two users, corruption helps. Long lists become gaps. -/
def NeedsMore : Prop :=
  (let U a := two true a; let w l := (counter.system (U false)).chance .closed (Scheme.refused _) (asks _ l ())
    w [.act (.prove 0 3 false)] = 0 ∧ w [.act (.prove 0 3 false), .act (.prove 1 3 true), .output (0, 3)] = 1 ∧
    let p a := let S := counter.system (U a); S.chance .closed (S.predicts 1) (asks S [.act (.prove 0 3 true)] [((0, 3), 3)])
    p false - p true = w [.act (.prove 0 3 true)] ∧ p false - p true = 1) ∧
  (let w n g := toy.pseudorandom .closed (fun _ => .pure 7) ((toy.checks n).run (asks toy [.act 1] g));
    w 2 [(1, 1), (2, 2)] = 1 ∧ w 1 [(1, 1), (2, 2)] = 0 ∧ w 2 [(1, 1), (2, 3)] = 0) ∧
  (let S c := counter.system (counter.lasting 2 c);
    let A : (S true).Tester := fun _ => do
      let _ ← right (left (call (.act (.corrupt 1)))); (· = some 3) <$> call (R := (S true).Tests) (.inr (.inr (0, 3)))
    (S true).pseudorandom .closed (fun _ => .pure 7) A = 1 ∧
      (S false).pseudorandom .closed (fun _ => .pure 7) ((Scheme.quits (counter.lasting 2)).run A) = 0 ∧
    let B : (S true).Player _ := fun _ => (fun k => if k = none then [] else [((0, 3), 3)]) <$> req (S true) (.act (.corrupt 1))
    (S true).chance .closed ((S true).predicts 1) B = 1 ∧ (S false).chance .closed ((S false).predicts 1) B = 0) ∧
  let S := plain (fun _ : Unit => some ()) fun _ => some (); let list := fun _ : Unit => (Finset.univ : Finset Bool)
  S.Listed .closed list (menu _ fun _ _ => {true}) 0 1 2 ∧ (S.refusing list).gapAt .closed () () = 1
/-- Fixed functions say nothing of an oracle that is no table. A menu of two has no true output. Two guesses reach twice the largest mass,
and a draw that is the output hides nothing. -/
def NeedsPremises : Prop :=
  (let E : Env Unit fun _ => Bool := ⟨Bool, .pure false, fun _ s => .pure (s, !s)⟩
    let p : Prog Unit (fun _ => Bool) Prop := do pure ((← call ()) = (← call ()))
    (∀ g, (Env.fixed g).Pr p = 1) ∧ E.Pr p = 0) ∧
  (let v := fun (_ _ _ : Unit) => some true; let M := menu v fun _ _ => (Finset.univ : Finset Bool)
    let A := fun _ : Unit => (pure [((), (), ())] : Common.Closed _)
    (byTable v).escapes .closed ({·}) M A = 0 ∧ (byTable v).wrong .closed M.truth A = 1) ∧
  (let S := secretBit.system (secretBit.lasting 1); let A := asks S [] [((0, ()), true), ((0, ()), false)]
    S.chance .closed (S.predicts 2) A = 1 ∧ S.pseudorandom .closed (fun _ => bit) ((S.checks 2).run A) = 0) ∧
  let A := asks toy [] [(1, 1)]
  toy.chance .closed (toy.predicts 1) A = 1 ∧ toy.pseudorandom .closed (fun e => .pure e) ((toy.checks 1).run A) = 0
/-- The reduction to one of two users makes both keys and plays the other user: at one call each, it needs `2 + 1` calls. -/
def NeedsWork : Prop :=
  let S : Scheme Unit fun _ => Bool := { gate with keygen := makes [()] ((), ()), eval := fun _ _ _ => some <$> call () }
  let U := S.lasting 2
  let A : Attacker _ _ (Two _ (S.system U).Reply) Unit :=
    ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun _ => .ask (.inr (.output (1, ()))) fun _ => .ret ()⟩
  S.Costs 1 1 ∧ Sends Sum.isLeft A.shadow 1 ∧ ∀ n, Lifted (Scheme.embeds U 0 id) Sum.isLeft Sum.isLeft n A → 3 ≤ n
end Vrf.Core.Pins
