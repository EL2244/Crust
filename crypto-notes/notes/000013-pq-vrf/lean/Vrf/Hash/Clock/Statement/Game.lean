import Vrf.Hash.Statement.Schemes
import Vrf.Hash.Clock.Statement.Scheme
/-! # Forward security of a signature with slots

The attacker gets the public data, calls the oracle, asks for signatures, lets slots pass and may steal the owner's state.
The game keeps the time. A released signature closes its slot, and a theft ends the requests. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum
variable {Q X P Msg Msg' : Type} {R : Q → Type}

/-- Sig is what the owner releases, and Shown what the verifier reads. -/
structure Evolving (Q : Type) (R : Q → Type) (Msg : Type) where
  (Pub St Sig Shown : Type) (slots : ℕ) (keygen : Prog Q R (Pub × St)) (tick : St → Prog Q R St)
  (sign : Pub → St → Msg → Prog Q R (Option Sig × St)) (verify : Pub → ℕ → Msg → Shown → Prog Q R Bool)
inductive Ask (Msg : Type) | sign (m : Msg) | tick | steal
namespace Evolving
variable (S : Evolving Q R Msg)
abbrev Reply : Ask Msg → Type | .sign _ => Option S.Sig | .tick => Unit | .steal => S.St
structure Time where (pub : S.Pub) (st : S.St) (now : ℕ) (signed : List (ℕ × Msg)) (stolen : Prop)
def answer : (c : Ask Msg) → S.Time → Prog Q R (S.Reply c × S.Time)
  | .sign m, u => if u.stolen ∨ S.slots ≤ u.now then pure (none, u) else (fun r => (r.1,
      if r.1.isSome then { u with st := r.2, now := u.now + 1, signed := (u.now, m) :: u.signed } else { u with st := r.2 }))
      <$> S.sign u.pub u.st m
  | .tick, u => if u.stolen ∨ S.slots ≤ u.now then pure ((), u) else
      (fun r => ((), { u with st := r, now := u.now + 1 })) <$> S.tick u.st
  | .steal, u => pure (u.st, { u with stolen := True })
abbrev Forgery := ℕ × Msg × S.Shown
/-- `Sum.isLeft` marks the thief's oracle calls. -/
abbrev Thief := S.Pub → Prog (Q ⊕ Ask Msg) (Two R S.Reply) S.Forgery
def game (win : S.Forgery → S.Time → Prog Q R Prop) : Code S.Pub (Two R S.Reply) S.Forgery Unit R Prop where
  σ := S.Time
  first _ := (fun k => (k.1, ⟨k.1, k.2, 0, [], False⟩)) <$> S.keygen
  host | .inl x, u => (·, u) <$> call x | .inr c, u => S.answer c u
  last := win
/-- A new pair of slot and message is accepted. After a theft the slot must have passed. -/
def Wins (f : S.Forgery) (u : S.Time) : Prog Q R Prop :=
  (fun b => b = true ∧ f.1 < S.slots ∧ (f.1, f.2.1) ∉ u.signed ∧ (u.stolen → f.1 < u.now)) <$> S.verify u.pub f.1 f.2.1 f.2.2
def forges (E : Env Q R) (A : S.Thief) : ℝ := E.Pr ((S.game S.Wins).run A ())
end Evolving

abbrev Calls (X : Type) := Prog X fun _ => Node
/-- The program calls no point of e. -/
def Off {α : Type} (e : P ↪ X) (p : Calls X α) : Prop := p.Calls (· ∈ Set.range e) 0
/-- How the roots of the trees reach a verifier. `publish` makes the public data, `label` joins public key and message, and
`check` tests a root for a tree. -/
structure Mount (s : Shape) (X Msg Msg' : Type) where
  (Pub Extra : Type) (publish : s.Roots → Calls X Pub) (label : Pub → Msg → Msg')
  (check : Pub → Fin (2 ^ (s.h - s.g)) → Extra → Half → Calls X Bool)
variable {s : Shape}
/-- Clocked keys on the hash H, from a uniform seed. The thief is also given the roots. -/
@[reducible] def clocked (H : Point s Msg' → Calls X Node) (T : Mount s X Msg Msg') : Evolving X (fun _ => Node) Msg where
  Pub := T.Pub × s.Roots
  St := State s
  Sig := Sig s
  Shown := Sig s × T.Extra
  slots := s.N
  keygen := do let k ← keygen H (← sample (unif Node)); pure ((← T.publish k.1, k.1), k.2)
  tick := tick H
  sign p u m := sign H u (T.label p.1 m)
  verify p t m σ := do
    (← root H t (T.label p.1 m) σ.1).elim (pure false) (T.check p.1 (s.tree (σ.1.key t)) σ.2)

/-- **The roots in the public key.** At g = h there is one root. `other` makes the rest of the key, such as a lottery's, and the
thief gets all that it returns. -/
@[reducible] def Mount.listed {Pk Aux : Type} (other : Calls X Aux) (pk : Aux × s.Roots → Pk) : Mount s X Msg (Pk × Msg) where
  Pub := Aux × s.Roots
  Extra := Unit
  publish r := (·, r) <$> other
  label p m := (pk p, m)
  check p c _ x := pure (p.2 c = x)
/-- The 256-bit hashes above the trees. -/
inductive Top | join (head : Node) (root : Half) | wide (l r : Node)
def Top.bytes : Top → Bytes
  | .join x r => 106 :: .ofFn x ++ .ofFn r
  | .wide l r => 116 :: .ofFn l ++ .ofFn r
/-- **The keys under a VRF's tree.** A leaf joins the VRF's value with a root. `other` makes these values, and the thief gets
them with all secrets behind them. It may present any value, whether it can open it or not. -/
@[reducible] def Mount.hung {Pk Aux : Type} (t : Top ↪ X) (other : Calls X (Aux × (ℕ → Node))) (pk : Node → Pk) :
    Mount s X Msg (Pk × Msg) where
  Pub := (Aux × (ℕ → Node)) × Node
  Extra := Node × List Node
  publish r := do
    let v ← other
    (v, ·) <$> node (fun _ _ x y => oracle t (.wide x y)) (fun c => oracle t (.join (v.2 c) (r (.ofNat _ c)))) (s.h - s.g) 0
  label p m := (pk p.2, m)
  check p c π x := if π.2.length ≠ s.h - s.g then pure false else do
    (· = p.2) <$> climb (fun _ _ x y => oracle t (.wide x y)) 0 c (← oracle t (.join π.1 x)) π.2
end Vrf.Hash.Clock
