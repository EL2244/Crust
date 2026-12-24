import Vrf.Core.Statement.Scheme
/-! # Ring VRFs

A proof names a list of keys, and not its member, and binds a message. The output depends on the member and the input alone. -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum
variable {Q : Type} {R : Q → Type}

structure Ring (Q : Type) (R : Q → Type) where
  (PK SK In Msg Out Proof Aux Leak : Type) (keygen : Prog Q R (PK × SK)) (eval : SK → In → Prog Q R (Option Out))
  (prove : SK → List PK → In → Msg → Aux → Prog Q R (Option Proof × Leak))
  (verify : List PK → In → Msg → Proof → Prog Q R (Option Out))
inductive RingAct (PK In Msg Aux : Type) (n : ℕ) | prove (i : Fin n) (ring : List PK) (x : In) (m : Msg) (a : Aux) | corrupt (i : Fin n)
abbrev RingAct.Ans {PK In Msg Aux : Type} {n : ℕ} (Proof Leak SK : Type) : RingAct PK In Msg Aux n → Type
  | .prove .. => Option (Option Proof × Leak) | .corrupt _ => Option SK
namespace Ring
variable (S : Ring Q R) (E : Env Q R)
abbrev Claim := List S.PK × S.In × S.Msg × S.Proof
def check (c : S.Claim) : Prog Q R (Option S.Out) := S.verify c.1 c.2.1 c.2.2.1 c.2.2.2
/-- **Uniqueness:** an accepted output is the true output of no key of the ring. -/
def wrong (T : Truth Q R S.PK S.In S.Out) (A : Unit → Prog Q R (List S.Claim)) : ℝ := E.Pr do
  anyOf (← A ()) fun c => do let v ← S.check c; let w ← anyOf c.1 fun k => (v = ·) <$> T.at' k c.2.1; pure (v ≠ none ∧ ¬ w)
/-- The same with no true output: on one input, more outputs are accepted than the rings hold keys. -/
def exceeds (A : Unit → Prog Q R (List S.Claim)) : ℝ := E.Pr do
  let l ← A (); let v ← l.mapM S.check
  pure ((∃ x, ∀ c ∈ l, c.2.1 = x) ∧ (l.flatMap (·.1)).toFinset.card < (v.filterMap id).toFinset.card)
/-- **Bias:** an accepted output lies in a set fixed before the oracles. -/
def hits (T : S.In → Set S.Out) (A : Unit → Prog Q R S.Claim) : ℝ := E.Pr do
  let c ← A (); let v ← S.check c; pure (∃ y ∈ v, y ∈ T c.2.1)
abbrev Act (n : ℕ) := RingAct S.PK S.In S.Msg S.Aux n
abbrev Ans {n : ℕ} : S.Act n → Type := RingAct.Ans S.Proof S.Leak S.SK
/-- A member has no state and proves only in rings that hold its key. Corruption, if allowed, shows the
key and opens all inputs of the member. -/
@[reducible] def system (n : ℕ) (corrupt : Bool) : System Q R where
  Pub := Fin n → S.PK
  σ := Fin n → S.SK
  Entry := Fin n × S.In
  Out := S.Out
  Act := S.Act n
  Ans := S.Ans
  start := (fun k => (fun i => (k i).1, fun i => (k i).2)) <$> each n fun _ => S.keygen
  output _ e k := S.eval (k e.1) e.2
  act | pk, .prove i l x m a, k => if pk i ∈ l then (fun r => (some r, k)) <$> S.prove (k i) l x m a else pure (none, k)
      | _, .corrupt i, k => pure (if corrupt then some (k i) else none, k)
  done | .prove .., r => (r.bind (·.1)).isSome | .corrupt _, r => r.isSome
  opens l e := (.corrupt e.1, true) ∈ l ∨ ∃ r m a, (.prove e.1 r e.2 m a, true) ∈ l
variable {n : ℕ} {c : Bool}
/-- **A gap** for a member with an honest key, corrupted or not, in a ring of the attacker's choice that holds the key. -/
def gaps : (S.system n c).Goal (Fin n × List S.PK × S.In × S.Msg × S.Aux) := fun (i, l, x, m, a) s => do
  let y ← S.eval (s.2.1 i) x; let p ← S.prove (s.2.1 i) l x m a; let v ← p.1.elim (pure none) (S.verify l x m)
  pure (s.1 i ∈ l ∧ (y = none ∨ v ≠ y))
/-- **Forgery:** an accepted claim on a ring of uncorrupted honest keys, none of which proved on this ring, input and message. -/
def forges : (S.system n c).Goal S.Claim := fun g s => do
  let v ← S.check g
  pure (v ≠ none ∧ (∀ k ∈ g.1, (∃ i, s.1 i = k) ∧ ∀ i, s.1 i = k → (.corrupt i, true) ∉ System.acts s.2.2) ∧
    ∀ i a, (.prove i g.1 g.2.1 g.2.2.1 a, true) ∉ System.acts s.2.2)
/-- **Framing:** an accepted claim has the output of an uncorrupted member `i` on `x`, and if `x` is the claim's input, that member did
not prove on the claim's ring and message. -/
def frames : (S.system n c).Goal (Fin n × S.In × S.Claim) := fun (i, x, g) s => do
  let v ← S.check g; let y ← S.eval (s.2.1 i) x
  pure (v ≠ none ∧ v = y ∧ (.corrupt i, true) ∉ System.acts s.2.2 ∧
    (x = g.2.1 → ∀ a, (.prove i g.1 g.2.1 g.2.2.1 a, true) ∉ System.acts s.2.2))
/-- **Secrecy with anonymity,** without corruption of the honest members. This simulator never reads the table. It makes a proof
from the ring, the input, the message, the caller's `Aux` and the output, and is not told who proves. -/
structure Blind (n : ℕ) where
  (τ Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (start : Prog (Q ⊕ Z) (Two R V) ((Fin n → S.PK) × τ))
  (oracle : (x : Q) → τ → Prog (Q ⊕ Z) (Two R V) (R x × τ))
  (prove : List S.PK → S.In → S.Msg → S.Aux → S.Out → τ → Prog (Q ⊕ Z) (Two R V) ((S.Proof × S.Leak) × τ))
variable {S}
/-- The ideal game: a member is a random function, with no gap and no refused proof. -/
def Blind.game (M : S.Blind n) (μ : PMF S.Out) : Layer (Fin n → S.PK) (Two R (S.system n false).Reply) Prop Unit R Prop :=
  let up {α : Type} (p : Prog (Q ⊕ M.Z) (Two R M.V) α) : Prog _ (Two R (Two M.V fun _ : Fin n × S.In => S.Out)) α := p.via fun
    | .inl x => call (R := Two R (Two M.V fun _ => S.Out)) (.inl x)
    | .inr z => call (R := Two R (Two M.V fun _ => S.Out)) (.inr (.inl z))
  let read (e : Fin n × S.In) := call (R := Two R (Two M.V fun _ : Fin n × S.In => S.Out)) (.inr (.inr e))
  { σ := (Fin n → S.PK) × M.τ, Z := M.Z ⊕ Fin n × S.In, V := Two M.V fun _ => S.Out,
    ν := fun | .inl z => M.ν z | .inr _ => μ,
    first := fun _ => (fun y => (y.1, y)) <$> up M.start,
    host := fun
      | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> up (M.oracle x s.2)
      | .inr (.output e), s => (fun y => (some y, s)) <$> read e
      | .inr (.act (.prove i l x m a)), s => if s.1 i ∈ l then do
          let r ← up (M.prove l x m a (← read (i, x)) s.2); pure (some (some r.1.1, r.1.2), s.1, r.2) else pure (none, s)
      | .inr (.act (.corrupt _)), s => pure (none, s)
      | .inr (.peek p), _ => p.elim,
    last := fun a _ => pure a }
/-- The advantage δ in telling the real game, with no corruption, from the ideal game of `M`. -/
def Blind.delta (M : S.Blind n) (μ : PMF S.Out) (A : (S.system n false).Player Prop) : ℝ :=
  |(S.system n false).real E A - E.Pr ((M.game μ).run A ())|
/-- The ideal game answers an oracle call from at most `k` values, with no draw and no trace, so it may be in superposition. -/
def Blind.Still (M : S.Blind n) (μ : PMF S.Out) (k : ℕ) : Prop := Law.Pointwise Sum.isLeft (fun _ => true) k (M.game μ).host
end Ring
end Vrf.Core
