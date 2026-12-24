import Vrf.Core.Statement.Laws
/-! # A ring VRF on strings, and the model behind it

Code takes keys, inputs, messages and proofs as strings. An attacker on the code is an attacker on the model. -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Quantum Vrf.Core Function
variable {P Q α β : Type} {R : Q → Type}

/-- How the model M reads strings. A string may hold more than the model's proof, which `write` finds by calls of the oracles. -/
structure Wire (M : Ring Q R) where
  (PK SK In Msg Proof : Type) [somePK : Nonempty PK] [someSK : Nonempty SK]
  (pk : PK → M.PK) (sk : SK → M.SK) (inp : In → M.In) (msg : Msg → M.Msg) (read : Proof → M.Proof)
  write : List M.PK → M.In → M.Msg → M.Proof → Prog Q R Proof
attribute [instance] Wire.somePK Wire.someSK
namespace Wire
variable {M : Ring Q R} (w : Wire M)
/-- Code at fixed oracles: it draws coins and makes no call. -/
structure Code where
  keygen : PMF (w.PK × w.SK)
  eval : w.SK → w.In → Option M.Out
  prove : w.SK → List w.PK → w.In → w.Msg → M.Aux → PMF (Option w.Proof × M.Leak)
  verify : List w.PK → w.In → w.Msg → w.Proof → Option M.Out
/-- The code beside the oracles O. -/
@[reducible] def Code.ring {w : Wire M} (c : w.Code) (O : P → Type) : Ring P O :=
  ⟨w.PK, w.SK, w.In, w.Msg, M.Out, w.Proof, M.Aux, M.Leak, sample c.keygen, fun s x => pure (c.eval s x),
    fun s l x m a => sample (c.prove s l x m a), fun l x m π => pure (c.verify l x m π)⟩
abbrev Claim := List w.PK × w.In × w.Msg × w.Proof
abbrev Request (n : ℕ) := Fin n × List w.PK × w.In × w.Msg × M.Aux
abbrev Reply (n : ℕ) : Asks (Fin n × w.In) (RingAct w.PK w.In w.Msg M.Aux n) Empty → Type :=
  Asks.Reply M.Out (RingAct.Ans w.Proof M.Leak w.SK) fun _ => Unit
/-- The players of the games on n members, whatever the code is. -/
abbrev Player (O : P → Type) (n : ℕ) (α : Type) := (Fin n → w.PK) → Prog _ (Two O (w.Reply n)) α

/-! ## The reductions -/
def claim (c : w.Claim) : M.Claim := (c.1.map w.pk, w.inp c.2.1, w.msg c.2.2.1, w.read c.2.2.2)
def claims (A : Unit → Prog Q R (List w.Claim)) : Unit → Prog Q R (List M.Claim) := fun _ => List.map w.claim <$> A ()
def request {n : ℕ} (c : w.Request n) : Fin n × List M.PK × M.In × M.Msg × M.Aux :=
  (c.1, c.2.1.map w.pk, w.inp c.2.2.1, w.msg c.2.2.2.1, c.2.2.2.2)
def frame {n : ℕ} (c : Fin n × w.In × w.Claim) : Fin n × M.In × M.Claim := (c.1, w.inp c.2.1, w.claim c.2.2)
def truth (T : Truth Q R M.PK M.In M.Out) : Truth Q R w.PK w.In M.Out :=
  ⟨fun k x => T.at' (w.pk k) (w.inp x), fun _ _ => T.plain _ _⟩
/-- Passes each call on, and writes keys and proofs as strings. -/
def pass (n : ℕ) (b : Bool) : (c : _) → Prog _ (Two R (M.system n b).Reply) (Two R (w.Reply n) c) :=
  let ask := call (R := Two R (M.system n b).Reply)
  fun | .inl z => ask (.inl z)
      | .inr (.output e) => ask (.inr (.output (e.1, w.inp e.2)))
      | .inr (.act (.prove i l x m a)) => do
        match ← ask (.inr (.act (.prove i (l.map w.pk) (w.inp x) (w.msg m) a))) with
        | some (some π, z) => (fun p => some (some p, z)) <$> left (w.write (l.map w.pk) (w.inp x) (w.msg m) π)
        | some (none, z) => pure (some (none, z))
        | none => pure none
      | .inr (.act (.corrupt i)) => Option.map (invFun w.sk) <$> ask (.inr (.act (.corrupt i)))
      | .inr (.peek p) => p.elim
/-- The reduction, which maps the last word by f. -/
def relay (n : ℕ) (b : Bool) (f : α → β) :
    Quantum.Code (Fin n → w.PK) (Two R (w.Reply n)) α (Fin n → M.PK) (Two R (M.system n b).Reply) β :=
  ⟨Unit, fun k => pure (invFun w.pk ∘ k, ()), fun c s => (·, s) <$> w.pass n b c, fun a _ => pure (f a)⟩
/-- The model's simulator. It writes its proofs from its own answers to oracle calls. -/
def blind {n : ℕ} (B : M.Blind n) (c : w.Code) : (c.ring R).Blind n := { B with
  start := Prod.map (invFun w.pk ∘ ·) id <$> B.start
  prove := fun l x m a y t => do
    let r ← B.prove (l.map w.pk) (w.inp x) (w.msg m) a y t
    (fun p => ((p.1, r.1.2), p.2)) <$> (w.write (l.map w.pk) (w.inp x) (w.msg m) r.1.1).serve B.oracle r.2 }

/-- In E no attacker does better against the code c than the named attacker does against M, and the real and ideal games of
secrecy keep their values. -/
def Carries (c : w.Code) (E : Env Q R) : Prop := let C := c.ring R
  (∀ T A, C.wrong E (w.truth T) A ≤ M.wrong E T (w.claims A)) ∧ (∀ A, C.exceeds E A ≤ M.exceeds E (w.claims A)) ∧
  (∀ T A, C.hits E (T ∘ w.inp) A ≤ M.hits E T fun _ => w.claim <$> A ()) ∧
  ∀ n, (∀ b, let S := C.system n b; let S' := M.system n b
      (∀ A, S.chance E C.gaps A ≤ S'.chance E M.gaps ((w.relay n b w.request).run A)) ∧
      (∀ A, S.chance E C.forges A ≤ S'.chance E M.forges ((w.relay n b w.claim).run A)) ∧
      (∀ A, S.chance E C.frames A ≤ S'.chance E M.frames ((w.relay n b w.frame).run A)) ∧
      ∀ A, S.real E A = S'.real E ((w.relay n b id).run A)) ∧
    ∀ (B : M.Blind n) μ A, E.Pr (((w.blind B c).game μ).run A ()) = E.Pr ((B.game μ).run ((w.relay n false id).run A) ())
/-- The relay alone lifts: a quantum attacker on the model's oracles keeps its queries, and k classical calls are added for each
of its N requests. No bound against quantum attackers follows here. -/
def Lifts (k : ℕ) : Prop := ∀ (α β : Type) n b (f : α → β) N (A : Attacker (Fin n → w.PK) _ (Two R (w.Reply n)) α),
  Sends Sum.isLeft A.shadow N → Lifted (w.relay n b f) Sum.isLeft Sum.isLeft (k * N) A
end Wire
end VrfRefine.AsconRing
