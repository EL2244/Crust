import Vrf.Core.Statement.Tag
import Vrf.Qrom.Statement.Counted
import Common.Hops.Proof.Logged
/-! # The outer hash (parts (a), (f) and (g) of the normal form)

In the normal form a value f(k, H(pk, x)) is hashed to the output H′(pk, x, value). The claims on it have seven parts. Parts (a) to (c)
bound δ if values are pseudorandom, or hard to predict with checks or without (Checked). Parts (d) and (e) pass from random inputs to
hashed ones (Inner). Parts (f) and (g) bound bias. Parts (a), (f) and (g) are those on the output hash in
designs/d-symmetric/proofs.md, section 8.

A system of *values* becomes a system of outputs H′(name, value) (System.hashed). H′ is a random oracle with answers of law μ,
beside the oracles of the values, which may be any mixture of tables. Only calls of H′ count in the work. Part (a) is stated for
any system, and hashed schemes and tags are cases.

Keys come from key generation, so the chance that two entries have one name is a term (clash). Names are
functions of the public data (Statement/Digest.lean has names with a digest). Adv_prf is the advantage against one simulator of
values and proofs (Joined splits it). Reductions hold H′ as a private random oracle, which a circuit replaces by a PRF
(Quantum.Lift). Part (g) counts the verifier's call. -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q J M α : Type} {R : Q → Type}

/-- The oracles of the values, and H′ on the points P. -/
abbrev Hash (R : Q → Type) (P Y : Type) : Q ⊕ P → Type := Two R fun _ => Y
def world (E : Env Q R) (P : Type) {Y : Type} (μ : PMF Y) : Env (Q ⊕ P) (Hash R P Y) := beside E (.random fun _ => μ)
/-- The mark of calls of H′, for an attacker that also sends messages. -/
def onHash {P : Type} : (Q ⊕ P) ⊕ M → Bool | .inl (.inr _) => true | _ => false

/-! ## Any system -/
section System
variable (S : System Q R) (Y : Type) {En : Type} (cell : En → S.Entry) (name : S.Pub → En → J)
abbrev hashed := S.hashed Y cell fun k e => pure (name k e)
variable {S Y}
/-- The entry with the name j. -/
def owner (k : S.Pub) (j : J) : Option En := if h : ∃ e, name k e = j then some h.choose else none
/-- H′ in an ideal game: the table's output at an open entry and its value, and else the oracle below. -/
def matched {Z : Type} {V : Z → Type} (val : S.Entry → (hashed S Y cell name).Reads V (Option S.Out)) (k : S.Pub)
    (z : J × S.Out) : (hashed S Y cell name).Reads V Y :=
  let below := left (left (right (call (R := fun _ => Y) z)))
  (owner name k z.1).elim below fun e => do
    (← right (call (R := fun _ => Option Y) e)).elim below fun y => do if (← val (cell e)) = some z.2 then pure y else below
/-- **The reduction of (a)** plays against the values. It holds H′, and asks for a value at each request for an output. -/
def toValues (μ : PMF Y) :
    Layer S.Pub (Two (Hash R (J × S.Out) Y) (hashed S Y cell name).Reply) Prop S.Pub (Two R S.Reply) Prop where
  σ := S.Pub
  Z := J × S.Out
  V _ := Y
  ν _ := μ
  first k := pure (k, k)
  host
    | .inl (.inl x), k => (·, k) <$> left (left (call x))
    | .inl (.inr z), k => (·, k) <$> right (call (R := fun _ => Y) z)
    | .inr (.output e), k => (·, k) <$> outer Y (pure (name k e)) (right (call (R := S.Reply) (.output (cell e))))
    | .inr (.act a), k => (·, k) <$> left (right (call (R := S.Reply) (.act a)))
    | .inr (.peek p), k => (·, k) <$> left (right (call (R := S.Reply) (.peek p)))
  last a _ := pure a
variable (M : S.Sim)
/-- Code of M after the acts l, inside a simulator that holds a table of values and shows M the open ones. -/
def lift (l : List (S.Act × Bool)) (p : S.Reads M.V α) : (hashed S Y cell name).Reads (Two M.V fun _ : S.Entry => S.Out) α :=
  left ((M.under l p).via fun | .inl x => left (left (call x)) | .inr z => right (call z))
theorem leaves_via {Q' : Type} {R' : Q' → Type} {T : α → Prop} {p : Prog Q R α} (h : Leaves T p)
    (f : (x : Q) → Prog Q' R' (R x)) : Leaves T (p.via f) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (h r)
/-- **The simulator of (a),** made from a simulator M for the values, whose laws are η. -/
def simulator (η : S.Entry → PMF S.Out) : (hashed S Y cell name).Sim where
  τ := S.Pub × M.τ × List (S.Act × Bool)
  Z := M.Z ⊕ S.Entry
  V := Two M.V fun _ => S.Out
  ν := (M.game η).ν
  start := (fun y => (y.1, y.1, y.2, [])) <$> lift cell name M [] M.start
  oracle
    | .inl x, t => (fun r => (r.1, t.1, r.2, t.2.2)) <$> lift cell name M t.2.2 (M.oracle x t.2.1)
    | .inr z, t => (·, t) <$> matched cell name (fun c => some <$> left (right (right (call (R := fun _ => S.Out) c)))) t.1 z
  defined e t := lift cell name M t.2.2 (M.defined (cell e) t.2.1)
  agrees a t := (fun r => (r.1, t.1, r.2, t.2.2)) <$> lift cell name M t.2.2 (M.agrees a t.2.1)
  act a b t := (fun r => (r.1, t.1, r.2, (a, b) :: t.2.2)) <$> lift cell name M ((a, b) :: t.2.2) (M.act a b t.2.1)
  peek p t := lift cell name M t.2.2 (M.peek p t.2.1)
  keeps a t := Hop.leaves_bind (leaves_via (leaves_via (leaves_via (M.keeps a t.2.1) _) _) _) fun _ h =>
    Hop.leaves_bind (leaves_via (leaves_via (leaves_via h _) _) _) fun _ h => h
/-- The chance that two entries have one name in the ideal game of M, as when two keys are equal. -/
def clash (E : Env Q R) (η : S.Entry → PMF S.Out) : ℝ := E.Pr ((M.game η).run (fun k => pure (¬ Injective (name k))) ())
end System

/-- **Part (a).** If values look like independent draws with no chance above ε, and M simulates the acts (proofs), then
δ ≤ Adv_prf + √(W ε) + clash. -/
def Pseudorandom : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry) (name : S.Pub → En → J)
  (μ : PMF Y) (M : S.Sim) η k, M.Still η k → (simulator cell name M η).Still (fun _ => μ) (max k 3) ∧
  ∀ (E : Env Q R) (ε : ℝ) (A : (hashed S Y cell name).Player Prop) j q d h, Tabled E all → 0 ≤ ε → (∀ c, Spread (η c) ε) →
  (∀ i, Counted (hashed S Y cell name).mark onHash j q d h (A i)) →
  (simulator cell name M η).delta (world E _ μ) (fun _ => μ) A ≤
    M.delta E η ((toValues cell name μ).run A) + √(work (j * q) d h * ε) + clash name M E η
/-- The reduction around a quantum attacker with N requests keeps its slots and layers, with one call for a query. -/
def PseudorandomLifts : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry) (name : S.Pub → En → J)
  (μ : PMF Y) (A : Attacker S.Pub _ (Two (Hash R (J × S.Out) Y) (hashed S Y cell name).Reply) Prop) q d h N,
  let o := (hashed S Y cell name).mark; A.Caps o 1 q d h → Sends o A.shadow N →
  let L := toValues cell name μ; let mark := Sum.elim S.mark fun _ : L.Z => true
  (∀ i, Counted o onHash 1 q d h (A.shadow i)) ∧ (A.through L).Within mark (Law.Plain mark · 1) q d (N + h) ∧
    (∀ i, Same (L.run A.shadow i) (aside L.ν ((A.through L).shadow i))) ∧ Sends S.mark (L.run A.shadow) N

/-! ## Schemes and tags -/
section Cases
variable (S : Scheme Q R) (Y : Type) (U : S.Users) (T : Tag Q R) (n : ℕ) (asked : Bool)
/-- The name of an entry is (pk, x). -/
abbrev named {K X : Type} {n : ℕ} (k : Fin n → K) (e : Fin n × X) := (k e.1, e.2)
variable {S Y U T n asked}
/-- A simulator for the hashed system is one for the system of the hashed scheme or tag. -/
def toScheme (M : (hashed (S.system U) Y id named).Sim) : ((S.hashed Y).system U).Sim :=
  { M with keeps := fun a t => by have := M.keeps a t; cases a <;> exact this }
def toTag (M : (hashed (T.system n asked) Y id named).Sim) : ((T.hashed Y).system n asked).Sim :=
  { M with keeps := fun a t => by have := M.keeps a t; cases a <;> exact this }
end Cases
/-- Hashed schemes are hashed systems, and names differ if keys do. -/
def Cases : Prop := ∀ (Q Y : Type) (R : Q → Type),
  (∀ (S : Scheme Q R) U E μ, (∀ M A, (toScheme (S := S) (U := U) M).delta E μ A = M.delta E μ A) ∧ ∀ A,
    ((S.hashed Y).system U).pseudorandom E μ A = (hashed (S.system U) Y id named).pseudorandom E μ A) ∧
  ∀ (K X : Type) n (k : Fin n → K), Injective k → Injective (named (X := X) k)
/-- The same for tags. -/
def TagCases : Prop := ∀ (Q Y : Type) (R : Q → Type) (T : Tag Q R) n asked E μ,
  (∀ M A, (toTag (T := T) (n := n) (asked := asked) M).delta E μ A = M.delta E μ A) ∧ ∀ A,
    ((T.hashed Y).system n asked).pseudorandom E μ A = (hashed (T.system n asked) Y id named).pseudorandom E μ A
/-- **Part (a) for schemes.** -/
def SchemePseudorandom : Prop := ∀ (Q Y : Type) (R : Q → Type) (S : Scheme Q R) (U : S.Users) (E : Env Q R) (μ : PMF Y)
  (M : (S.system U).Sim) η k (ε : ℝ) (A : ((S.hashed Y).system U).Player Prop) j q d h, M.Still η k → Tabled E all → 0 ≤ ε →
  (∀ e, Spread (η e) ε) → (∀ i, Counted Sum.isLeft onHash j q d h (A i)) →
  (toScheme (simulator id named M η)).Still (fun _ => μ) (max k 3) ∧
  (toScheme (simulator id named M η)).delta (world E _ μ) (fun _ => μ) A ≤
    M.delta E η ((toValues id named μ).run A) + √(work (j * q) d h * ε) + E.Pr ((M.game η).run (fun k => pure (¬ Injective k)) ())

/-! ## Unbiasability -/
section Bias
variable {S : Verifier Q R} {Y N : Type} {m : ℕ} (μ : PMF Y)
abbrev Point (S : Verifier Q R) := (S.PK × S.In) × S.Out
/-- **The reduction of (f)** holds H′, draws the inputs, and lists the owner's claims. -/
def toClaims (χ : PMF (Fin m → S.In)) : Layer Unit ((S.hashed Y).Fixes m N) (Fin m → Option S.Proof) Unit R (List S.Claim) :=
  let c := (S.hashed Y).late (N := N) χ fun _ _ => pure False
  ⟨c.σ, Point S, fun _ => Y, fun _ => μ, c.first, c.host, fun p s =>
    pure (Option.elim s [] fun f => (List.finRange m).filterMap fun i => (p i).map (f.1.1 i, f.2 i, ·))⟩
/-- A reduction that holds H′ and maps the attacker's output. -/
def holding {β : Type} (f : α → β) : Layer Unit (Hash R (Point S) Y) α Unit R β :=
  ⟨Unit, Point S, fun _ => Y, fun _ => μ, fun _ => pure ((), ()), fun x _ => (·, ()) <$> call x, fun c _ => pure (f c)⟩
end Bias
/-- **Part (f).** T pins the value and does not read H′. No input is among the late ones with a chance above ε. For inputs of min-entropy h, that is 2^-h for one input under all keys, and m 2^-h for an independent input for each key. -/
def Late : Prop := ∀ (Q Y N : Type) (R : Q → Type) (S : Verifier Q R) (E : Env Q R) (μ : PMF Y) (T : S.Truth) (m : ℕ)
  (χ : PMF (Fin m → S.In)) want (A : (S.hashed Y).Owner m N) (ε : ℝ) j q d h, Tabled E all → 0 ≤ ε →
  (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ ε) → Counted Sum.isLeft onHash j q d h (A ()) →
  (S.hashed Y).steers (world E _ μ) χ want A ≤ (S.hashed Y).allowed (world E _ μ) χ want A μ +
    S.wrong E T ((toClaims μ χ).run A) + √(work (j * q) d h * ε)
/-- **Part (g).** Each target set has chance at most p. The value need not be pinned. -/
def Chosen : Prop := ∀ (Q Y : Type) (R : Q → Type) (S : Verifier Q R) (E : Env Q R) (μ : PMF Y)
  (target : S.PK → S.In → Set Y) (A : Unit → Prog _ (Hash R (Point S) Y) S.Claim) (p : ℝ) j q d h, Tabled E all → 0 ≤ p →
  (∀ k x, Core.mass μ (target k x) ≤ p) → Counted all Sum.isRight j q d h (A ()) →
  (S.hashed Y).hits (world E _ μ) target A ≤ work (j * q) d (h + 1) * p
/-- A fork or a wrong output of the hashed verifier is one of the values. -/
def Forks : Prop := ∀ (Q Y : Type) (R : Q → Type) (S : Verifier Q R) (E : Env Q R) (μ : PMF Y),
  Tabled E all → (∀ A, (S.hashed Y).forks (world E _ μ) A ≤ S.forks E ((holding μ id).run A)) ∧
  ∀ (T : S.Truth) A, (S.hashed Y).wrong (world E _ μ) (T.hashed Y) A ≤ S.wrong E T ((holding μ id).run A)
/-- These reductions keep a quantum owner's slots and layers, and add no call. -/
def BiasLifts : Prop := ∀ (Q Y N α β : Type) (R : Q → Type) (S : Verifier Q R) (μ : PMF Y) (m : ℕ) q d h,
  let mark : Q ⊕ Point S → Bool := Sum.elim all fun _ => true
  (∀ χ (A : Attacker Unit _ ((S.hashed Y).Fixes m N) (Fin m → Option S.Proof)), A.Caps Sum.isLeft 1 q d h →
    let L := toClaims μ χ; Counted Sum.isLeft onHash 1 q d h (A.shadow ()) ∧ (A.through L).Within mark (Law.Plain mark · 1) q d h ∧
      Same (L.run A.shadow ()) (aside L.ν ((A.through L).shadow ()))) ∧
  ∀ (f : α → β) (A : Attacker Unit _ (Hash R (Point S) Y) α), A.Caps all 1 q d h →
    let L := holding μ f; Counted all Sum.isRight 1 q d h (A.shadow ()) ∧ (A.through L).Within mark (Law.Plain mark · 1) q d h ∧
      Same (L.run A.shadow ()) (aside L.ν ((A.through L).shadow ()))
end Vrf.Qrom.Normal
