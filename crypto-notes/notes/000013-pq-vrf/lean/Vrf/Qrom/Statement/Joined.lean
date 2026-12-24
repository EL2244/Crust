import Vrf.Qrom.Statement.Inner
import Vrf.Qrom.Statement.Superposed
/-! # How the parts of the normal form join

Part (a) asks for one simulator of values and proofs. `Proofs` joins a simulator of proofs to Adv_prf on values alone, which (d) bounds.
`Outside` carries Adv_prf to Adv_sup. `Lowers` moves a reduction's private oracles beside the system, and Statement/BothHashes.lean
moves them below the inner hash, so that the reduction enters (d) and (e) as an attacker, where routines of two calls are first
unrolled (Quantum.Unrolls). -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} (S : System Q R)

/-! ## Simulated proofs -/
/-- The system with no acts. Its peeks are the tests that a simulator may need. -/
@[reducible] def quiet : System Q R := { S with
  Act := Empty, Ans := Nothing, act := fun _ a => a.elim, done := fun _ _ => true, opens := fun _ _ => False }
/-- Code on oracles, tests and private tables, and code that also reads values at open entries. -/
abbrev Tools (V : Z → Type) := Prog ((Q ⊕ S.Peek) ⊕ Z) (Two (Two R S.Seen) V)
abbrev Told (V : Z → Type) := Prog (((Q ⊕ S.Peek) ⊕ Z) ⊕ S.Entry) (Two (Two (Two R S.Seen) V) fun _ => Option S.Out)
/-- A simulator of acts with no secret. It reads values as it acts, and answers oracle calls with no trace. -/
structure Prover where
  (τ Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (start : S.Pub → Tools S V τ) (oracle : (x : Q) → τ → Tools S V (R x))
  (agrees : S.Act → τ → Told S V (Bool × τ)) (act : (a : S.Act) → Bool → τ → Told S V (S.Ans a × τ))
  keeps : ∀ a t, Leaves (fun b => Leaves (fun r => S.done a r.1 = b.1) (act a b.1 b.2)) (agrees a t)
theorem leaves_serve {G σ : Type} {RG : G → Type} {T : α → Prop} {p : Prog Q R α} (h : Leaves T p)
    (f : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) : Leaves (fun r => T r.1) (p.serve f s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r.1 (h r.1) r.2
variable {S} (P : Prover S)
/-- The game on S, played against the values alone. -/
def Prover.layer : Layer S.Pub (Two R S.Reply) Prop S.Pub (Two R (quiet S).Reply) Prop :=
  let ask (c : (quiet S).Ask) : Prog _ (Two (Two R (quiet S).Reply) P.V) ((quiet S).Reply c) := left (right (call c))
  let tools : (c : (Q ⊕ S.Peek) ⊕ P.Z) → Prog _ (Two (Two R (quiet S).Reply) P.V) (Two (Two R S.Seen) P.V c)
    | .inl (.inl x) => left (left (call x)) | .inl (.inr p) => ask (.peek p) | .inr z => right (call z)
  let told {β : Type} (l : List (S.Act × Bool)) (p : Told S P.V β) := p.via fun
    | .inl c => tools c | .inr e => if System.Opened l e then ask (.output e) else pure none
  ⟨P.τ × List (S.Act × Bool), P.Z, P.V, P.ν, fun k => (fun t => (k, t, [])) <$> (P.start k).via tools, fun
    | .inl x, s => (·, s) <$> (P.oracle x s.1).via tools
    | .inr (.output e), s => (·, s) <$> ask (.output e)
    | .inr (.peek p), s => (·, s) <$> ask (.peek p)
    | .inr (.act a), s => do
      let b ← told s.2 (P.agrees a s.1); let r ← told ((a, b.1) :: s.2) (P.act a b.1 b.2); pure (r.1, r.2, (a, b.1) :: s.2),
    fun a _ => pure a⟩
/-- The simulator for S that runs P on a simulator M of the values. -/
def Prover.on (M : (quiet S).Sim) : S.Sim :=
  let lift {β : Type} (p : (quiet S).Reads M.V β) : S.Reads (Two M.V P.V) β := p.via fun
    | .inl (.inl x) => left (left (call x)) | .inl (.inr z) => left (right (left (call z))) | .inr _ => pure none
  let tools : (c : (Q ⊕ S.Peek) ⊕ P.Z) → M.τ → S.Reads (Two M.V P.V) (Two (Two R S.Seen) P.V c × M.τ)
    | .inl (.inl x), t => lift (M.oracle x t) | .inl (.inr p), t => (·, t) <$> lift (M.peek p t)
    | .inr z, t => (·, t) <$> left (right (right (call z)))
  let told : (c : ((Q ⊕ S.Peek) ⊕ P.Z) ⊕ S.Entry) → M.τ →
      S.Reads (Two M.V P.V) (Two (Two (Two R S.Seen) P.V) (fun _ => Option S.Out) c × M.τ)
    | .inl c, t => tools c t
    | .inr e, t => do
      (← right (call (R := fun _ => Option S.Out) e)).elim (pure (none, t)) fun v =>
        (fun b => (if b then some v else none, t)) <$> lift (M.defined e t)
  { τ := P.τ × M.τ, Z := M.Z ⊕ P.Z, V := Two M.V P.V, ν := fun | .inl z => M.ν z | .inr z => P.ν z,
    start := do let y ← lift M.start; (y.1, ·) <$> (P.start y.1).serve tools y.2,
    oracle := fun x t => (fun r => (r.1, t.1, r.2)) <$> (P.oracle x t.1).serve tools t.2,
    defined := fun e t => lift (M.defined e t.2), peek := fun p t => lift (M.peek p t.2),
    agrees := fun a t => (fun r => (r.1.1, r.1.2, r.2)) <$> (P.agrees a t.1).serve told t.2,
    act := fun a b t => (fun r => (r.1.1, r.1.2, r.2)) <$> (P.act a b t.1).serve told t.2,
    keeps := fun a t => Hop.leaves_bind (leaves_serve (P.keeps a t.1) _ _) fun _ h =>
      Hop.leaves_bind (leaves_serve h _ _) fun _ h => h }
/-- **Proofs are simulated.** The advantage in (a) is at most the advantage against the simulation of acts plus Adv_prf. The layer asks
for values classically, and answers a query by max k 1 calls if P takes k. -/
def Proofs : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) (P : Prover S) (M : (quiet S).Sim) η k k',
  (∀ E A, Tabled E all → (P.on M).delta E η A ≤ |S.real E A - (quiet S).real E (P.layer.run A)| + M.delta E η (P.layer.run A)) ∧
  ((∀ x t, Law.Plain all (P.oracle x t) k) → Law.Pointwise S.mark (Sum.elim (quiet S).mark all) (max k 1) P.layer.host ∧
    (M.Still η k' → (P.on M).Still η (max k 1 * max k' 1))) ∧
  ∀ (T : Scheme Q R) U E (N : (silent (T.system U)).Sim) μ A,
    System.Sim.delta (S := quiet (T.system U)) E { N with } μ A = N.delta E μ A

/-! ## Values outside a set -/
variable (S) (B : Set S.Entry)
/-- The entries in B, with the other outputs as peeks. -/
@[reducible] def within : System Q R := { silent S with
  Entry := B, output := fun k e => S.output k e, opens := fun _ _ => False,
  Peek := {e // e ∉ B}, Seen := fun _ => Option S.Out, peek := fun k e => S.output k e }
def outputs (A : (within S B).Player α) : (silent S).Player α := fun k => (A k).via fun
  | .inl x => left (call x)
  | .inr (.output e) => right (call (R := (silent S).Reply) (.output e))
  | .inr (.peek e) => right (call (R := (silent S).Reply) (.output e))
/-- The simulator holds a table for the values outside B. -/
def fakedWithin (fake : Prog Q R S.Pub) (η : S.Entry → PMF S.Out) : (within S B).Sim :=
  { τ := Unit, Z := {e // e ∉ B}, V := fun _ => S.Out, ν := fun e => η e, start := (·, ()) <$> left (left fake),
    oracle := fun x _ => (·, ()) <$> left (left (call x)), defined := fun _ _ => pure true, agrees := fun a => a.elim,
    act := fun a => a.elim, peek := fun e _ => some <$> left (right (call (R := fun _ => S.Out) e)), keeps := fun a => a.elim }
/-- Adv_sup for B is Adv_prf with requests in superposition, so (d) bounds it. -/
def Outside : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) (B : Set S.Entry) fake η,
  (∀ E A, Tabled E all → (fakedWithin S B fake η).delta E (fun e => η e) A = (faked S fake).delta E η (outputs S B A)) ∧
  (fakedWithin S B fake η).Still (fun e => η e) 1 ∧ (faked S fake).Still η 1

/-! ## Private oracles -/
/-- The system beside further oracles, which it does not read, and a program with such oracles as its player. -/
@[reducible] def besides (V : Z → Type) : System (Q ⊕ Z) (Two R V) := { S with
  start := left S.start, output := fun k e s => left (S.output k e s), act := fun k a s => left (S.act k a s),
  peek := fun k p s => left (S.peek k p s) }
def lowered {M : Type} {RM : M → Type} (p : Prog ((Q ⊕ M) ⊕ Z) (Two (Two R RM) V) α) : Prog ((Q ⊕ Z) ⊕ M) (Two (Two R V) RM) α := p.via fun
  | .inl (.inl x) => left (left (call x)) | .inl (.inr m) => right (call m) | .inr z => left (right (call z))
/-- Chances and Adv_prf stay. -/
def Lowers : Prop := ∀ (Q Z α : Type) (R : Q → Type) (V : Z → Type) (S : System Q R) (E : Env Q R) (ν : (z : Z) → PMF (V z)),
  Tabled E all → let E' := beside E (.random ν)
  (∀ (win : S.Goal α) (p : S.Pub → _), S.chance E win (fun k => aside ν (p k)) =
    (besides S V).chance E' (fun a s => left (win a s)) fun k => lowered (p k)) ∧
  ∀ fake η (p : S.Pub → _), (faked S fake).delta E η (fun k => aside ν (p k)) = (faked (besides S V) (left fake)).delta E' η fun k => lowered (p k)
end Vrf.Qrom.Normal
