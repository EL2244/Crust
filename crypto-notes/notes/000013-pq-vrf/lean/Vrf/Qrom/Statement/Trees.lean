import Vrf.Qrom.Statement.Superposed
import Vrf.Qrom.Statement.Played
import Vrf.Vole.Statement.QuantumHide
/-! # Proofs in superposition (the term √(W/N), for N seeds)

A system S of values gets a further peek, which runs the prover of Vrf.Vole on an input outside B. A layer with private tables
plays these proofs and the hashes from S alone. It answers each call from the value of one input, so it keeps superposition.

The bound has the smaller terms of WholeRuns. The chance that some statement is false, or that the
test of a witness errs, is a term (`flawed`). The inputs outside B form a finite set. A relation on the circuit of AES is false of
an ideal cipher, where `flawed` is near 1. So for AES these claims apply at AES itself, where Adv_sup is an assumption. -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Quantum Vrf.Core Function Fintype
open Common hiding right
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt)
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} {S : System Q R} {Sh : Shape} {Rl : Rel Sh.K Sh.Wit Sh.Pad}

/-! ## What is proved -/
/-- Routines on the oracles and the peeks of S, and their run in the real game. -/
abbrev Looks (S : System Q R) := Prog (Q ⊕ S.Peek) (Two R S.Seen)
def truly (k : S.Pub) (s : S.σ) (p : Looks S α) : Prog Q R α := p.via fun | .inl x => call x | .inr p => S.peek k p s
/-- The inputs C outside B. `look` reads the value of an input, with any hash that the statement holds. `test` gives the witness
for a right guess at it, from a peek or by evaluating the relation. -/
structure Subject (S : System Q R) (Rl : Rel Sh.K Sh.Wit Sh.Pad) where
  (C Val : Type) [fin : Fintype C] (look : S.Pub → C → Looks S Val) (st : S.Pub → C → Val → Rl.St) (say : Rl.St → Rl.Say)
  (wit : S.σ → C → Val → Bits Sh.Wit) (test : S.Pub → C → Val → Bits Sh.Label → Looks S (Option (Bits Sh.Wit)))
attribute [instance] Subject.fin
variable (X : Subject S Rl)
/-- A statement names its input, both routines make at most t calls, outputs and peeks draw nothing, and acts change no peek
and no witness. -/
structure Subject.Fair (t : ℕ) : Prop where
  apart : ∀ k c c' v v', X.st k c v = X.st k c' v' → c = c'
  look : ∀ k c, Law.Plain all (X.look k c) t
  test : ∀ k c v δ, Law.Plain all (X.test k c v δ) t
  output : ∀ k e s, NoDraw (S.output k e s)
  peek : ∀ k p s, NoDraw (S.peek k p s)
  keeps : ∀ k a s, Leaves (fun r => (∀ p, S.peek k p r.2 = S.peek k p s) ∧ X.wit r.2 = X.wit s) (S.act k a s)
/-- Some statement is false, or there are labels (residue masks) and some witness is zero or some test errs. -/
def Subject.flawed : Prog Q R Prop := do
  let (k, s) ← S.start
  let v ← Vole.all fun c => truly k s (X.look k c)
  let u ← Vole.all fun y : X.C × Bits Sh.Label => truly k s (X.test k y.1 (v y.1) y.2)
  pure <| ¬ ∀ c, let w := X.wit s c (v c); Rl.Holds (X.st k c (v c), X.say (X.st k c (v c))) w ∧
    (Nonempty Sh.E → Sh.cut w ≠ 0 ∧ ∀ δ, u (c, δ) = if Sh.cut w = δ then some w else none)

/-! ## The prover and its simulator -/
/-- A proof system with keys for the prover's coins, and the statement that a point names. -/
structure Prover (Rl : Rel Sh.K Sh.Wit Sh.Pad) {Z : Type} (V : Z → Type) where
  (O : Ops Rl Z V) (F : Faker O) (T : O.Tells F) (ν : (z : Z) → PMF (V z)) (K : Type) (keys : PMF K)
  (prove : K → Rl.St × Rl.Say → Bits Sh.Wit → Prog Z V (Option (Proof O))) (names : Z → Rl.St → Prop)
variable (Γ : Prover Rl V)
/-- All draws of the simulator for one proof, and its steps (Ops.keep) on these draws. -/
abbrev Prover.Cell := Γ.F.Plan × Option Γ.O.T.Open × Sh.Draws × Sh.Left
def Prover.cell : PMF Γ.Cell := Γ.F.plan.bind fun plan =>
  ((Γ.F.found plan).elim (.pure none) fun y => (Γ.F.opening y.2).map some).bind fun o => (unif _).map (plan, o, ·)
def Prover.kept (x : Rl.St × Rl.Say) (r : Γ.Cell) : Prog Z V (Option (Γ.O.Kept Γ.F)) := do
  let sent ← Γ.O.nonce; let σ ← Γ.O.salt x.1 sent
  let (some (i, c), some o) := (Γ.F.found r.1, r.2.1) | pure none
  let some s ← Γ.O.T.regrow σ c o | pure none
  pure (some ⟨x, sent, σ, r.1, i, c, o, r.2.2.1, r.2.2.2, ← Γ.O.look x σ c s r.2.2.1⟩)
/-- **The real system.** A further peek runs the prover on the true value and witness. -/
@[reducible] def proved : System (Q ⊕ Z) (Two R V) := { S with
  σ := S.σ × Γ.K, Peek := S.Peek ⊕ X.C, Seen := Two S.Seen fun _ => Option (Proof Γ.O),
  start := do let y ← left S.start; pure (y.1, y.2, ← sample Γ.keys),
  output := fun k e s => left (S.output k e s.1), act := fun k a s => (fun r => (r.1, r.2, s.2)) <$> left (S.act k a s.1),
  peek := fun k => fun
    | .inl p, s => left (S.peek k p s.1)
    | .inr c, s => do
      let v ← left (truly k s.1 (X.look k c)); right (Γ.prove s.2 (X.st k c v, X.say (X.st k c v)) (X.wit s.1 c v)) }
/-- The hashes, and one cell of draws for each input. -/
abbrev Own : Z ⊕ X.C → Type := Two V fun _ => Γ.Cell
/-- A simulated hash or proof. It reads one value, one cell, and the hashes of one simulated proof. A hash that names no
statement is passed on, and the others are answered as Tells.query does for that one proof. -/
def answers (k : S.Pub) :
    (c : Z ⊕ X.C) → Prog _ (Two (Two R S.Seen) (Own X Γ)) (Two V (fun _ => Option (Proof Γ.O)) c) :=
  let entry (c v) := do right (left (Γ.kept (X.st k c v, X.say (X.st k c v)) (← right (right (call (R := fun _ => Γ.Cell) c)))))
  fun
  | .inr c => do Option.map (·.proof) <$> entry c (← left (X.look k c))
  | .inl z => if h : ∃ c v, Γ.names z (X.st k c v) then do
      let v ← left (X.look k h.choose)
      (Γ.T.query (RG := Nothing) [(X.st k h.choose v, ← entry h.choose v)] z).via fun
        | .other g => g.elim | .hash z => right (left (call z)) | .said _ => pure none | .test _ δ => left (X.test k h.choose v δ)
    else right (left (call z))
/-- **The reduction** plays against the values. Its first step makes no call. -/
def nearby : Layer S.Pub (Two (Two R V) (proved X Γ).Reply) Prop S.Pub (Two R S.Reply) Prop :=
  let ask (c : S.Ask) : Prog _ (Two (Two R S.Reply) (Own X Γ)) (S.Reply c) := left (right (call c))
  let run (k c) := (answers X Γ k c).via fun
    | .inl (.inl x) => left (left (call x)) | .inl (.inr p) => ask (.peek p) | .inr z => right (call z)
  ⟨S.Pub, _, Own X Γ, fun | .inl z => Γ.ν z | .inr _ => Γ.cell, fun k => pure (k, k), fun c k => (·, k) <$> match c with
    | .inl (.inl x) => left (left (call x))
    | .inl (.inr z) => run k (.inl z)
    | .inr (.output e) => ask (.output e)
    | .inr (.act a) => ask (.act a)
    | .inr (.peek (.inl p)) => ask (.peek p)
    | .inr (.peek (.inr c)) => run k (.inr c), fun a _ => pure a⟩
/-- **The simulator** for the system with proofs, made from a simulator M for the values. -/
def simulator (M : S.Sim) : (proved X Γ).Sim :=
  let W : M.Z ⊕ X.C → Type := Two M.V fun _ => Γ.Cell
  let up {β : Type} (p : S.Reads M.V β) : (proved X Γ).Reads W β := p.via fun
    | .inl (.inl x) => left (left (left (call x))) | .inl (.inr z) => left (right (left (call z)))
    | .inr e => right (call (R := fun _ => Option S.Out) e)
  let run (t : S.Pub × M.τ) (c) := (answers X Γ t.1 c).via fun
    | .inl (.inl x) => Prod.fst <$> up (M.oracle x t.2) | .inl (.inr p) => up (M.peek p t.2)
    | .inr (.inl z) => left (left (right (call z))) | .inr (.inr c) => left (right (right (call (R := fun _ => Γ.Cell) c)))
  { τ := S.Pub × M.τ, Z := _, V := W, ν := fun | .inl z => M.ν z | .inr _ => Γ.cell,
    start := (fun y => (y.1, y)) <$> up M.start,
    oracle := fun | .inl x, t => (fun r => (r.1, t.1, r.2)) <$> up (M.oracle x t.2) | .inr z, t => (·, t) <$> run t (.inl z),
    defined := fun e t => up (M.defined e t.2),
    agrees := fun a t => (fun r => (r.1, t.1, r.2)) <$> up (M.agrees a t.2),
    act := fun a b t => (fun r => (r.1, t.1, r.2)) <$> up (M.act a b t.2),
    peek := fun | .inl p, t => up (M.peek p t.2) | .inr c, t => run t (.inr c),
    keeps := fun a t => Hop.leaves_bind (leaves_via (M.keeps a t.2) _) fun _ h => Hop.leaves_bind (leaves_via h _) fun _ h => h }

/-! ## One hash tree and a running transcript -/
section Tree
variable (F : Whole) (e : Vole.Script (S := F.S) F.R F.z.Salt ↪ F.z.D) {U : Type} [Fintype U] (owner : F.R.St → U)
/-- The prover and the simulator of WholeRuns, with a key for each user. A label names the statement in its salt, and a
counter the statement in its transcript. -/
def whole : Prover (Sh := F.S) F.R (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) :=
  let C := Vole.running (S := F.S) F.R F.X e; let K := Vole.wholeFaker F.G F.z F.tree F.cap C e rfl F.sa F.co
  { O := Vole.wholeOps F.G F.z F.tree F.cap C F.sa F.co, F := K, T := Vole.hashedTells K ⟨fun _ _ => none, fun _ _ _ => none⟩,
    ν := Pt.law, K := U → F.z.Key, keys := unif _, prove := fun κ x => Vole.rekeyed (κ (owner x.1)) x,
    names := fun
      | .label σ .., s => ∃ d r, F.sa = .direct d ∧ σ = d (s, r)
      | .grind h _, s | .delta h _, s => ∃ u, h = e u ∧ u.1.1 = s
      | _, _ => False }
/-- Each hash takes the statement, and coins are hashes under a key. -/
def Form : Prop := F.Fine ∧ F.sa matches .direct _ ∧ F.co matches .keyed ..
/-- The bound of WholeRuns for n proofs. It is √(W/N) for N seeds, up to the chance that no counter serves and the terms for
commitments and keys. -/
def price (W n : ℝ) : ℝ := let stuck := (whole F e owner).F.stuck
  √(W * (max (1 / card F.Seed : ℝ) (1 / card F.Com ^ F.G.τ) + stuck)) + 2 * (n * stuck) + √(W / card F.z.Key)
end Tree

/-- Real proofs against the reduction. W counts the attacker's calls of the hashes of the proof system alone. -/
def Simulated : Prop := ∀ (Q U : Type) [Fintype U] (R : Q → Type) (S : System Q R) (F : Whole) e (owner : _ → U)
  (X : Subject (Sh := F.S) S F.R) t (E : Env Q R) A (j q d h : ℕ), Form F → X.Fair t → Tabled E all →
  let Γ := whole F e owner; (∀ k, Counted open' onHash j q d h (A k)) →
  |(proved X Γ).real (beside E (.random Γ.ν)) A - S.real E ((nearby X Γ).run A)| ≤
    price F e owner (work (j * q) d h) (card X.C) + E.Pr X.flawed
/-- The reduction answers a call from at most 2 t + 1 calls to S and nv + 2 private values, with no draw and no trace. So it keeps
the slots and layers of a quantum attacker. -/
def Nearby : Prop := ∀ (Q U : Type) [Fintype U] (R : Q → Type) [∀ x, Nonempty (R x)] (S : System Q R) (F : Whole) e (owner : _ → U)
  (X : Subject (Sh := F.S) S F.R) t, Form F → X.Fair t → let L := nearby X (whole F e owner); let m := 2 * t + 1
  Law.Pointwise open' (Sum.elim open' all) (m + (Vole.nv F.S F.R + 2)) L.host ∧ ∀ A j q d h,
    (Played open' open' j q d h A → Played open' open' (j * m) q d (m * h) (L.run A)) ∧
    ∀ k, Counted open' open' j q d h (A k) → Counted open' open' (j * m) q d (m * h) (L.run A k)
/-- The ideal game of the simulator on A is the ideal game of M on the reduction. -/
def Ideal : Prop := ∀ (Q U : Type) [Fintype U] (R : Q → Type) (S : System Q R) (F : Whole) e (owner : _ → U)
  (X : Subject (Sh := F.S) S F.R) t (M : S.Sim) η k, Form F → X.Fair t → M.Still η k → let Γ := whole F e owner
  (simulator X Γ M).Still η ((2 * t + 1) * k + (Vole.nv F.S F.R + 2)) ∧ ∀ (E : Env Q R) A, Tabled E all →
    (beside E (.random Γ.ν)).Pr (((simulator X Γ M).game η).run A ()) = E.Pr ((M.game η).run ((nearby X Γ).run A) ())
/-- The calls of H′ and of the hashes of the proof system. -/
def hashes {P M : Type} : ((Q ⊕ Z) ⊕ P) ⊕ M → Bool | .inl (.inl (.inr _)) | .inl (.inr _) => true | _ => false
/-- **Requests in superposition, with proofs.** True outputs on B, which never open, against random ones. The two terms M.delta are Adv_sup, at programs
that keep the attacker's slots and layers. -/
def Page : Prop := ∀ (Q U J Y En : Type) [Fintype U] [Finite J] [Finite En] (R : Q → Type) (S : System Q R) [Finite S.Out]
  (F : Whole) e (owner : _ → U) (X : Subject (Sh := F.S) S F.R) t (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
  (M : S.Sim) η k (E : Env Q R) (ε : ℝ) (j q d h : ℕ), Form F → X.Fair t → M.Still η k → (∀ c t, NoDraw (M.defined c t)) →
  (∀ l c, ¬ S.opens l c) → Tabled E all → 0 ≤ ε → (∀ c, Spread (η c) ε) →
  let Γ := whole F e owner; let P := proved X Γ; let E' := beside E (.random Γ.ν); let W := work (j * q) d h; let m := 2 * t + 1
  ∀ A : (hashed P Y cell name).Player Prop,
  let B₀ := (toValues (S := P) cell name μ).run A; let B₁ := (toRandom (S := P) cell name μ).run A; let L := nearby X Γ
  ((∀ i, Counted open' hashes j q d h (A i)) → |(hashed P Y cell name).real (world E' _ μ) A - P.real E' B₁| ≤
    2 * (price F e owner W (card X.C) + E.Pr X.flawed) + √(W * ε) + clash name M E η +
      M.delta E η (L.run B₀) + M.delta E η (L.run B₁)) ∧
  ∀ i, Counted open' open' j q d h (A i) →
    Counted open' open' (j * m) q d (m * h) (L.run B₀ i) ∧ Counted open' open' (j * m) q d (m * h) (L.run B₁ i)
end Vrf.Qrom.Normal.Trees
