import Common.Oracle
/-! # Proof systems on random oracles

One interface for the non-interactive proofs inside the symmetric designs. A system has oracles of its own (`Z`, `V`), and
its relation is plain: values of other oracles stand in the statement. An adversary may also make other calls (`G`), which
every game passes on. So each game is a program on `G ⊕ Z`, and an advantage is taken in an environment for these calls.

The simulator and the extractor are parts of the system. Time is not counted, so a theorem for any system says something
on cost only at a named one. The simulator programs points and passes other queries on, so that a quantum adversary can
enter `zk`, `sound` and `simSound` as its shadow. `slack`, `ext` and `simExt` read lists of queries, and are classical. -/
noncomputable section
namespace Vrf.Nizk
open Classical Common

/-- Queries with their answers, the newest first. -/
abbrev Log {Z : Type} (V : Z → Type) := List (Σ z, V z)
/-- The program with the list of its calls put before `L`. -/
def record {Z α : Type} {V : Z → Type} (p : Prog Z V α) (L : Log V) : Prog Z V (α × Log V) :=
  p.serve (fun z L => (fun v => (v, ⟨z, v⟩ :: L)) <$> call z) L

/-- A proof system for `rel` with proofs in `P`. The prover may give up. -/
structure System {S W Z : Type} (rel : S → W → Prop) (V : Z → Type) (P K : Type) where
  prove : S → W → Prog Z V (Option P)
  verify : S → P → Prog Z V Bool
  /-- The prover may be run with one witness only for each statement, as when its coins are a hash of the witness. -/
  once : Prop
  /-- Statements that the hashes do not tell apart, as when a statement carries the prover's further messages. -/
  same : S → S → Prop := Eq
  (σ : Type) (start : σ)
  /-- The points that the simulator has programmed. -/
  set : σ → (z : Z) → Option (V z)
  simulate : S → σ → Prog Z V (Option P × σ)
  /-- The part of a witness that must be hard to guess, and the guesses at it that a query with its answer stands for, each with the
  statement of its proof. A system that is zero knowledge outright lists no guess. -/
  (secret : W → K) (guess : σ → (Σ z, V z) → List (S × K))
  /-- The extractor reads the queries to the oracle itself, by the adversary, the simulator and the verifier. -/
  extract : Log V → S → P → Option W

variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}
/-- Calls of an adversary against zero knowledge. -/
inductive Ask (G Z S W : Type) | other (g : G) | hash (z : Z) | prove (s : S) (w : W)
abbrev Ask.Reply (RG : G → Type) (V : Z → Type) (P : Type) : Ask G Z S W → Type
  | .other g => RG g | .hash z => V z | .prove .. => Option P
/-- Calls in the simulated world. `simulate` takes any statement, true or false. `check` returns the verdict and the
extractor's output. `guesses` returns the guesses of all queries so far. -/
inductive Try (G Z S P : Type) | other (g : G) | hash (z : Z) | simulate (s : S) | check (s : S) (π : P) | guesses
abbrev Try.Reply (RG : G → Type) (V : Z → Type) (W K : Type) : Try G Z S P → Type
  | .other g => RG g | .hash z => V z | .simulate _ => Option P | .check .. => Bool × Option W | .guesses => List (S × K)
abbrev World (RG : G → Type) (V : Z → Type) := Prog (G ⊕ Z) (Two RG V)
abbrev Asker (RG : G → Type) (V : Z → Type) (S W P : Type) := Prog (Ask G Z S W) (Ask.Reply RG V P)
abbrev Trier (RG : G → Type) (V : Z → Type) (S W P K : Type) := Prog (Try G Z S P) (Try.Reply RG V W K)
/-- Code of the system, run on its oracles. -/
def own (p : Prog Z V α) : World RG V α := p.via fun z => call (Sum.inr z)

namespace System
variable (Γ : System rel V P K)
/-- A request is served if it holds a witness, and no other witness came with the statement where that is barred. -/
def Admits (L : List (S × W)) (s : S) (w : W) : Prop := rel s w ∧ (Γ.once → ∀ x ∈ L, Γ.same x.1 s → x = (s, w))
/-- The real world. The state lists the requests that were served, and a refusal is `none`. -/
def realHost : (c : Ask G Z S W) → List (S × W) → World RG V (c.Reply RG V P × List (S × W))
  | .other g, L => (·, L) <$> call (Sum.inl g)
  | .hash z, L => (·, L) <$> call (Sum.inr z)
  | .prove s w, L => if Γ.Admits L s w then (·, (s, w) :: L) <$> own (Γ.prove s w) else pure (none, L)
/-- The same requests, handed to the simulator without their witnesses. -/
def forgetHost : (c : Ask G Z S W) → List (S × W) → Trier RG V S W P K (c.Reply RG V P × List (S × W))
  | .other g, L => (·, L) <$> call (Try.other g)
  | .hash z, L => (·, L) <$> call (Try.hash z)
  | .prove s w, L => if Γ.Admits L s w then (·, (s, w) :: L) <$> call (Try.simulate s) else pure (none, L)
def real (B : Asker RG V S W P α) : World RG V α := Prod.fst <$> B.serve Γ.realHost []
def forget (B : Asker RG V S W P α) : Trier RG V S W P K (α × List (S × W)) := B.serve Γ.forgetHost []

/-- The state of the simulated world. `asked` holds the queries of the adversary and the verifier, and `log` those that reach
the oracle, with the simulator's. `lied`: a statement with no witness that was not yet simulated has been accepted.
`failed`: a statement that was not yet simulated has been accepted, and the extractor gave no witness for it. -/
structure State where
  (sim : Γ.σ) (simulated : List S) (asked : Log V) (log : Log V) (lied failed : Prop)
/-- A query in the simulated world, which is written down if `watch` is set. Without it, nothing is extracted or guessed. -/
def query (watch : Bool) (z : Z) (t : Γ.State) : Prog Z V (V z × Γ.State) :=
  match Γ.set t.sim z with
  | some v => pure (v, if watch then { t with asked := ⟨z, v⟩ :: t.asked } else t)
  | none => (fun v => (v, if watch then { t with asked := ⟨z, v⟩ :: t.asked, log := ⟨z, v⟩ :: t.log } else t)) <$> call z
def idealHost (watch : Bool) : (c : Try G Z S P) → Γ.State → World RG V (c.Reply RG V W K × Γ.State)
  | .other g, t => (·, t) <$> call (Sum.inl g)
  | .hash z, t => own (Γ.query watch z t)
  | .simulate s, t => (fun r => (r.1.1, { t with sim := r.1.2, simulated := s :: t.simulated, log := r.2 })) <$>
      own (record (Γ.simulate s t.sim) t.log)
  | .check s π, t => (fun r =>
      let w := if watch then Γ.extract r.2.log s π else none
      let new := r.1 = true ∧ ∀ s' ∈ t.simulated, ¬ Γ.same s' s
      ((r.1, w), { r.2 with lied := t.lied ∨ new ∧ ¬ ∃ w, rel s w, failed := t.failed ∨ new ∧ ¬ ∃ w' ∈ w, rel s w' })) <$>
      own ((Γ.verify s π).serve (Γ.query watch) t)
  | .guesses, t => pure (t.asked.flatMap (Γ.guess t.sim), t)
def ideal (watch : Bool) (X : Trier RG V S W P K α) : World RG V (α × Γ.State) :=
  X.serve (Γ.idealHost watch) ⟨Γ.start, [], [], [], False, False⟩
/-- `B` in the simulated world, which also accepts if a guess hits the secret of a request that was served. -/
def orGuessed (B : Asker RG V S W P Prop) : Trier RG V S W P K Prop := do
  let r ← Γ.forget B
  let l ← call Try.guesses
  pure (r.1 ∨ ∃ x ∈ r.2, (x.1, Γ.secret x.2) ∈ l)

/-! ## Advantages -/
variable (E : Env (G ⊕ Z) (Two RG V))
/-- An honest proof of a true statement is missing or is refused. -/
def incomplete (B : World RG V (S × W)) : ℝ := E.Pr do
  let x ← B
  let ok ← own (Γ.prove x.1 x.2 >>= fun π => π.elim (pure false) (Γ.verify x.1))
  pure (rel x.1 x.2 ∧ ok = false)
/-- Zero knowledge, for many proofs of statements chosen on the way. -/
def zk (B : Asker RG V S W P Prop) : ℝ := |E.Pr (Γ.real B) - E.Pr ((·.1.1) <$> Γ.ideal false (Γ.forget B))|
/-- Zero knowledge up to a right guess: the real chance, less the simulated chance of acceptance or a right guess. The
other side follows from the adversary that returns the opposite. -/
def slack (B : Asker RG V S W P Prop) : ℝ := E.Pr (Γ.real B) - E.Pr (Prod.fst <$> Γ.ideal true (Γ.orGuessed B))
/-- Soundness. -/
def sound (B : World RG V (S × P)) : ℝ := E.Pr do
  let x ← B
  let ok ← own (Γ.verify x.1 x.2)
  pure (ok = true ∧ ¬ ∃ w, rel x.1 w)
/-- Soundness beside simulated proofs of other statements, for many checks. -/
def simSound (X : Trier RG V S W P K α) : ℝ := E.Pr ((·.2.lied) <$> Γ.ideal false X)
/-- Online extraction beside simulated proofs of other statements, for many checks. -/
def simExt (X : Trier RG V S W P K α) : ℝ := E.Pr ((·.2.failed) <$> Γ.ideal true X)
/-- A program that asks for no proof, in the simulated world. -/
def plain (B : World RG V α) : Trier RG V S W P K α :=
  B.via fun | .inl g => call (Try.other g) | .inr z => call (Try.hash z)
/-- Online extraction for one proof, with nothing simulated. -/
def ext (B : World RG V (S × P)) : ℝ := Γ.simExt E (plain B >>= fun x => call (Try.check x.1 x.2))

/-! ## Counts and bounds -/
/-- Each statement is the same as itself, nothing is programmed at first, the verifier draws nothing, a query stands for at most `t` guesses, and the prover, the
verifier and the simulator make at most `np`, `nv` and `ns` calls. -/
structure Lawful (t np nv ns : ℕ) : Prop where
  refl : ∀ s, Γ.same s s
  start : ∀ z, Γ.set Γ.start z = none
  plain : ∀ s π, NoDraw (Γ.verify s π)
  guesses : ∀ u z, (Γ.guess u z).length ≤ t
  prove : ∀ s w, Law.Calls (fun _ => true) (Γ.prove s w) np
  verify : ∀ s π, Law.Calls (fun _ => true) (Γ.verify s π) nv
  simulate : ∀ s u, Law.Calls (fun _ => true) (Γ.simulate s u) ns
end System
/-- At most `q` queries and `n` requests for proofs. -/
def Asker.Fits (B : Asker RG V S W P α) (q n : ℕ) : Prop :=
  Law.Calls (· matches .hash _) B q ∧ Law.Calls (· matches .prove ..) B n
/-- At most `q` queries, `n` simulated proofs and `m` checks. -/
def Trier.Fits (X : Trier RG V S W P K α) (q n m : ℕ) : Prop :=
  Law.Calls (· matches .hash _) X q ∧ Law.Calls (· matches .simulate _) X n ∧ Law.Calls (· matches .check ..) X m
/-- Any environment for the other calls, and beside it the system's oracles, random with the distributions `ν`. -/
def rom (E : Env G RG) (ν : (z : Z) → PMF (V z)) : Env (G ⊕ Z) (Two RG V) where
  σ := E.σ × ((z : Z) → Option (V z))
  start := E.start.map (·, fun _ => none)
  answer
    | .inl g, u => (E.answer g u.1).map fun r => (r.1, r.2, u.2)
    | .inr z, u => ((Env.random ν).answer z u.2).map fun r => (r.1, u.1, r.2)
namespace System
variable (Γ : System rel V P K) (ν : (z : Z) → PMF (V z))
/-! Bounds on all classical adversaries, for systems that rest on their oracles alone. -/
def Complete (ε : ℕ → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : World RG V (S × W)) q,
  Law.Calls Sum.isRight B q → Γ.incomplete (rom E ν) B ≤ ε q
def Hides (ε : ℕ → ℕ → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : Asker RG V S W P Prop) q n,
  B.Fits q n → Γ.slack (rom E ν) B ≤ ε q n
def Sound (ε : ℕ → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : World RG V (S × P)) q,
  Law.Calls Sum.isRight B q → Γ.sound (rom E ν) B ≤ ε q
def SimSound (ε : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ (G α : Type) (RG : G → Type) (E : Env G RG) (X : Trier RG V S W P K α) q n m,
  X.Fits q n m → Γ.simSound (rom E ν) X ≤ ε q n m
def Extracts (ε : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ (G α : Type) (RG : G → Type) (E : Env G RG) (X : Trier RG V S W P K α) q n m,
  X.Fits q n m → Γ.simExt (rom E ν) X ≤ ε q n m
end System
end Vrf.Nizk
