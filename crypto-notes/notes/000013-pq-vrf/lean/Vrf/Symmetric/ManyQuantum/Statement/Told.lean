import Vrf.Symmetric.Statement.NamedQuantum
import Vrf.Symmetric.Many.Statement.Keys
/-! # Secrecy of a frame against quantum queries, for many owners

The claims of Statement/QuantumSecrecy.lean and Statement/NamedQuantum.lean for m honest owners. No term takes the factor m, but
for the chance that a key is bad or two public keys are equal. The simulator of proofs is any host with tests. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Function Vole Qrom
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
variable {G Z Y α : Type} {RG : G → Type} {V : Z → Type}
namespace Told
variable (D : Told RG V)
/-- A simulator of proofs: its answers to queries, which leave no trace, and to requests. -/
structure Mimic where
  (σ : Type) (start : σ) (query : σ → (z : Z) → Prober D.R RG V (V z)) (prove : D.R.St → σ → Prober D.R RG V (Option (Proof D.O) × σ))
/-- The simulator of Vole/Statement/QuantumHide.lean. -/
@[reducible] def tells : D.Mimic := ⟨D.Kept, [], D.T.query, fun s => D.T.host D.once (.prove s ())⟩
variable {D} (X : D.Mimic)
def Mimic.host : (c : Ask G Z D.R.St Unit) → X.σ → Prober D.R RG V (c.Reply RG V (Proof D.O) × X.σ)
  | .other g, l => (·, l) <$> call (R := Probe.Reply D.R RG V) (.other g)
  | .hash z, l => (·, l) <$> X.query l z
  | .prove s _, l => X.prove s l
def Mimic.run (p : Asker RG V D.R.St Unit (Proof D.O) α) : Prober D.R RG V α := Prod.fst <$> p.serve X.host X.start
/-- A query makes one test and one call of a hash at most. A request calls the hashes, and asks for the messages of its statement. -/
structure Mimic.Ok : Prop where
  query : ∀ l z, Reads (fun c => c matches .test .. || c matches .hash _) (· matches .test ..) (X.query l z) 1 ∧
    Law.Calls (· matches .hash _) (X.query l z) 1
  prove : ∀ s l, Law.Calls (fun | .hash _ => false | .said s' => decide (s' ≠ s) | _ => true) (X.prove s l) 0
/-- The simulator is within ε of the provers, who have a key each, beside any tables on G. -/
def Mimic.Hides (ν : (z : Z) → PMF (V z)) (ε : (j q d h n : ℕ) → ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (owner : D.R.St → U) (E : Env G RG) (wit : Wits D.R RG) (p : Asker RG V D.R.St Unit (Proof D.O) Prop) j q d h n,
    Math.Steady E → wit.Valid → Plays j q d h n p →
    |(rom E ν).Pr (do let c ← sample (unif (U → D.C)); p.via (proving wit fun x => D.prover (c (owner x.1)) x)) -
      (rom E ν).Pr ((X.run p).via wit.answer)| ≤ ε j q d h n

variable (D) (m : ℕ)
abbrev users := D.scheme.lasting m false true
abbrev crowd := D.scheme.system (D.users m)
variable {D m}
section Hosts
variable {Q : Type} {A : Q → Type} (up : (c : G ⊕ Z) → Prog Q A (Two RG V c))
  (test : Fin m × Bits D.S.Label → Prog Q A (Option D.F.Key)) (pk : Fin m → D.F.PK)
/-- A test goes to the owner whose public key stands in the statement. -/
def reply : (c : Probe G Z D.R.St (Bits D.S.Label)) → Prog Q A (c.Reply D.R RG V)
  | .test s δ => D.answer up (fun δ => (holder pk (D.back s).pk).elim (pure none) fun i => test (i, δ)) (.test s δ)
  | c => D.answer up (fun _ => pure none) c
/-- An oracle call, and a proof for the entry e with the value y. -/
def Mimic.oracle : (c : G ⊕ Z) → X.σ → Prog Q A (Two RG V c)
  | .inl g, _ => up (.inl g)
  | .inr z, l => (X.query l z).via (reply up test pk)
def Mimic.proof (d : Fin m → D.F.D) (e : Fin m × D.F.In) (y : D.F.Val) (l : X.σ) : Prog Q A ((Option (D.F.Val × Proof D.O) × Unit) × X.σ) := do
  let t ← (left (D.F.claim (pk e.1) (d e.1) e.2 y)).via up
  (fun r => ((r.1.map (y, ·), ()), r.2)) <$> (X.prove (D.st t) l).via (reply up test pk)
end Hosts
/-- What is read for all keys. -/
def reads (pk : Fin m → D.F.PK) : World RG V (Fin m → D.F.D) := each m fun i => D.F.read (pk i)
variable (m)
abbrev Mimic.State := (Fin m → D.F.PK) × (Fin m → D.F.D) × X.σ
/-- **The teller** asks for values, simulates the proofs, and tests guesses at the offsets. -/
def Mimic.teller : Code (D.crowd m).Pub (Two (Two RG V) (D.crowd m).Reply) Prop (Fin m → D.F.PK)
    (Two (Two RG V) (D.F.keyed.testedAny m).Reply) Prop :=
  let up (c : G ⊕ Z) := left (R' := (D.F.keyed.testedAny m).Reply) (call c)
  let ask (c : (D.F.keyed.testedAny m).Ask) := right (R := Two RG V) (call c)
  { σ := X.State m
    first pk := do pure (pk, pk, ← left (reads pk), X.start)
    host
      | .inl c, s => (·, s) <$> X.oracle up (ask <| .peek ·) s.1 c s.2.2
      | .inr (.output e), s => (·, s) <$> ask (.output e)
      | .inr (.act (.prove i x _)), s => do
        let y ← ask (.output (i, x))
        (fun r => (r.1, s.1, s.2.1, r.2)) <$> X.proof up (ask <| .peek ·) s.1 s.2.1 (i, x) (y.getD D.y₀) s.2.2
      | .inr (.act (.corrupt _)), s => pure (none, s)
      | .inr (.peek p), _ => p.elim
    last a _ := pure a }
/-- **The simulator** shows independent public keys of law ω, reads the values that proofs open, and has every test fail. -/
def Mimic.sim (ω : PMF D.F.PK) : (D.crowd m).Sim :=
  let up (c : G ⊕ Z) : (D.crowd m).Reads Nothing _ := left (left (call c))
  { τ := X.State m, Z := Empty, V := Nothing, ν := fun _ => pure ()
    start := do let pk ← sample (each m fun _ => ω); pure (pk, pk, ← left (left (reads pk)), X.start)
    oracle c s := (·, s) <$> X.oracle up (fun _ => pure none) s.1 c s.2.2
    defined _ _ := pure true
    agrees | .prove .., s => pure (true, s) | .corrupt _, s => pure (false, s)
    act
      | .prove i x _, _, s => do
        let y ← right (call (R := fun _ => Option D.F.Val) (i, x))
        (fun r => (r.1, s.1, s.2.1, r.2)) <$> X.proof up (fun _ => pure none) s.1 s.2.1 (i, x) (y.getD D.y₀) s.2.2
      | .corrupt _, _, s => pure (none, s)
    keeps
      | .prove .., _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => Bool.or_true _
      | .corrupt _, _ => rfl }
variable (D) in
abbrev outputsAny (Y : Type) := (D.scheme.hashed Y).system (D.users m)
def Mimic.simulator (Y : Type) (ω : PMF D.F.PK) (η : PMF D.F.Val) : (D.outputsAny m Y).Sim :=
  Normal.toScheme (Normal.simulator id Normal.named (X.sim m ω) fun _ => η)
def Mimic.reduce (μ : PMF Y) (A : (D.outputsAny m Y).Player Prop) : (D.F.keyed.testedAny m).Player Prop :=
  (X.teller m).run ((Normal.toValues id Normal.named μ).run A)

/-! ## Hashes that see names -/
namespace Named
variable (N : D.Named)
abbrev users := N.scheme.lasting m false true
abbrev crowd := N.scheme.system (N.users m)
abbrev outputsAny (Y : Type) := (N.scheme.hashed Y).system (N.users m)
variable [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] {m}
/-- The oracles, with names and statements swapped for the data of the key that stands in them. -/
abbrev worldAny (pk : Fin m → D.F.PK) (d : Fin m → D.F.D) :=
  N.J.world (D.F.flips fun p => pure ((holder pk p).elim (Classical.arbitrary _) d))
variable (m)
/-- **The renamer** reads the data of each key once. -/
def renamerAny : Code (N.crowd m).Pub (Two (Two RG V) (N.crowd m).Reply) Prop (D.crowd m).Pub (Two (Two RG V) (D.crowd m).Reply) Prop :=
  let ask (c : (D.crowd m).Ask) := right (R := Two RG V) (call c)
  { σ := (Fin m → D.F.PK) × (Fin m → D.F.D)
    first k := (k, k, ·) <$> left (reads k)
    host
      | .inl c, s => (·, s) <$> left (N.worldAny s.1 s.2 c)
      | .inr (.output e), s => (·, s) <$> ask (.output e)
      | .inr (.act (.prove i x a)), s => (fun r => ((r.1.map (Prod.map id N.rc), ()), s)) <$> ask (.act (.prove i x a))
      | .inr (.act (.corrupt i)), s => (·, s) <$> ask (.act (.corrupt i))
      | .inr (.peek p), _ => p.elim
    last a _ := pure a }
/-- **The simulator,** behind the swap. -/
def simAny (ω : PMF D.F.PK) : (N.crowd m).Sim :=
  { τ := X.State m, Z := Empty, V := Nothing, ν := fun _ => pure (), start := (X.sim m ω).start
    oracle c s := (·, s) <$> (N.worldAny s.1 s.2.1 c).via fun c => Prod.fst <$> (X.sim m ω).oracle c s
    defined _ _ := pure true
    agrees | .prove .., s => pure (true, s) | .corrupt _, s => pure (false, s)
    act
      | .prove i x a, b, s => (fun r => ((r.1.1.map (Prod.map id N.rc), ()), r.2)) <$> (X.sim m ω).act (.prove i x a) b s
      | .corrupt _, _, s => pure (none, s)
    keeps | .prove .., _ => Hop.leaves_map _ fun _ => Bool.or_true _ | .corrupt _, _ => rfl }
def simulatorAny (Y : Type) (ω : PMF D.F.PK) (η : PMF D.F.Val) : (N.outputsAny m Y).Sim :=
  Normal.toScheme (Normal.simulator id Normal.named (N.simAny X m ω) fun _ => η)
def reduceAny (μ : PMF Y) (A : (N.outputsAny m Y).Player Prop) : (D.F.keyed.testedAny m).Player Prop :=
  (X.teller m).run ((N.renamerAny m).run ((Normal.toValues id Normal.named μ).run A))
end Named
end Told
end Vrf.Symmetric
