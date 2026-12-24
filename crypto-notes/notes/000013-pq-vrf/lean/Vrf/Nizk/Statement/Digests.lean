import Vrf.Nizk.Statement.Reductions
/-! # A system whose long inputs are hashed in two steps

Some oracles of a system are computed in two steps: parts of the input go through an inner hash, and an outer hash reads the
digests with the rest of the input. -/
noncomputable section
namespace Vrf.Nizk
open Classical Common
variable {S W Z P K α : Type} {V : Z → Type} {rel : S → W → Prop}

/-- A marked point has a rest `b`, which the outer hash reads, and a front `p`, of which the inner hash reads `k b` parts.
What the parts leave out of `p` is not hashed at all. -/
structure Digests (V : Z → Type) where
  (A D B : Type) (F O : B → Type) (k : B → ℕ)
  [finD : Fintype D] [neD : Nonempty D] [finO : ∀ b, Fintype (O b)] [neO : ∀ b, Nonempty (O b)]
  ι : Into (fun τ : Σ b, F b => O τ.1) V
  parts : (b : B) → F b → Fin (k b) → A
attribute [instance] Digests.finD Digests.neD Digests.finO Digests.neO
namespace Digests
variable (δ : Digests V)
abbrev Mark := Σ b, δ.F b
/-- The inner hash, the outer hash, and the points that are not marked. -/
inductive Pt | inner (a : δ.A) | outer (b : δ.B) (d : Fin (δ.k b) → δ.D) | rest (y : δ.ι.Rest)
abbrev Ans : δ.Pt → Type | .inner _ => δ.D | .outer b _ => δ.O b | .rest y => V y.1
def law (ν : (z : Z) → PMF (V z)) : (y : δ.Pt) → PMF (δ.Ans y)
  | .inner _ => unif _ | .outer .. => unif _ | .rest y => ν y.1
/-- The two steps. -/
def twice (τ : δ.Mark) : Prog δ.Pt δ.Ans (δ.O τ.1) := do
  let d ← each (δ.k τ.1) fun j => call (R := δ.Ans) (.inner (δ.parts τ.1 τ.2 j))
  call (R := δ.Ans) (.outer τ.1 d)
/-- A marked point takes the two steps, and any other point is called as it is. -/
def run (z : Z) : Prog δ.Pt δ.Ans (V z) := δ.ι.hash δ.twice (fun y => call (R := δ.Ans) (.rest y)) z
/-- The list of queries as the first system reads it. A query to the outer hash counts if earlier queries give its digests for
a point that `own` allows. -/
def back (own : δ.Mark → Prop) : Log δ.Ans → Log V
  | [] => []
  | ⟨.inner _, _⟩ :: L => back own L
  | ⟨.rest y, v⟩ :: L => ⟨y.1, v⟩ :: back own L
  | ⟨.outer b d, v⟩ :: L =>
    if h : ∃ p, own ⟨b, p⟩ ∧ ∀ j, ⟨.inner (δ.parts b p j), d j⟩ ∈ L then
      ⟨δ.ι.e ⟨b, h.choose⟩, (δ.ι.m ⟨b, h.choose⟩).symm v⟩ :: back own L else back own L
end Digests

/-- The prover, the verifier and the simulator of `Γ`, with each marked point hashed in two steps. `own s` names the marked
points of the statement `s`, and `same` the statements that the new hashes do not tell apart. -/
def System.digested (Γ : System rel V P K) (δ : Digests V) (own : S → δ.Mark → Prop) (same : S → S → Prop) :
    System rel δ.Ans P K where
  prove s w := (Γ.prove s w).via δ.run
  verify s π := (Γ.verify s π).via δ.run
  once := Γ.once
  same := same
  σ := Γ.σ
  start := Γ.start
  set u | .rest y => Γ.set u y.1 | _ => none
  simulate s u := (Γ.simulate s u).via δ.run
  secret := Γ.secret
  guess u | ⟨.rest y, v⟩ => Γ.guess u ⟨y.1, v⟩ | _ => []
  extract L s := Γ.extract (δ.back (own s) L) s
end Vrf.Nizk
