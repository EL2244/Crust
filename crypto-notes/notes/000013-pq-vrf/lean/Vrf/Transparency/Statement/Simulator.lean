import Common.Oracle
import Vrf.Transparency.Statement.Labels
/-! # No simulator by programming the oracle alone (Lemma 2)

The server answers the hash calls `Z` as it likes. The calls `Q` are what nobody programs, such as an ideal `P` or cipher. Their
table `g` is drawn from `μ`, and is a point for Ascon or AES themselves. -/
noncomputable section
namespace Vrf.Transparency.Theft
open Common
variable {Q Z : Type} {R : Q → Type} {V : Z → Type}

/-- A table of answers. -/
abbrev Table (R : Q → Type) := (x : Q) → R x
/-- What Lemma 2 assumes of labels. The hash enters only through two programs that anyone can run: `opening` gives what a key must
fit, and `point` gives the argument of the keyed map `lab`. -/
structure Labelling (R : Q → Type) (V : Z → Type) where
  (PK K X O A Y : Type)
  opening : PK → Prog Z V O
  point : PK → X → Prog Z V A
  fits : Table R → K → O → Prop
  lab : Table R → PK → K → A → Y
  /-- Under any one key, different points have different labels. -/
  apart : ∀ g pk k, (lab g pk k).Injective

/-- A server, real or simulated. It publishes a key, answers the hash, publishes a label, and gives a key at the theft. -/
structure Server (S : Labelling R V) where
  σ : Type
  start : Prog Q R (S.PK × σ)
  hash : (z : Z) → σ → Prog Q R (V z × σ)
  insert : S.X → σ → Prog Q R (S.Y × σ)
  steal : S.X → σ → Prog Q R S.K

namespace Server
variable {S : Labelling R V} (A : Server S) (x : Bool → S.X) (μ : PMF (Table R))
/-- A simulator learns only that there was an insertion. It learns the input at the theft. -/
def Blind : Prop := ∀ u u' s, A.insert u s = A.insert u' s
/-- The attacker reads the public key, and queries the hash for its opening and for the points of both inputs. -/
def look : Prog Q R (S.PK × (S.O × S.A × S.A) × A.σ) := do
  let r ← A.start
  let v ← (do pure (← S.opening r.1, ← S.point r.1 (x false), ← S.point r.1 (x true)) : Prog Z V _).serve A.hash r.2
  pure (r.1, v)
/-- It has one input inserted at random, steals the key, and checks: the two points differ, the key fits the public key, and the
published label is that of the inserted input. -/
def play : Prog Q R (Table R → Prop) := do
  let (pk, (o, a, a'), s) ← A.look x
  let b ← sample (unif Bool)
  let (y, s) ← A.insert (x b) s
  let k ← A.steal (x b) s
  pure fun g => a ≠ a' ∧ S.fits g k o ∧ S.lab g pk k (if b then a' else a) = y
/-- The finder runs the theft twice from the same state, once for each input. -/
def finder : Prog Q R (S.O × S.K × S.K) := do
  let (_, (o, _), s) ← A.look x
  let (_, s) ← A.insert (x false) s
  pure (o, ← A.steal (x false) s, ← A.steal (x true) s)
/-- The chance that the server passes the attacker's checks. -/
def passes : ℝ := ((μ.bind fun g => (fixed g (A.play x)).map (· g)) True).toReal
end Server
/-- The chance that `B` names two keys that fit one opening. It chooses the opening, and so the hash of the seed. -/
def twoKeys (S : Labelling R V) (μ : PMF (Table R)) (B : Prog Q R (S.O × S.K × S.K)) : ℝ :=
  ((μ.bind fun g => (fixed g B).map fun r => r.2.1 ≠ r.2.2 ∧ S.fits g r.2.1 r.1 ∧ S.fits g r.2.2 r.1) True).toReal

/-- **Lemma 2.** A simulator passes with probability at most `1/2` plus half the finder's chance. If the simulator makes `m` calls
before the theft and `n` at it, the finder makes `m + 2n`. -/
def Lemma2 : Prop :=
  ∀ (Q Z : Type) (R : Q → Type) (V : Z → Type) (S : Labelling R V) (A : Server S) (x : Bool → S.X) (μ : PMF (Table R)),
    A.Blind → A.passes x μ ≤ 1 / 2 + twoKeys S μ (A.finder x) / 2 ∧
      ∀ c m n, (A.look x >>= fun r => A.insert (x false) r.2.2).Calls c m → (∀ u s, (A.steal u s).Calls c n) →
        (A.finder x).Calls c (m + 2 * n)

/-! ## The two designs meet the assumption, and their real servers pass -/
section Designs
variable (K Seed X : Type)

/-- The three uses of the hash in the alternating VRF: the seed, the public key, and the input. -/
inductive Use (F : Type) | seed (s : Bool × Seed) | key (pk : (Bool × Seed) × F) | input (x : X)
/-- Their answers. -/
abbrev Use.Ans (F : Type) [Field F] : Use Seed X F → Type | .seed _ => F | .key _ => Fˣ × F | .input _ => F
/-- The alternating VRF. The seed's first bit is the parity, `pk = (seed, E_k(H(seed)))`, and the point is `αu + β`. -/
@[reducible] def alternating {F : Type} [Field F] (E : Table R → K → Equiv.Perm F) : Labelling R (Use.Ans Seed X F) where
  PK := (Bool × Seed) × F
  K := K
  X := X
  O := F × F
  A := F
  Y := F
  opening pk := (·, pk.2) <$> call (R := Use.Ans Seed X F) (.seed pk.1)
  point pk x := do
    let m : Fˣ × F ← call (R := Use.Ans Seed X F) (.key pk); let u : F ← call (R := Use.Ans Seed X F) (.input x)
    pure (m.1 * u + m.2)
  fits g k o := E g k o.1 = o.2
  lab g pk k a := label (E g) ⟨pk.1.1, k, 1, 0⟩ a
  apart g pk k := by unfold label; split <;> intro a b h <;> simpa using h
/-- The AES form. The public key is the seed with the labels of two reserved blocks, and the point is `x + β`. -/
@[reducible] def block {B : Type} [AddCommGroup B] (E : Table R → K → Equiv.Perm B) (pad : X → B) (r r' : B) :
    Labelling R (fun _ : Seed => B) where
  PK := Seed × B × B
  K := K
  X := X
  O := B × B × B
  A := B
  Y := B
  opening pk := (·, pk.2) <$> call pk.1
  point pk x := (pad x + ·) <$> call (R := fun _ => B) pk.1
  fits g k o := blockLabel (E g) ⟨k, o.1⟩ r = o.2.1 ∧ blockLabel (E g) ⟨k, o.1⟩ r' = o.2.2
  lab g _ k a := E g k a
  apart g _ k := (E g k).injective

variable {K Seed X} [Fintype Seed] [Nonempty Seed] [Fintype X] [DecidableEq Seed] [DecidableEq X]
/-- The real server of the alternating VRF, with a random function for each use of the hash, and a fixed cipher `E`. -/
def realAlternating {F : Type} [Field F] [Fintype F] [DecidableEq F] (E : K → Equiv.Perm F) (keys : PMF K) (odd : Bool) :
    Server (alternating K Seed X (R := R) fun _ => E) where
  σ := Gen K F × (Bool × Seed → F) × ((Bool × Seed) × F → Fˣ × F) × (X → F)
  start := do
    let k ← sample keys; let s ← sample (unif Seed)
    let h ← sample (unif _); let m ← sample (unif _); let u ← sample (unif _)
    let pk := ((odd, s), E k (h (odd, s)))
    pure (pk, ⟨odd, k, (m pk).1, (m pk).2⟩, h, m, u)
  hash | .seed s, t => pure (t.2.1 s, t) | .key pk, t => pure (t.2.2.1 pk, t) | .input x, t => pure (t.2.2.2 x, t)
  insert x t := pure (label E t.1 (t.2.2.2 x), t)
  steal _ t := pure t.1.k
/-- The real server of the AES form. -/
def realBlock {B : Type} [AddCommGroup B] [Fintype B] (E : K → Equiv.Perm B) (keys : PMF K) (pad : X → B) (r r' : B) :
    Server (block K Seed X (R := R) (fun _ => E) pad r r') where
  σ := BlockGen K B × (Seed → B)
  start := do
    let k ← sample keys; let s ← sample (unif Seed); let h ← sample (unif (Seed → B))
    pure ((s, blockLabel E ⟨k, h s⟩ r, blockLabel E ⟨k, h s⟩ r'), ⟨k, h s⟩, h)
  hash s t := pure (t.2 s, t)
  insert x t := pure (blockLabel E t.1 (pad x), t)
  steal _ t := pure t.1.k
end Designs

/-- The real servers pass, except when the two inputs have one hash. So where keys bind, the attacker tells them from any simulator. -/
def RealPasses : Prop :=
  ∀ (Q : Type) (R : Q → Type) (μ : PMF (Table R)) (K Seed X : Type) [Fintype Seed] [Nonempty Seed] [Fintype X] [DecidableEq Seed]
    [DecidableEq X] (keys : PMF K) (x : Bool → X), x false ≠ x true →
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (E : K → Equiv.Perm F) (odd : Bool),
      (realAlternating (Seed := Seed) E keys odd).passes x μ = 1 - 1 / Fintype.card F) ∧
    ∀ (B : Type) [AddCommGroup B] [Fintype B] (E : K → Equiv.Perm B) (pad : X → B) (r r' : B), pad.Injective →
      (realBlock (Seed := Seed) E keys pad r r').passes x μ = 1

end Vrf.Transparency.Theft
