import RedrawFloors.TreeSchemeStatement
/-! # The game with early redraws: the forger may redraw and restore at any time -/
open scoped Classical
noncomputable section
namespace PlainSigFloors

inductive Any (X Y M S : Type) : Type 1
  | giveup : Any X Y M S
  | out (m : M) (s : S) : Any X Y M S
  | query (x : X) (k : Y → Any X Y M S) : Any X Y M S
  | sample (x : X) (k : Y → Any X Y M S) : Any X Y M S
  | rewind (x : X) (y : Y) (k : Bool → Any X Y M S) : Any X Y M S
  | sign (m : M) (k : S → Any X Y M S) : Any X Y M S
  | coin (Ω : Type) [Fintype Ω] (L : Law Ω) (k : Ω → Any X Y M S) : Any X Y M S

variable {X Y M R0 R SK PK S : Type}

/-- At most N signatures and T oracle calls on every branch. -/
def Any.Calls : Any X Y M S → ℕ → ℕ → Prop
  | .giveup, _, _ => True
  | .out _ _, _, _ => True
  | .query _ k, N, T => 1 ≤ T ∧ ∀ y, (k y).Calls N (T - 1)
  | .sample _ k, N, T => 1 ≤ T ∧ ∀ y, (k y).Calls N (T - 1)
  | .rewind _ _ k, N, T => 1 ≤ T ∧ ∀ b, (k b).Calls N (T - 1)
  | .sign _ k, N, T => 1 ≤ N ∧ ∀ s, (k s).Calls (N - 1) T
  | @Any.coin _ _ _ _ _ _ _ k, N, T => ∀ ω, (k ω).Calls N T

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

/-- The signer reads the oracle f as it stands.  The table holds every value read or drawn. -/
def winAny (sk : SK) (pk : PK) : Any X Y M S → (X → Y) → List M → List (X × Y) → ℝ
  | .giveup, _, _, _ => 0
  | .out m s, f, signed, _ => ind (m ∉ signed ∧ (sc.Ver pk m s).run f = true)
  | .query x k, f, signed, tab => winAny sk pk (k (f x)) f signed ((x, f x) :: tab)
  | .sample x k, f, signed, tab =>
      (sc.μ x).E fun y => winAny sk pk (k y) (Function.update f x y) signed ((x, y) :: tab)
  | .rewind x y k, f, signed, tab =>
      if (x, y) ∈ tab then winAny sk pk (k true) (Function.update f x y) signed tab
      else winAny sk pk (k false) f signed tab
  | .sign m k, f, signed, tab =>
      sc.coin.E fun r => winAny sk pk (k ((sc.Sign sk m r).run f)) f (m :: signed)
        ((((sc.Sign sk m r).calls f).map fun x => (x, f x)) ++ tab)
  | @Any.coin _ _ _ _ _ _ L k, f, signed, tab => L.E fun ω => winAny sk pk (k ω) f signed tab

def advAny (A : PK → Any X Y M S) : ℝ :=
  sc.EW fun r0 f => sc.winAny (sc.sk r0 f) (sc.pk r0 f) (A (sc.pk r0 f)) f []
    (((sc.Gen r0).calls f).map fun x => (x, f x))

/-- A bound err T on every forger with qs signatures and T queries, early redraws included. -/
def AnyBound (qs : ℕ) (err : ℕ → ℝ) : Prop :=
  ∀ T (A : PK → Any X Y M S), (∀ pk, (A pk).Calls qs T) → sc.advAny A ≤ err T
end Scheme
end PlainSigFloors
