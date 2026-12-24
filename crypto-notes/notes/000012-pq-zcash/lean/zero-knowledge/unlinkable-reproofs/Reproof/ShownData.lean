import Reproof.Model
/-! The data a proof shows: models for the leakage lower bounds. -/
open Finset Classical
noncomputable section
namespace Reproofs.ShownLeak
open Reproofs Reproofs.Law

/-- o is the public part (T, k, v) of all statements; J the shown unopened leaves of all statements;
u o b j = f^b[j] + k is determined by o and w^b, and differs for b = 0, 1. -/
structure Shown (O J A V : Type) [AddCommGroup A] [AddCommGroup V] where
  T : O → J → V →+ A
  u : O → Bool → J → A
  ne : ∀ o j, u o false j ≠ u o true j

/-- world b: independent uniform leaf hashes h, known to the adversary; the public part and the
salts have any joint law μ, independent of h (constant H); the digests are shown -/
def Shown.world {O J A V : Type} [AddCommGroup A] [AddCommGroup V] [Finite J] [Finite A] [Finite V]
    (S : Shown O J A V) (Z : Type) [Finite Z] [Nonempty Z] (μ : Law (O × (J → V))) (b : Bool) :
    Law ((J → A × V → Z) × O × (J → Z)) :=
  (unif (J → A × V → Z)).bind fun h =>
    μ.map fun p => (h, p.1, fun j => h j (S.u p.1 b j + S.T p.1 j (p.2 j), p.2 j))

/-- digest at the top of a path of n + 1 hashes; put i puts the digest beside its siblings -/
def climb {Y Z : Type} : (n : ℕ) → (Fin (n + 1) → Y → Z) → (ℕ → Z → Y) → Y → Z
  | 0, H, _, x => H 0 x
  | n + 1, H, put, x => climb n (Fin.tail H) (fun i => put (i + 1)) (put 0 (H 0 x))

/-- Disjoint subtrees J, each with the path from one differing leaf to its root.  D: all draws;
R: all hashes off these paths; Y: inputs of leaf and node hashes. -/
structure Paths (D O J R Y Z : Type) where
  ht : J → ℕ
  pub : D → O
  leaf : Bool → D → J → Y
  ne : ∀ p q j, pub p = pub q → leaf false p j ≠ leaf true q j
  put : R → Bool → D → J → ℕ → Z → Y
  get : J → ℕ → Y → Z
  get_put : ∀ r b p j i d, get j i (put r b p j i d) = d

def Paths.world {D O J R Y Z : Type} [Finite J] [Finite Y] [Finite Z] [Nonempty Z]
    (S : Paths D O J R Y Z) (ν : Law R) (μ : Law D) (b : Bool) :=
  ν.bind fun r => (unif (∀ j, Fin (S.ht j + 1) → Y → Z)).bind fun H => μ.map fun p =>
    (r, H, S.pub p, fun j => climb (S.ht j) (H j) (S.put r b p j) (S.leaf b p j))
end Reproofs.ShownLeak

/-- the first i challenges when H_i is the constant c₀ i -/
def Reproofs.cs {C : Type} (c₀ : ℕ → C) : ℕ → List C
  | 0 => []
  | i + 1 => c₀ (i + 1) :: Reproofs.cs c₀ i

/-- uniform leaf hashes and the records of one attempt for each statement x q with witness w q b -/
def Reproofs.shownAll {X W Ω Msg C J A V Z P ι : Type} [AddCommGroup A] [AddCommGroup V] [Fintype ι]
    [Finite X] [Finite J] [Finite A] [Finite V] [Finite Z] [Nonempty Z] (I : Reproofs.IOP X W Ω Msg C J A)
    (K : Reproofs.Compiler X Msg C J A V Z P) (σ : Reproofs.Law (J → V)) (x : ι → X) (w : ι → Bool → W) (b : Bool) :=
  (Reproofs.Law.unif (X → J → A × V → Z)).bind fun h => (Reproofs.Law.pi fun q => K.key.bind fun T =>
    Reproofs.attemptS I {K with h := h} σ T (x q) (w q b)).map fun rcs => (h, rcs)
