import Reproof.Law
/-! Spans and the tests (T1)-(T4) on coins.  DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding

/-- eq(r, b).  In characteristic 2 the factor is 1 + r_j + b_j. -/
def eqv {K : Type} [Field K] {n : ℕ} (r : Fin n → K) (b : Fin n → Bool) : K :=
  ∏ j, if b j then r j else 1 - r j

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

/-- the span over k of the values eq(r, ·) -/
def eqSpan {n : ℕ} (r : Fin n → K) : Submodule k K := Submodule.span k (Set.range (eqv r))

variable {k}
/-- r U -/
def scale (r : K) (U : Submodule k K) : Submodule k K := U.map (LinearMap.mulLeft k r)

/-- annihilator under the trace form -/
def ann (U : Submodule k K) : Submodule k K := (Algebra.traceForm k K).orthogonal U

/-- A multilinear polynomial over k is given by its values h on the cube; its value at η. -/
def mlv {n : ℕ} (η : Fin n → K) : ((Fin n → Bool) → k) →ₗ[k] K := Fintype.linearCombination k (eqv η)

/-- low places: (segment, place in the segment) -/
abbrev Low := (Fin 2 → Bool) × (Fin 8 → Bool)

/-- coins of a pin that the tests read: eight place coordinates, m later ones, the last one -/
abbrev Pin (K : Type) (m : ℕ) := (Fin 8 → K) × (Fin m → K) × K

/-- weight of a low place in h[j]; con = ninth and tenth coordinates; later bits of a low place are 0 -/
def pinW {m : ℕ} (con : Fin 2 → k) (η : Pin K m) (c : Low) : K :=
  eqv η.1 c.2 * eqv (fun i => algebraMap k K (con i)) c.1 * eqv η.2.1 fun _ => false

/-- (T4): rows on low places map onto (opened values, h[j]), and all last coordinates differ from 1.
val i c = value of the code polynomial of place c at point i. -/
def T4 {t s m : ℕ} (val : Fin t → Low → k) (con : Fin s → Fin 2 → k) (η : Fin s → Pin K m) : Prop :=
  (∀ (a : Fin t → k) (b : Fin s → K), ∃ h : Low → k,
    (∀ i, ∑ c, h c * val i c = a i) ∧ ∀ j, ∑ c, h c • pinW (con j) (η j) c = b j) ∧
  ∀ j, (η j).2.2 ≠ 1

def T1 (i₀ : Fin 20 → Bool) (ϱ : Fin 20 → K) (z : K) : Prop := eqv ϱ i₀ ≠ 0 ∧ z ≠ 0 ∧ z ≠ 1

variable (k) in
def T3 (z : Fin 7 → K) : Prop := eqSpan k z = ⊤

/-- coins of the ring term: r', r'', the three factors of κ -/
abbrev Ring (K : Type) := (Fin 7 → K) × (Fin 6 → K) × (Fin 3 → K)

/-- X at ring places -/
def ringX (r : Ring K) (ρ : Fin 7 → Bool) (c : Fin 6 → Bool) : K :=
  (∏ i, r.2.2 i) * eqv r.1 ρ * eqv r.2.1 c

/-- A' at ring places -/
def ringA (r : Ring K) (σ : Fin 32 → K) (z : Fin 7 → K) (c : Fin 6 → Bool) : K :=
  ∑ ρ, eqv z ρ * ∑ j : Fin 32, σ j * ringX r ρ c ^ 2 ^ (j : ℕ)

def T2 [Algebra (ZMod 2) K] (r : Ring K) (σ : Fin 32 → K) (z : Fin 7 → K) : Prop :=
  Submodule.span (ZMod 2) (Set.range fun p : (Fin 7 → Bool) × (Fin 6 → Bool) =>
    (ringX r p.1 p.2, ringA r σ z p.2 * eqv z p.1)) = ⊤

/-- all coins the tests read: pins, (ϱ, z), ((r, z_1..z_7), σ) -/
abbrev Coins (K : Type) (m : ℕ) :=
  (Fin 14 → Pin K m) × ((Fin 20 → K) × K) × ((Ring K × (Fin 7 → K)) × (Fin 32 → K))

def Pass [Algebra (ZMod 2) K] {t m : ℕ} (i₀ : Fin 20 → Bool) (val : Fin t → Low → k)
    (con : Fin 14 → Fin 2 → k) (c : Coins K m) : Prop :=
  T1 i₀ c.2.1.1 c.2.1.2 ∧ T2 c.2.2.1.1 c.2.2.2 c.2.2.1.2 ∧ T3 k c.2.2.1.2 ∧ T4 val con c.1
end MaskedHiding
