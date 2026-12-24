import Vrf.Math.Sumcheck
/-! # What the sumcheck rounds give -/
noncomputable section
namespace Vrf.Math.Sumcheck
open Function Finset
section
variable (K ι : Type) [Fintype ι] [DecidableEq ι]
section
variable [CommRing K]
/-- The extension agrees with its table on the cube and has degree at most 1 in each variable. No other function does. -/
def ExtendsAt : Prop := (∀ f : (ι → Bool) → K, (∀ i, mle f (vertex i) = f i) ∧ DegEach 1 (mle f)) ∧
  ∀ F : (ι → K) → K, DegEach 1 F → F = mle fun i => F (vertex i)
/-- The first claim is the sum over the cube and the last is the value at the point. Each claim is the weighted sum of the
round's polynomial at 0 and 1, and this polynomial has the degree of the summand. -/
def SumsAt : Prop := ∀ (F : (ι → K) → K) x, (∀ r, part (eqW r) univ F x = mle (fun i => F (vertex i)) r) ∧
  part oneW univ F x = ∑ i, F (vertex i) ∧ ∀ a, part a ∅ F x = F x ∧ ∀ S, ∀ j ∉ S,
    part a (insert j S) F x = a j false * round a S F x j 0 + a j true * round a S F x j 1 ∧
    ∀ d, DegEach d F → IsPoly d (round a S F x j)
/-- From a true claim, the true coefficients give the true value. In characteristic 2 the short forms are the general ones. -/
def HonestAt : Prop := (∀ d (g : K → K) t,
    (IsPoly d g → ∀ r, eqStepD r ((1 - r) * g 0 + r * g 1) (fun k : Fin d => (poly d g).coeff (k + 1)) t = g t) ∧
    (IsPoly (d + 1) g → plainStepD (g 0 + g 1) ((poly (d + 1) g).coeff 0) (fun k : Fin d => (poly (d + 1) g).coeff (k + 2)) t = g t)) ∧
  (CharP K 2 → ∀ r c c₁ c₂ t : K, eqStep r c c₁ c₂ t = eqStepD r c ![c₁, c₂] t ∧ plainStep c c₁ c₂ t = plainStepD c c₁ ![c₂] t)
end
variable [Field K]
/-- A false claim stays false for all but d challenges, whatever the prover sends. -/
def SoundAt : Prop := ∀ d (F : (ι → K) → K) S x, ∀ j ∉ S, ∀ c,
  (DegEach d F → (∀ (a : ι → Bool → K) g, IsPoly d g → a j false * g 0 + a j true * g 1 = c → c ≠ part a (insert j S) F x →
      AllBut d fun t => g t ≠ part a S F (update x j t)) ∧
    ∀ r (m : Fin d → K), c ≠ part (eqW r) (insert j S) F x → AllBut d fun t => eqStepD (r j) c m t ≠ part (eqW r) S F (update x j t)) ∧
  (DegEach (d + 1) F → ∀ c₀ (m : Fin d → K), c ≠ part oneW (insert j S) F x →
    AllBut (d + 1) fun t => plainStepD c c₀ m t ≠ part oneW S F (update x j t))
/-- A table that is not zero has an extension that is alive. Each coordinate of the point kills a function for at most d values,
and at the end the value is not zero. Each weight of a combination cancels the errors for at most one value. -/
def DrawsAt : Prop := (∀ (f : (ι → Bool) → K) i x, f i ≠ 0 → Alive ∅ (mle f) x) ∧
  (∀ (F : (ι → K) → K) x, (Alive univ F x ↔ F x ≠ 0) ∧ ∀ d S, ∀ j ∉ S, DegEach d F → Alive S F x →
    AllBut d fun t => Alive (insert j S) F (update x j t)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module K V] (u e : V) es, (u ≠ 0 ∨ ∃ x ∈ e :: es, x ≠ 0) →
    AllBut 1 fun t : K => u + t • e ≠ 0 ∨ ∃ x ∈ es, x ≠ 0
end
def Extends : Prop := ∀ (K ι : Type) [Fintype ι] [DecidableEq ι] [CommRing K], ExtendsAt K ι ∧ SumsAt K ι ∧ HonestAt K
def Sound : Prop := ∀ (K ι : Type) [Fintype ι] [DecidableEq ι] [Field K], SoundAt K ι ∧ DrawsAt K ι
end Vrf.Math.Sumcheck
