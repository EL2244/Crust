import PairwiseTwoPlanes
import PairwiseKernelModules

/-! Definitions for staggered_bound.  Shifted degree = d + norm. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]

/-- vectors of shifted degree < j -/
def Lw (κ j : ℕ) : Submodule F (PG F R) where
  carrier := {a | (∀ n, j ≤ n + κ → a.1.coeff n = 0) ∧ ∀ i n, j ≤ n → (a.2 i).coeff n = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb => ⟨fun n h => by simp [ha.1 n h, hb.1 n h], fun i n h => by simp [ha.2 i n h, hb.2 i n h]⟩
  smul_mem' := fun c a ha => ⟨fun n h => by simp [ha.1 n h], fun i n h => by simp [ha.2 i n h]⟩

/-- reduced basis of a plane of degree ω -/
structure PB (κ ω : ℕ) (e1 e2 : PG F R) (N1 N2 : ℕ) : Prop where
  sum : N1 + N2 = ω + κ
  m1 : e1 ∈ Lw κ (N1 + 1)
  m2 : e2 ∈ Lw κ (N2 + 1)
  pd : ∀ (c1 c2 : F[X]) j, c1 • e1 + c2 • e2 ∈ Lw κ j →
    (∀ n, j ≤ n + N1 → c1.coeff n = 0) ∧ ∀ n, j ≤ n + N2 → c2.coeff n = 0
  sat : satu (Submodule.span F[X] {e1, e2}) ≤ (Submodule.span F[X] {e1, e2}).restrictScalars F
  p : e1.1 ≠ 0 ∨ e2.1 ≠ 0
def IsPl (κ ω : ℕ) (P : Submodule F[X] (PG F R)) : Prop :=
  ∃ e1 e2 N1 N2, PB κ ω e1 e2 N1 N2 ∧ P = Submodule.span F[X] {e1, e2}
/-- the point s lies on P -/
def OnP (x : ι → F) (v : ι → R → F) (P : Submodule F[X] (PG F R)) (s : ι) : Prop :=
  ∃ a ∈ P, a.1.eval (x s) = 1 ∧ ∀ i, (a.2 i).eval (x s) = v s i

/-- killed by all ϑ_j, and γ(quotient) = z p -/
def Live {A : Type} [CommRing A] [Algebra F A] (Θ : A) (Φ : R → A) (Y : A) (g : A →ₗ[F] F) (z : F[X])
    (a : PG F R) : Prop := a ∈ KD0 F Θ Φ Y ∧ cm g (Np Φ Y a /ₘ (X - C Θ)) = z * a.1
/-- the event K(Π) -/
def KP (κ : ℕ) (P : Submodule F[X] (PG F R)) (ξ : J → K) (φ : J → R → K) (g : (J → K) →ₗ[F] F) : Prop :=
  ∃ y, ∃ z ∈ degreeLT F κ, ∀ a ∈ P, Live ξ (fun i j => φ j i) y g z a
/-- p(ω) -/
def pK (q : ℕ) (N : J → ℕ) (c0 wt : ℚ) (ω : ℕ) : ℚ :=
  c0 ^ Fintype.card J * (2 / q ^ ω + if ω = 0 then 0 else wt ^ Fintype.card J * Ecal N (ω - 1) (c0 / wt))

/-- the conclusion of staggered_bound; claims have dimension ≤ t' -/
def PinST [Finite K] {Ω : Type} [Fintype Ω] (ξ : Ω → J → K) (φ : Ω → J → R → K) (x : ι → F) (v : ι → R → F)
    (κ a D' σ0 t' : ℕ) (ε1 ε1' ε2 : ℚ) : Prop :=
  ∃ bad : Ω → Prop, Pr bad ≤ ε1 ∧ ∀ ω, ¬ bad ω → ∀ y0 : J → K,
    ∃ bad' : ((J → K) →ₗ[F] F) → Prop, Pr bad' ≤ ε1' ∧ ∀ g, ¬ bad' g → ∀ z1 : Fin κ → F,
    ∃ π : PG F R, Red π ∧ nrm κ π ≤ σ0 ∧
      ∀ (B : Type) [CommRing B] [Algebra F B] [Finite B] (θ : B) (ψ : R → B) (y : B), Gen F θ D' →
      finrank F B ≤ t' →
      Pr (fun γ : (((J → K) × B) × Unit) →ₗ[F] F => ∃ (z : Fin κ → F) (E : Finset ι), Tr x E ∧ E.card = a ∧
        (∀ s ∈ E, Chk x (fun s j => quo (ξ ω j) (φ ω j) (y0 j) (x s) (v s)) g z1 s ∧
          Chk x (Wk x v (ξ ω) (φ ω) y0 θ ψ y 0) γ z s) ∧
        ¬ (Fit θ ψ y π ∧ Ker x v κ (Wk x v (ξ ω) (φ ω) y0 θ ψ y (0 : _ →ₗ[F] Unit)) E π)) ≤ ε2
end SampledLists
