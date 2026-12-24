import PartitionRank.Multilinear.Tensors
import PartitionRank.Taylor.Jets
import PartitionRank.Background.Entropy

/-!
# What the random family of zeros provides (Section 6.1)

Start at a random zero `u` of `F`, replace its arguments by polynomials from last to first, and evaluate them at `α + e`
for a random `α`. The result `p̂` is a deformation of its constant term `p`. This file lists the properties of `(u, p̂)`
that the argument uses. They are established in `Construction`, and used in `Ranks` and `Defect`.
-/

noncomputable section

namespace PartitionRank

open Function Matrix Fintype

variable {K : Type} [Field K] {d : ℕ} {σ : Type} {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- The tuple `(u_{<i}, x_{≥i})`. Arguments are numbered from `0`. -/
def splice (i : ℕ) (u : Fin d → σ → K) (x : Fin d → σ → A) : Fin d → σ → A :=
  fun j => if j < i then fun a => algebraMap K A (u j a) else x j

theorem splice_apply (i : ℕ) (u x : Fin d → σ → K) (j : Fin d) : splice i u x j = if j < i then u j else x j := rfl

theorem map_splice (φ : A →ₐ[K] B) (i : ℕ) (u : Fin d → σ → K) (x : Fin d → σ → A) :
    (fun j a => φ (splice i u x j a)) = splice i u fun j a => φ (x j a) := by
  ext j a
  by_cases h : j < i <;> simp [splice, h]

/-- An outcome of the construction. -/
structure Sample (K : Type) [Field K] (d : ℕ) (σ : Type) where
  /-- The zero `u` from which we start. -/
  u : Fin d → σ → K
  /-- The point `p̂ = f(α + e)` of the family. -/
  jet : Fin d → σ → Jet (Fin d) K

/-- The point `p = f(α)` at which we expand. -/
def Sample.p (ω : Sample K d σ) : Fin d → σ → K := fun j a => Jet.const (ω.jet j a)

theorem Sample.p_congr {ω ω' : Sample K d σ} {j : Fin d} (h : ω.jet j = ω'.jet j) : ω.p j = ω'.p j :=
  congrArg (Jet.const ∘ ·) h

variable [Fintype σ] [DecidableEq σ] (F : Tensor K d σ)

namespace Tensor

/-- The matrix `L_i` of the linear map `v ↦ F(u_{<i}, v, x_{>i})`. -/
def system (i : Fin d) (u : Fin d → σ → K) (x : Fin d → σ → A) : Matrix σ σ A := F.slice i (splice i u x)

theorem system_congr {i : Fin d} {u u' : Fin d → σ → K} {x x' : Fin d → σ → A} (hu : ∀ j < i, u j = u' j)
    (hx : ∀ j > i, x j = x' j) : F.system i u x = F.system i u' x' :=
  F.slice_congr fun j hj => by simp only [splice]; split_ifs with h; exacts [by rw [hu j h], hx j (by omega)]

theorem system_map (φ : A →ₐ[K] B) (i : Fin d) (u : Fin d → σ → K) (x : Fin d → σ → A) :
    (F.system i u x).map φ = F.system i u fun j a => φ (x j a) := by
  rw [system, slice_map, map_splice, system]

theorem system_mulVec_new (i : Fin d) (u : Fin d → σ → K) (x : Fin d → σ → A) :
    F.system i u x *ᵥ x i = F.eval (splice i u x) := by
  rw [system, slice_mulVec, update_eq_self_iff.2 (by simp [splice])]

theorem system_mulVec_old (i : Fin d) (u x : Fin d → σ → K) : F.system i u x *ᵥ u i = F.eval (splice (i + 1) u x) := by
  rw [system, slice_mulVec]
  exact congrArg _ (update_eq_iff.2 (by simp only [splice_apply]; grind))

/-- `ρ_i`, the expected rank of the `i`-th linear system at the point `p`. -/
def stepRank (μ : Law (Sample K d σ)) (i : Fin d) : ℝ := μ.ex fun ω => (F.system i ω.u ω.p).rank

end Tensor

variable [Fintype K]

/-- The properties of the random family, with tolerance `η`. The entropies in (6.4) are conditioned on `(u, p̂_{>i})`,
which is a function of the paper's `Y_i`. -/
structure IsFamily (η : ℝ) (μ : Law (Sample K d σ)) : Prop where
  /-- A uniform zero is just `r` field elements short of full entropy. -/
  start : entropy K μ (·.u) = d * card σ - Map.arank F
  /-- (6.2): every stage of the construction is a zero of `F`. -/
  stages : ∀ ω ∈ μ.support, ∀ i ≤ d, F.eval (splice i ω.u ω.jet) = 0
  /-- (6.4): each new argument nearly fills the kernel of its linear system, … -/
  point_lower (i : Fin d) :
    card σ - (1 + η) * F.stepRank μ i ≤ condEntropy K μ (·.p i) fun ω => (ω.u, tailFrom (i + 1) ω.jet)
  /-- … and so do its derivatives. -/
  jet_lower (i : Fin d) :
    2 ^ d * (card σ - (1 + η) * F.stepRank μ i) ≤ condEntropy K μ (·.jet i) fun ω => (ω.u, tailFrom (i + 1) ω.jet)

variable {F} {η : ℝ} {μ : Law (Sample K d σ)}

theorem IsFamily.stages_point (h : IsFamily F η μ) {ω : Sample K d σ} (hω : ω ∈ μ.support) {i : ℕ} (hi : i ≤ d) :
    F.eval (splice i ω.u ω.p) = 0 := by
  ext w
  have := F.map_eval Jet.const (splice i ω.u ω.jet) w
  rw [h.stages ω hω i hi, map_splice] at this
  exact this.symm.trans (map_zero _)

end PartitionRank
