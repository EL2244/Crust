import Support.SeededPinCounting
import Support.SplitOrWhole
import Support.UnequalClassBounds

/-! Definitions. T is transversal of size κ+m; level j = norm < j. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R J K : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]

/-- ker ϑ -/
def Kth (F : Type) [Field F] [Algebra F K] (ξ : K) (φ : R → K) (y : K) : Submodule F[X] (PG F R) where
  carrier := {π | Fit ξ φ y π}
  zero_mem' := by simp [Fit]
  add_mem' := fun {a b} ha hb => by
    have ha : Fit ξ φ y a := ha
    have hb : Fit ξ φ y b := hb
    simp only [Set.mem_ofPred_eq, Fit, Prod.snd_add, Pi.add_apply, map_add, mul_add, sum_add_distrib,
      Prod.fst_add] at *
    rw [ha, hb]
  smul_mem' := fun c a ha => by
    have ha : Fit ξ φ y a := ha
    simp only [Set.mem_ofPred_eq, Fit, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul, Prod.smul_fst,
      mul_left_comm _ (aeval ξ c), ← mul_sum] at *
    rw [ha]
lemma mem_Kth {ξ : K} {φ : R → K} {y : K} {π : PG F R} : π ∈ Kth F ξ φ y ↔ Fit ξ φ y π := Iff.rfl

/-- N ∩ all ker ϑ_j -/
noncomputable def KK (N : Submodule F[X] (PG F R)) (ξ : J → K) (φ : J → R → K) (y : J → K) : Submodule F[X] (PG F R) :=
  N ⊓ ⨅ j, Kth F (ξ j) (φ j) (y j)
lemma mem_KK {N : Submodule F[X] (PG F R)} {ξ : J → K} {φ : J → R → K} {y : J → K} {π : PG F R} :
    π ∈ KK N ξ φ y ↔ π ∈ N ∧ ∀ j, Fit (ξ j) (φ j) (y j) π := by simp [KK, mem_Kth]

variable (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι)
/-- the part of N fitting T, of norm < j -/
noncomputable def Lv (N : Submodule F[X] (PG F R)) (j : ℕ) : Submodule F (PG F R) := Vs x v κ T j ⊓ N.restrictScalars F
noncomputable def dl (N : Submodule F[X] (PG F R)) (j : ℕ) : ℕ := finrank F (Lv x v κ T N j)
/-- rank ≥ 2 over F(X) -/
def Rk2 (U : Submodule F (PG F R)) : Prop := ∃ a ∈ U, ∃ b ∈ U, cross a b ≠ 0

/-- Sp(T,ρ) -/
def SpT (m ρ : ℕ) (ξ : J → K) (φ : J → R → K) : Prop :=
  ∃ y, Rk2 (Lv x v κ T (KK ⊤ ξ φ y) m) ∧ m ≤ dl x v κ T (KK ⊤ ξ φ y) m + ρ

/-- the end event; j_i = m + 1 - h_i -/
def EndEv (m : ℕ) (N : Submodule F[X] (PG F R)) (e : ℕ) (ξ : J → K) (φ : J → R → K) : Prop :=
  ∃ y j1 j2, j1 ≤ j2 ∧ j2 ≤ m ∧ Lv x v κ T (KK N ξ φ y) j1 ≠ ⊥ ∧ Rk2 (Lv x v κ T (KK N ξ φ y) j2) ∧
    dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + j1 + j2 ≤ 2 * dl x v κ T (KK N ξ φ y) m + 2 * m + e

/-- the constant of the bound on `SpT` -/
def cS (q l m : ℕ) : ℚ := (l + 1) * (1 + (m + 1).choose 2) * ((q : ℚ) / (q - 1)) ^ (l + 2)
end SampledLists
