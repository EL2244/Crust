import OptimalRounds.LowMC.Gates
import Shared.LinearAlgebra.RankNormalForm

/-!
# Affine functions, and the affine maps of a part

The word affine refers to the bits together with `ς`. So the difference between the keys of the two copies is one more
column of the matrix. `affineOn Y` is the paper's `Γ_y`.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Function Matrix

variable {ι : Type} [Fintype ι] {η : Pair ι} {T Y Y' : Finset ι} {φ : Point ι → ZMod 2}

/-- The affine functions of the bits in `Y` and of `ς`. (Every function `u` of the one bit `ς` is affine.) -/
def affine (Y : Finset ι) : Space (Point ι) where
  carrier := {φ | ∃ (w : ι → ZMod 2) (u : ZMod 2 → ZMod 2), (∀ i ∉ Y, w i = 0) ∧ ∀ p, φ p = w ⬝ᵥ p.2 + u p.1}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨w, u, out, form⟩ ⟨w', u', out', form'⟩ => ⟨w + w', u + u', fun i hi => by simp [out i hi, out' i hi],
    fun p => by simp only [Pi.add_apply, form, form', add_dotProduct]; ring⟩
  smul_mem' := fun c _ ⟨w, u, out, form⟩ => ⟨c • w, c • u, fun i hi => by simp [out i hi],
    fun p => by simp [form, mul_add]⟩

theorem affine_mono (h : Y ⊆ Y') : affine Y ≤ affine Y' :=
  fun _ ⟨w, u, out, form⟩ => ⟨w, u, fun i hi => out i (mt (@h i) hi), form⟩

theorem copy_mem_affine (u : ZMod 2 → ZMod 2) : (fun p => u p.1) ∈ affine Y := ⟨0, u, by simp⟩

theorem one_mem_affine : 1 ∈ affine Y := copy_mem_affine 1

theorem affine_le_functionsOf : affine Y ≤ functionsOf Y := fun φ ⟨w, u, out, form⟩ ς v v' agree => by
  simp only [form]
  refine congrArg (· + u ς) (sum_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ Y <;> simp [agree, out, hi]

variable [DecidableEq ι]

theorem bit_mem_affine {i : ι} (hi : i ∈ Y) : bit i ∈ affine Y :=
  ⟨Pi.single i 1, 0, fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _, by simp [bit]⟩

/-- The coefficients of the bits in `Y`. -/
def linearPart (Y : Finset ι) (φ : Point ι → ZMod 2) (j : Y) : ZMod 2 := φ (0, Pi.single j.1 1) - φ (0, 0)

theorem eq_linearPart (hφ : φ ∈ affine Y) (p : Point ι) : φ p = (linearPart Y φ ⬝ᵥ fun j => p.2 j) + φ (p.1, 0) := by
  obtain ⟨w, u, out, form⟩ := hφ
  have coefficients : linearPart Y φ = fun j : Y => w j := funext fun j => by simp [linearPart, form]
  rw [coefficients, form, form, dotProduct_zero, zero_add, dotProduct, dotProduct, sum_coe_sort Y fun j => w j * p.2 j,
    sum_subset (subset_univ Y) fun j _ hj => by rw [out j hj, zero_mul]]

theorem exists_linearPart_eq (w : Y → ZMod 2) : ∃ φ ∈ affine Y, linearPart Y φ = w :=
  ⟨fun p => (fun i => if h : i ∈ Y then w ⟨i, h⟩ else 0) ⬝ᵥ p.2,
    ⟨_, 0, fun _ hi => dite_eq_right hi, fun _ => (add_zero _).symm⟩, funext fun j => by simp [linearPart]⟩

/-- A pair lies in `Γ` exactly if its output bits are affine. -/
theorem mem_affinePairs_iff : η ∈ affinePairs ι ↔ ∀ i, pull η (bit i) ∈ affine univ := by
  constructor
  · rintro ⟨M, u, u', rfl⟩ i
    refine ⟨M.val i, fun ς => if ς = 0 then u i else u' i, by simp, fun p => ?_⟩
    simp only [pull_apply, bit, copy]
    split_ifs <;> rfl
  · intro bits
    choose w u _ form using bits
    have whole (ς : ZMod 2) (v : ι → ZMod 2) : copy η ς v = Matrix.of w *ᵥ v + fun i => u i ς :=
      funext fun i => form i (ς, v)
    obtain ⟨M, hM⟩ : IsUnit (Matrix.of w) := mulVec_injective_iff_isUnit.1 fun v v' same =>
      (copy η 0).injective (by rw [whole, whole, same])
    rw [← hM] at whole
    exact ⟨M, _, _, Prod.ext (Equiv.ext (whole 0)) (Equiv.ext (whole 1))⟩

theorem gates_le_affinePairs (apart : Disjoint T Y) : gates T (affine Y) ≤ affinePairs ι := by
  rintro _ ⟨h, mem, rfl⟩
  refine mem_affinePairs_iff.2 fun i => ?_
  rw [pull_addTo_bit (fun i => affine_le_functionsOf (mem i)) apart]
  split_ifs
  · exact add_mem (bit_mem_affine (mem_univ i)) (affine_mono (subset_univ Y) (mem i))
  · exact bit_mem_affine (mem_univ i)

/-- The group `Γ_y` of the affine maps of the bits in `Y`. -/
def affineOn (Y : Finset ι) : Subgroup (Pair ι) := affinePairs ι ⊓ actingOn Y

theorem pull_bit_mem_affine (hη : η ∈ affineOn Y) {i : ι} (hi : i ∈ Y) : pull η (bit i) ∈ affine Y := by
  obtain ⟨w, u, -, form⟩ := mem_affinePairs_iff.1 hη.1 i
  refine ⟨w, u, fun j hj => ?_, form⟩
  have unread : pull η (bit i) (0, Pi.single j 1) = pull η (bit i) (0, 0) :=
    ActsOn.inside hη.2 0 i hi fun k (hk : k ∈ Y) => by simp [ne_of_mem_of_not_mem hk hj]
  simpa [form] using unread

theorem pull_mem_affine (hη : η ∈ affineOn Y) (hφ : φ ∈ affine Y) : pull η φ ∈ affine Y := by
  have expand : pull η φ = (∑ j : Y, linearPart Y φ j • pull η (bit j.1)) + fun p => φ (p.1, 0) := by
    funext p
    rw [pull_apply, eq_linearPart hφ]
    simp [dotProduct, pull_apply, bit]
  rw [expand]
  exact add_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (pull_bit_mem_affine hη j.2))
    (copy_mem_affine fun ς => φ (ς, 0))

/-- Independent rows can be completed to an invertible matrix. -/
theorem exists_invertible_rows {κ K : Type} [Fintype κ] [DecidableEq κ] [Field K] {w : κ → κ → K} {J : Finset κ}
    (independent : LinearIndepOn K w J) : ∃ M : Matrix κ κ K, IsUnit M ∧ ∀ j ∈ J, M j = w j := by
  obtain ⟨E, maps⟩ := ((Pi.basisFun K κ).linearIndepOn J).linearIndependent.exists_linearEquiv_apply_eq independent
  exact ⟨.of ((Pi.basisFun K κ).map E), linearIndependent_rows_iff_isUnit.1 (Module.Basis.linearIndependent _),
    fun j hj => maps ⟨j, hj⟩⟩

/-- Affine functions with independent linear parts are output bits of an element of `Γ_y`. -/
theorem exists_mem_affineOn {a : ι → Point ι → ZMod 2} (mem : ∀ i, a i ∈ affine Y) {J : Finset Y}
    (independent : LinearIndependent (ZMod 2) fun j : J => linearPart Y (a j)) :
    ∃ γ ∈ affineOn Y, ∀ j ∈ J, pull γ (bit j.1) = a j := by
  obtain ⟨M, unit, rows⟩ := exists_invertible_rows (w := fun j : Y => linearPart Y (a j)) (J := J) independent
  let map (ς : ZMod 2) (v : ι → ZMod 2) (i : ι) : ZMod 2 :=
    if hi : i ∈ Y then (M ⟨i, hi⟩ ⬝ᵥ fun j => v j) + a i (ς, 0) else v i
  have injective (ς : ZMod 2) : Injective (map ς) := fun v v' same => by
    have inside : (fun j : Y => v j) = fun j : Y => v' j :=
      mulVec_injective_iff_isUnit.2 unit (funext fun j => by simpa [map, mulVec] using congrFun same j)
    funext i
    by_cases hi : i ∈ Y
    · exact congrFun inside ⟨i, hi⟩
    · simpa [map, hi] using congrFun same i
  let perm (ς : ZMod 2) : Perm (ι → ZMod 2) := .ofBijective _ (injective ς).bijective_of_finite
  obtain ⟨γ, hγ⟩ : ∃ γ : Pair ι, ∀ ς, ⇑(copy γ ς) = map ς := ⟨(perm 0, perm 1), fun ς => by rw [copy_mk]; rfl⟩
  refine ⟨γ, ⟨mem_affinePairs_iff.2 fun i => ?_, fun ς v i hi => ?_, fun ς i hi v v' agree => ?_⟩, fun j hj => ?_⟩
  · by_cases hi : i ∈ Y
    · have expand : pull γ (bit i) = (∑ j : Y, M ⟨i, hi⟩ j • bit j.1) + fun p => a i (p.1, 0) := by
        funext p
        simp [pull_apply, bit, hγ, map, hi, dotProduct]
      rw [expand]
      exact add_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bit_mem_affine (mem_univ _)))
        (copy_mem_affine fun ς => a i (ς, 0))
    · rw [show pull γ (bit i) = bit i by funext p; simp [pull_apply, bit, hγ, map, hi]]
      exact bit_mem_affine (mem_univ i)
  · simp [hγ, map, hi]
  · simp only [hγ, map, dite_eq_left hi, fun j : Y => agree j j.2]
  · funext p
    rw [eq_linearPart (mem j) p]
    simp [pull_apply, bit, hγ, map, rows j hj]

end OptimalRounds.LowMC
