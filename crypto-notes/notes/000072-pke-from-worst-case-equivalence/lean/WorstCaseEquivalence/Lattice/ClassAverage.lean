import WorstCaseEquivalence.Background.RationalMatrices
import WorstCaseEquivalence.Lattice.GroupAlgebra
import WorstCaseEquivalence.Lattice.Notions
import Shared.Algebra.Groups.Actions
import Shared.Complexity.PermGroups.Rules

/-!
# Averages over the group

The class average of a matrix is the mean of its conjugates. Each of its entries is the mean of the matrix over an orbit of pairs,
so it can be computed although the group is huge.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Matrix PermGroups

section Mathematics
variable {n : ℕ} {F M M' : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
  {G : Subgroup (Perm (Fin n))} {f f' : Perm (Fin n) → M} {h : Perm (Fin n)} {X z : Square F n}

open Classical in
variable (F G) in
/-- The mean of `f` over the group. -/
def groupAverage (f : Perm (Fin n) → M) : M := (Nat.card G : F)⁻¹ • ∑ g : G, f g.1

namespace groupAverage
open Classical

theorem congr (eq : ∀ g ∈ G, f g = f' g) : groupAverage F G f = groupAverage F G f' :=
  congrArg ((Nat.card G : F)⁻¹ • ·) (Finset.sum_congr rfl fun (g : G) _ => eq g.1 g.2)

theorem map (φ : M →ₗ[F] M') (f : Perm (Fin n) → M) : φ (groupAverage F G f) = groupAverage F G fun g => φ (f g) := by
  simp only [groupAverage, map_smul, map_sum]

theorem const (hF : CharAbove F n) (x : M) : (groupAverage F G fun _ => x) = x := by
  rw [groupAverage, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul F,
    inv_smul_smul₀ (hF.card_ne_zero G)]

theorem eq_const (hF : CharAbove F n) {x : M} (eq : ∀ g ∈ G, f g = x) : groupAverage F G f = x := (congr eq).trans (const hF x)

theorem mem {U : Submodule F M} (h : ∀ g ∈ G, f g ∈ U) : groupAverage F G f ∈ U :=
  U.smul_mem _ (U.sum_mem fun g _ => h g.1 g.2)

theorem comp_mul_left (hh : h ∈ G) (f : Perm (Fin n) → M) : (groupAverage F G fun g => f (h * g)) = groupAverage F G f :=
  congrArg ((Nat.card G : F)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : G)) fun g => f g.1)

theorem comp_mul_right (hh : h ∈ G) (f : Perm (Fin n) → M) : (groupAverage F G fun g => f (g * h)) = groupAverage F G f :=
  congrArg ((Nat.card G : F)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulRight (⟨h, hh⟩ : G)) fun g => f g.1)

theorem mul_left (X : Square F n) (f : Perm (Fin n) → Square F n) : X * groupAverage F G f = groupAverage F G fun g => X * f g :=
  map (LinearMap.mulLeft F X) f

theorem mul_right (X : Square F n) (f : Perm (Fin n) → Square F n) : groupAverage F G f * X = groupAverage F G fun g => f g * X :=
  map (LinearMap.mulRight F X) f

protected theorem trace (f : Perm (Fin n) → Square F n) : (groupAverage F G f).trace = groupAverage F G fun g => (f g).trace :=
  map (traceLinearMap (Fin n) F F) f

theorem apply (φ : Perm (Fin n) → M →ₗ[F] M') (x : M) : groupAverage F G φ x = groupAverage F G fun g => φ g x := by
  simp [groupAverage]

end groupAverage

variable (G) in
/-- The mean of the conjugates of `X`. -/
def classAverage (X : Square F n) : Square F n := groupAverage F G fun g => permMatrix F g⁻¹ * X * permMatrix F g

variable (F G) in
/-- The class average is a linear map. -/
def classAverageMap : Square F n →ₗ[F] Square F n :=
  groupAverage F G fun g => LinearMap.mulRight F (permMatrix F g) ∘ₗ LinearMap.mulLeft F (permMatrix F g⁻¹)

theorem classAverageMap_apply (X : Square F n) : classAverageMap F G X = classAverage G X := groupAverage.apply _ X

theorem classAverage_comm (X : Square F n) (hh : h ∈ G) :
    permMatrix F h * classAverage G X = classAverage G X * permMatrix F h := by
  rw [classAverage, groupAverage.mul_left, groupAverage.mul_right, ← groupAverage.comp_mul_right hh]
  exact groupAverage.congr fun g _ => by simp [permMatrix_mul, ← mul_assoc]

theorem isCentral_classAverage (hX : X ∈ groupAlgebra F G) : IsCentral G (classAverage G X) where
  mem := groupAverage.mem (U := (groupAlgebra F G).toSubmodule) fun _ hg =>
    (groupAlgebra F G).mul_mem (mul_mem (groupAlgebra.perm_mem (G.inv_mem hg)) hX) (groupAlgebra.perm_mem hg)
  comm _ := classAverage_comm X

theorem trace_classAverage (hF : CharAbove F n) (X : Square F n) : (classAverage G X).trace = X.trace :=
  (groupAverage.trace _).trans (groupAverage.eq_const hF fun g _ => by rw [trace_mul_cycle, permMatrix_mul_inv, one_mul])

theorem IsCentral.mul_classAverage (hz : IsCentral G z) (X : Square F n) : z * classAverage G X = classAverage G (z * X) :=
  (groupAverage.mul_left _ _).trans (groupAverage.congr fun g hg => by simp only [← mul_assoc, hz.comm _ (G.inv_mem hg)])

/-- A central element cannot tell a matrix from its class average. -/
theorem IsCentral.trace_mul_classAverage (hF : CharAbove F n) (hz : IsCentral G z) (X : Square F n) :
    (z * classAverage G X).trace = (z * X).trace := by
  rw [hz.mul_classAverage, trace_classAverage hF]

theorem classAverage_apply (hF : CharAbove F n) (X : Square F n) (i j : Fin n) :
    classAverage G X i j = (∑ p ∈ orb G (i, j), X p.1 p.2) / (orb G (i, j)).card := by
  classical
  have orbit : (Finset.univ.image fun g : G => g • (i, j)) = orb G (i, j) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_orb]
    exact ⟨fun ⟨g, h⟩ => ⟨g.1, g.2, h⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩
  have sum := MulAction.sum_smul_eq_sum_orbit (G := G) (i, j) fun p => X p.1 p.2
  have card := MulAction.sum_smul_eq_sum_orbit (G := G) (i, j) fun _ => (1 : F)
  simp only [orbit, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one] at sum card
  have entry : classAverage G X i j = (Nat.card G : F)⁻¹ * ∑ g : G, X (g • (i, j)).1 (g • (i, j)).2 := by
    simp only [classAverage, groupAverage, Matrix.smul_apply, Matrix.sum_apply, mul_permMatrix_apply, permMatrix_mul_apply,
      inv_inv, smul_eq_mul]
    rfl
  have ne := hF.card_ne_zero G
  rw [card] at ne
  rw [entry, sum, card, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul ne)]

end Mathematics

/-! ## Computing class averages -/

section Computing
variable {α : Type} {e : α → Tree} {n : α → ℕ} {G : ∀ a, Subgroup (Perm (Fin (n a)))}

private theorem mem_orb_iff_path {n : ℕ} (G : Subgroup (Perm (Fin n))) (p p' : Fin n × Fin n) : p' ∈ orb G p ↔
    Relation.ReflTransGen (fun x y => ∃ s ∈ generators (G : Set (Perm (Fin n))), s • x = y ∨ s⁻¹ • x = y) p p' := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := mem_orb.1 h
    rw [← Subgroup.closure_eq G, ← closure_generators] at hg
    clear h
    induction hg using Subgroup.closure_induction_left with
    | one => rw [one_smul]
    | mul_left s hs g _ ih => exact ih.tail ⟨s, hs, .inl (mul_smul ..).symm⟩
    | inv_mul_cancel s hs g _ ih => exact ih.tail ⟨s, hs, .inr (mul_smul ..).symm⟩
  · intro h
    induction h with
    | refl => exact mem_orb_self
    | tail _ step ih =>
      obtain ⟨s, hs, rfl | rfl⟩ := step
      · exact invariant_orb _ (mem_of_mem_generators hs) _ ih
      · exact invariant_orb _ (G.inv_mem (mem_of_mem_generators hs)) _ ih

theorem ptime_pairOrbits (hn : PTime e n) (hG : PTime e G) : PTime e fun a (p : Fin (n a) × Fin (n a)) => orb (G a) p := by
  classical
  exact PTime.congr (f := fun a (p : Fin (n a) × Fin (n a)) => Finset.univ.filter fun p' =>
    Relation.ReflTransGen (fun x y => ∃ s ∈ sorted (generators (G a : Set (Perm (Fin (n a))))), s • x = y ∨ s⁻¹ • x = y) p p')
    (by polytime) fun a => funext fun p => Finset.ext fun p' => by rw [mem_orb_iff_path]; simp

theorem ptime_classAverage_rat {X : ∀ a, Square ℚ (n a)} (hn : PTime e n) (hG : PTime e G) (hX : PTime e X) :
    PTime e fun a => classAverage (G a) (X a) := by
  obtain ⟨O, hO, orbit⟩ : ∃ O : ∀ a, Fin (n a) × Fin (n a) → Finset (Fin (n a) × Fin (n a)), PTime e O ∧
    ∀ a p, orb (G a) p = O a p := ⟨_, ptime_pairOrbits hn hG, fun _ _ => rfl⟩
  have entries := btime_ratMatrix_entries hX
  exact ptime_ratMatrix (.fin hn) (.fin hn) (by simp only [classAverage_apply charAbove_rat, orbit]; polytime)

/-- Over a finite field the class average is meaningful, and is computed, when the characteristic is above `n`. -/
theorem exists_ptime_classAverage {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] {X : ∀ a, Square (F a) (n a)}
    (hF : PField e F) (hn : PTime e n) (hG : PTime e G) (hX : PTime e X) :
    ∃ Y : ∀ a, Square (F a) (n a), PTime e Y ∧ ∀ a, CharAbove (F a) (n a) → Y a = classAverage (G a) (X a) := by
  obtain ⟨O, hO, orbit⟩ : ∃ O : ∀ a, Fin (n a) × Fin (n a) → Finset (Fin (n a) × Fin (n a)), PTime e O ∧
    ∀ a p, O a p = orb (G a) p := ⟨_, ptime_pairOrbits hn hG, fun _ _ => rfl⟩
  have add := hF.add
  have mul := hF.mul
  refine ⟨fun a => of fun i j => (∑ p ∈ O a (i, j), X a p.1 p.2) / (O a (i, j)).card, by polytime, fun a h => ?_⟩
  ext i j
  simp only [classAverage_apply h, of_apply, orbit]

end Computing
end WorstCaseEquivalence
