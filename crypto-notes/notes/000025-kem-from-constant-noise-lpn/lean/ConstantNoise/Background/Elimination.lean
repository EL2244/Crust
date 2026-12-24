import ConstantNoise.Definitions.Strings
import Shared.Complexity.Circuit.Boolean
import Shared.Complexity.Math.F2

/-!
# Gaussian elimination as a circuit

Two tasks are needed: to write a vector as a sum of given rows, and to find a linear map onto fewer columns that sends
given rows to zero.
-/

noncomputable section
namespace ConstantNoise
open Complexity Finset
variable {α ι κ V : Type} [Bits α] [Fintype ι] [Fintype κ] [AddCommGroup V] [Module F2 V] {m c s t : ℕ}

/-! ## Linear combinations -/

/-- The sum x A of the rows of `A` that are marked by `x`. -/
def combine (x : ι → F2) (A : ι → V) : V := Fintype.linearCombination F2 A x

theorem combine_eq_sum (x : ι → F2) (A : ι → V) : combine x A = ∑ i, x i • A i := rfl

@[simp] theorem zero_combine (A : ι → V) : combine 0 A = 0 := LinearMap.map_zero _

theorem add_combine (x y : ι → F2) (A : ι → V) : combine (x + y) A = combine x A + combine y A := LinearMap.map_add ..

theorem smul_combine (b : F2) (x : ι → F2) (A : ι → V) : combine (b • x) A = b • combine x A := LinearMap.map_smul ..

theorem combine_add (x : ι → F2) (A B : ι → V) : (combine x fun i => A i + B i) = combine x A + combine x B :=
  (Fintype.bilinearCombination F2 F2).map_add₂ A B x

theorem combine_smul (x y : ι → F2) (v : V) : (combine x fun i => y i • v) = (x ⬝ᵥ y) • v := by
  simp only [combine_eq_sum, dotProduct, sum_smul, mul_smul]

@[simp] theorem single_combine [DecidableEq ι] (i : ι) (A : ι → V) : combine (Pi.single i 1) A = A i := by simp [combine]

theorem combine_combine (x : κ → F2) (B : κ → ι → F2) (A : ι → V) :
    combine (combine x B) A = combine x fun j => combine (B j) A := by
  simp only [combine_eq_sum x]
  simp only [combine, map_sum, map_smul]

theorem combine_dotProduct (x : ι → F2) (A : ι → κ → F2) (z : κ → F2) :
    combine x A ⬝ᵥ z = x ⬝ᵥ fun i => A i ⬝ᵥ z :=
  combine_combine (V := F2) x A z

theorem hasCirc_combine [Bits V] [LinearBits V] {x : α → ι → F2} {A : α → ι → V} (hx : HasCirc x s) (hA : HasCirc A t) :
    HasCirc (fun a => combine (x a) (A a)) (s + t + 2 * Fintype.card ι * len V) := by
  refine HasCirc.comp₂ (φ := combine) ?_ hx hA
  have term (i : ι) : HasCirc (fun p : (ι → F2) × (ι → V) => p.1 i • p.2 i) (0 + 0 + len V) :=
    .smul (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  exact (HasCirc.sum univ fun i _ => term i).mono (by rw [card_univ]; exact le_of_eq (by ring))

theorem hasCirc_dot {x y : α → ι → F2} (hx : HasCirc x s) (hy : HasCirc y t) :
    HasCirc (fun a => x a ⬝ᵥ y a) (s + t + 2 * Fintype.card ι) :=
  (hasCirc_combine (V := F2) hx hy).mono (by rw [len_F2, mul_one])

theorem len_bits : len (ι → F2) = Fintype.card ι := by rw [len_fun, len_F2, mul_one]

/-- Shows that a function only selects and rearranges bits. It first unfolds the local names of types. -/
macro "is_proj" : tactic => `(tactic| ((try dsimp +zetaDelta only); fun_prop))

/-- Selecting and rearranging bits takes no gates. -/
theorem wires {β : Type} [Bits β] (f : α → β) (h : IsProj f := by is_proj) : HasCirc f 0 := h.hasCirc

/-! ## Pivots -/

/-- Keep only the first 1 of a vector. -/
def firstOne (v : Str m) : Str m := fun p => v p * ∏ q ∈ univ.filter (· < p), (v q + 1)

@[simp] theorem firstOne_zero : firstOne (0 : Str m) = 0 := by funext p; simp [firstOne]

theorem exists_firstOne {v : Str m} (hv : v ≠ 0) : ∃ p, v p = 1 ∧ firstOne v = Pi.single p 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  obtain ⟨p, hp, least⟩ := exists_min_image (univ.filter (v · = 1)) Fin.val ⟨i, by simpa using F2.eq_one_of_ne_zero hi⟩
  simp only [mem_filter, mem_univ, true_and] at hp least
  have before (q) (h : q < p) : v q = 0 := F2.ne_one_iff.1 fun one => absurd (least q one) (by omega)
  refine ⟨p, hp, funext fun q => ?_⟩
  rcases lt_trichotomy q p with h | rfl | h
  · simp [firstOne, before q h, h.ne]
  · rw [firstOne, prod_eq_one fun r hr => by rw [before r (mem_filter.1 hr).2, zero_add]]
    simp [hp]
  · rw [firstOne, prod_eq_zero (i := p) (by simpa using h) (by rw [hp]; rfl)]
    simp [h.ne']

theorem dot_firstOne_smul (v : Str m) : (v ⬝ᵥ firstOne v) • v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · obtain ⟨p, one, e⟩ := exists_firstOne hv
    simp [e, one]

theorem hasCirc_firstOne : HasCirc (firstOne (m := m)) (m * (m + 1)) := by
  have entry (p : Fin m) : HasCirc (fun v : Str m => firstOne v p) (m + 1) :=
    ((wires fun v : Str m => v p).mul (HasCirc.prod_unary (univ.filter (· < p)) (fun _ b => b + 1)
      fun q _ => wires fun v : Str m => v q)).mono (by simpa using card_le_univ (univ.filter (· < p)))
  simpa using HasCirc.pi_const entry

/-! ## Writing a vector as a sum of rows -/

/-- What is left of `z` after subtracting the rows of `A` that the matrix `G` proposes for it. -/
def residue (A : ι → Str m) (G : Fin m → ι → F2) (z : Str m) : Str m := z + combine (combine z G) A

theorem residue_add (A : ι → Str m) (G : Fin m → ι → F2) (y z : Str m) :
    residue A G (y + z) = residue A G y + residue A G z := by
  simp only [residue, add_combine]
  abel

theorem hasCirc_residue {A : α → ι → Str m} {G : α → Fin m → ι → F2} {z : α → Str m} (hA : IsProj A) (hG : IsProj G)
    (hz : IsProj z) : HasCirc (fun a => residue (A a) (G a) (z a)) ((4 * Fintype.card ι + 1) * m) :=
  ((wires z hz).add (hasCirc_combine (hasCirc_combine (wires z hz) (wires G hG)) (wires A hA))).mono
    (by simp only [len_bits, Fintype.card_fin]; exact le_of_eq (by ring))

section PseudoInverse
variable [DecidableEq ι]

/-- One step of the elimination. The residue of row `i` is the sum of the rows `x`, and its first 1 is the new pivot. -/
def absorbRow (A : ι → Str m) (i : ι) (G : Fin m → ι → F2) : Fin m → ι → F2 :=
  let x := Pi.single i 1 + combine (A i) G
  let pivot := firstOne (combine x A)
  fun p => G p + (pivot p + G p ⬝ᵥ fun j => A j ⬝ᵥ pivot) • x

theorem residue_absorbRow (A : ι → Str m) (i : ι) (G : Fin m → ι → F2) (z : Str m) :
    residue A (absorbRow A i G) z =
      residue A G z + (residue A G z ⬝ᵥ firstOne (residue A G (A i))) • residue A G (A i) := by
  have row : combine (Pi.single i 1 + combine (A i) G) A = residue A G (A i) := by
    rw [add_combine, single_combine, residue]
  rw [residue, absorbRow]
  simp only [row]
  generalize firstOne (residue A G (A i)) = pivot
  rw [combine_add, combine_smul, add_combine, smul_combine, row, ← add_assoc]
  congr 2
  rw [residue, add_dotProduct, combine_dotProduct, combine_dotProduct, ← dotProduct_add]
  rfl

/-- The result of the elimination: a matrix that maps each sum of rows of `A` to rows with this sum. -/
@[irreducible] def pseudoInverse (A : ι → Str m) : Fin m → ι → F2 := univ.toList.foldr (absorbRow A) 0

theorem residue_row (A : ι → Str m) (i : ι) : residue A (pseudoInverse A) (A i) = 0 := by
  suffices ∀ rows : List ι, i ∈ rows → residue A (rows.foldr (absorbRow A) 0) (A i) = 0 by
    rw [pseudoInverse]; exact this _ (by simp)
  intro rows hi
  induction rows with
  | nil => cases hi
  | cons j rows ih =>
    rw [List.foldr_cons, residue_absorbRow]
    rcases List.mem_cons.1 hi with rfl | h
    · rw [dot_firstOne_smul, F2.module_add_self]
    · simp [ih h]

/-- If a vector is a sum of rows of `A`, then the pseudoinverse finds rows with this sum. -/
theorem combine_pseudoInverse (A : ι → Str m) (x : ι → F2) :
    combine (combine (combine x A) (pseudoInverse A)) A = combine x A := by
  rw [combine_combine x A, combine_combine x]
  exact congrArg _ (funext fun i => (LinearBits.add_eq_zero.1 (residue_row A i)).symm)

theorem hasCirc_absorbRow (i : ι) :
    HasCirc (fun p : (ι → Str m) × (Fin m → ι → F2) => absorbRow p.1 i p.2) ((m + 2) * (10 * Fintype.card ι + m)) := by
  let X := (ι → Str m) × (Fin m → ι → F2)
  have rows := (wires fun _ : X => (Pi.single i 1 : ι → F2)).add
    (hasCirc_combine (wires fun p : X => p.1 i) (wires fun p : X => p.2))
  have pivot := hasCirc_firstOne.comp
    (hasCirc_combine (wires fun p : X × (ι → F2) => p.2) (wires fun p : X × (ι → F2) => p.1.1))
  let Y := (X × (ι → F2)) × Str m
  have column : HasCirc (fun (p : Y) j => p.1.1.1 j ⬝ᵥ p.2) _ :=
    HasCirc.pi_const fun j => hasCirc_dot (wires fun p : Y => p.1.1.1 j) (wires fun p : Y => p.2)
  let Z := Y × (ι → F2)
  have update : HasCirc (fun (p : Z) q => p.1.1.1.2 q + (p.1.2 q + p.1.1.1.2 q ⬝ᵥ p.2) • p.1.1.2) _ :=
    HasCirc.pi_const fun q => (wires fun p : Z => p.1.1.1.2 q).add
      (((wires fun p : Z => p.1.2 q).add (hasCirc_dot (wires fun p : Z => p.1.1.1.2 q) (wires fun p : Z => p.2))).smul
        (wires fun p : Z => p.1.1.2))
  refine (rows.share (pivot.share (column.share update))).mono ?_
  simp only [len_bits, len_F2, Fintype.card_fin]
  nlinarith

theorem hasCirc_pseudoInverse :
    HasCirc (pseudoInverse (ι := ι) (m := m)) (Fintype.card ι * ((m + 2) * (10 * Fintype.card ι + m))) := by
  suffices ∀ rows : List ι, HasCirc (fun A : ι → Str m => rows.foldr (absorbRow A) 0)
      (rows.length * ((m + 2) * (10 * Fintype.card ι + m))) from
    ((this univ.toList).congr fun A => by rw [pseudoInverse]).mono (by rw [length_toList, card_univ])
  intro rows
  induction rows with
  | nil => exact (IsProj.const _).hasCirc
  | cons i rows ih => exact (ih.share (hasCirc_absorbRow i)).mono (by rw [List.length_cons, Nat.succ_mul rows.length])

end PseudoInverse

/-! ## Sending rows to zero -/

/-- A linear map that loses one column and sends `a` to zero, if `pivot` is the first 1 of `a`. It clears the pivot
column and then moves the last column there. -/
def dropColumn (a pivot z : Str (c + 1)) : Str c :=
  let cleared := z + (z ⬝ᵥ pivot) • a
  fun j => cleared j.castSucc + cleared (Fin.last c) * pivot j.castSucc

theorem dropColumn_combine (a pivot : Str (c + 1)) (x : ι → F2) (A : ι → Str (c + 1)) :
    (combine x fun i => dropColumn a pivot (A i)) = dropColumn a pivot (combine x A) := by
  let f := F2.linearMap (AddMonoidHom.mk' (dropColumn a pivot) fun y z => by
    funext j
    simp only [dropColumn, add_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  show _ = f (∑ i, x i • A i)
  simp only [map_sum, map_smul]
  rfl

theorem dropColumn_surjective (a : Str (c + 1)) : Function.Surjective (dropColumn a (firstOne a)) := fun y => by
  by_cases ha : a = 0
  · exact ⟨Fin.snoc y 0, funext fun j => by simp [ha, dropColumn]⟩
  obtain ⟨p, -, e⟩ := exists_firstOne ha
  refine ⟨fun j => (Fin.snoc y 0 : Str (c + 1)) (Equiv.swap p (Fin.last c) j), funext fun j => ?_⟩
  by_cases h : j.castSucc = p
  · subst h
    simp [e, dropColumn]
  · simp [e, dropColumn, h, Equiv.swap_apply_of_ne_of_ne h (Fin.castSucc_lt_last j).ne]

theorem hasCirc_dropColumn {a pivot z : α → Str (c + 1)} (ha : IsProj a) (hp : IsProj pivot) (hz : IsProj z) :
    HasCirc (fun x => dropColumn (a x) (pivot x) (z x)) (6 * (c + 1)) := by
  have cleared := (wires z hz).add ((hasCirc_dot (wires z hz) (wires pivot hp)).smul (wires a ha))
  have moved : HasCirc (fun (p : Str (c + 1) × Str (c + 1)) (j : Fin c) =>
      p.1 j.castSucc + p.1 (Fin.last c) * p.2 j.castSucc) (Fintype.card (Fin c) * (0 + (0 + 0 + 1) + len F2)) :=
    HasCirc.pi_const fun j => (wires _).add ((wires _).mul (wires _))
  refine (moved.comp (cleared.prodMk (wires pivot hp))).mono ?_
  simp only [len_bits, len_F2, Fintype.card_fin]
  omega

/-- From `g` rows of `m = c + g` bits, a circuit finds a linear map onto `c` bits that sends them to zero. -/
theorem exists_annihilator (g : ℕ) (h : c + g = m) :
    ∃ map : (Fin g → Str m) → Fin m → Str c, HasCirc map (g * (10 * m ^ 2)) ∧
      ∀ D, (∀ i, combine (D i) (map D) = 0) ∧ Function.Surjective (combine · (map D)) := by
  induction g generalizing c with
  | zero =>
    subst h
    refine ⟨fun _ p => Pi.single p 1, (IsProj.const _).hasCirc, fun D => ⟨fun i => i.elim0, fun y => ⟨y, ?_⟩⟩⟩
    funext j
    simp [combine_eq_sum, Pi.single_apply]
  | succ g ih =>
    obtain ⟨map, circuit, spec⟩ := ih (c := c + 1) (by omega)
    let a (D : Fin (g + 1) → Str m) := combine (D 0) (map fun i => D i.succ)
    refine ⟨fun D p => dropColumn (a D) (firstOne (a D)) (map (fun i => D i.succ) p), ?_, fun D => ?_⟩
    · let X := (Fin (g + 1) → Str m) × (Fin m → Str (c + 1))
      have rest := circuit.comp (wires fun (D : Fin (g + 1) → Str m) (i : Fin g) => D i.succ)
      have image := hasCirc_combine (wires fun p : X => p.1 0) (wires fun p : X => p.2)
      have pivot := hasCirc_firstOne.comp (wires fun p : X × Str (c + 1) => p.2)
      have rows : HasCirc (fun (p : (X × Str (c + 1)) × Str (c + 1)) q => dropColumn p.1.2 p.2 (p.1.1.2 q)) _ :=
        HasCirc.pi_const fun q => hasCirc_dropColumn (by is_proj) (by is_proj) (by is_proj)
      refine (rest.share (image.share (pivot.share rows))).mono ?_
      simp only [len_bits, Fintype.card_fin]
      have le : c + 1 ≤ m := by omega
      nlinarith [Nat.mul_le_mul le le, Nat.mul_le_mul_left m le]
    · simp only [dropColumn_combine]
      refine ⟨Fin.cases ?_ fun i => ?_, (dropColumn_surjective _).comp (spec _).2⟩
      · show dropColumn (a D) _ (a D) = 0
        funext j
        simp [dropColumn, dot_firstOne_smul, F2.module_add_self]
      · rw [(spec fun i => D i.succ).1 i]
        funext j
        simp [dropColumn]

end ConstantNoise
