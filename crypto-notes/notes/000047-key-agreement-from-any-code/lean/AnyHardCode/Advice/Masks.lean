import AnyHardCode.Codes.Matrices
import AnyHardCode.Definitions.Advice
import Shared.LinearAlgebra.Growth

/-! # The masks as a group of matrices -/

noncomputable section
namespace AnyHardCode
open Matrix

variable {F : Type} [Field F] {n : ℕ} {h : GL (Fin n) F}

/-- Matrices act on the right, so passing to them reverses products. -/
def Mask.toGL : (Mask F n)ᵐᵒᵖ →* GL (Fin n) F := MonoidHom.toHomUnits
  { toFun g := g.unop.toMatrix
    map_one' := ext_iff_vecMul.2 fun v => by simp [vecMul_toMatrix]
    map_mul' g g' := ext_iff_vecMul.2 fun v => by simp [← vecMul_vecMul, vecMul_toMatrix, onWords_mul] }

theorem Mask.mem_range_toGL : h ∈ toGL.range ↔ IsMask h.val := by simp [isMask_iff, toGL, Units.ext_iff]

theorem mon_eq_range : Mon F n = Mask.toGL.range :=
  Subgroup.closure_eq_of_le _ (fun _ => Mask.mem_range_toGL.2) fun _ mem => Subgroup.subset_closure (Mask.mem_range_toGL.1 mem)

/-- The masks generate nothing else. -/
theorem mem_mon : h ∈ Mon F n ↔ IsMask h.val := by rw [mon_eq_range, Mask.mem_range_toGL]

/-- There are `n! (q - 1)ⁿ` masks, so only small primes divide their number. -/
theorem le_of_prime_dvd_card_mon [Finite F] {p : ℕ} (prime : p.Prime) (divides : p ∣ Nat.card (Mon F n)) :
    p ≤ n + Nat.card F := by
  have order : Nat.card (Mask F n)ᵐᵒᵖ = n.factorial * Nat.card Fˣ ^ n := by
    rw [← Nat.card_congr (Mask.equivProd.symm.trans MulOpposite.opEquiv), Nat.card_prod, Nat.card_perm, Nat.card_fun,
      Nat.card_fin]
  rw [mon_eq_range] at divides
  obtain permutations | scalars := prime.dvd_mul.1 (order ▸ divides.trans (Subgroup.card_range_dvd _))
  · exact le_add_right (prime.dvd_factorial.1 permutations)
  · have := Nat.le_of_dvd Nat.card_pos (prime.dvd_of_dvd_pow scalars)
    rw [Nat.card_units] at this
    omega

/-- An element of `Mon F n` as a plain matrix. -/
def Mon.toMatrix : Mon F n →* Mat F n := (Units.coeHom _).comp (Mon F n).subtype

theorem Mon.toMatrix_injective : Function.Injective (toMatrix : Mon F n → Mat F n) :=
  Units.val_injective.comp Subtype.val_injective

@[simp] theorem Mon.isMask (h : Mon F n) : IsMask (toMatrix h) := mem_mon.1 h.2

theorem IsMask.exists_mon {M : Mat F n} (mask : IsMask M) : ∃ h : Mon F n, Mon.toMatrix h = M := by
  obtain ⟨g, rfl⟩ := isMask_iff.1 mask
  exact ⟨⟨Mask.toGL (.op g), mem_mon.2 mask⟩, rfl⟩

open Complexity Shared in
variable (F) in
theorem polyBounded_log_card_mon [Finite F] [Bits F] [Faithful F] : PolyBounded fun n => Nat.log 2 (Nat.card (Mon F n)) := by
  refine .mono (g := fun n => n * (n * len F)) (by fun_prop) fun n => ?_
  have := Fintype.ofFinite F
  grw [Nat.card_le_card_of_injective _ Mon.toMatrix_injective, Nat.card_eq_fintype_card, card_le_two_pow_len]
  simp [Nat.log_pow]

/-! ## The action on codes -/

open LinearCode
open scoped RightActions

open scoped Pointwise in
instance : MulAction (Mon F n)ᵐᵒᵖ (Code F n) := .compHom _ (Mon.toMatrix (F := F) (n := n)).op

theorem Mon.ofGenerator_mul (x : Mat F n) (h : Mon F n) : ofGenerator (x * toMatrix h) = ofGenerator x <• h :=
  AnyHardCode.ofGenerator_mul x _

theorem Mon.unmasks_iff {x y : Mat F n} {h : Mon F n} : Unmasks x y (toMatrix h) ↔ ofGenerator x <• h = ofGenerator y := by
  simp [Unmasks, Mon.ofGenerator_mul]

theorem Mon.exists_unmasks_iff {x y : Mat F n} : (∃ h, Unmasks x y h) ↔ ∃ h : Mon F n, ofGenerator x <• h = ofGenerator y := by
  refine ⟨fun ⟨M, unmasks⟩ => ?_, fun ⟨h, maps⟩ => ⟨_, Mon.unmasks_iff.2 maps⟩⟩
  obtain ⟨h, rfl⟩ := unmasks.1.exists_mon
  exact ⟨h, Mon.unmasks_iff.1 unmasks⟩

end AnyHardCode
