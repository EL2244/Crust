import LatticeGap.Gaussian.Basis
import LatticeGap.Smoothing.RandomMatrix
import LatticeGap.Statements
/-!
# The smoothing theorem (Theorem 10.1)

In coordinates, the mass of `L ⊗ qΛ_A*` is `dualSum`. Its mean over `A` is at most `rankSum`, which is close to 1.
-/
noncomputable section
namespace LatticeGap
open Filter Matrix Real

namespace Smoothing
variable {n N q : ℕ} [Fact q.Prime] {B : Fin n → Space N}

/-- The pair of tuples of lattice vectors with the given coordinates. -/
private def tuples (B : Fin n → Space N) (Z : (Fin (side n) → Fin n → ℤ) × (Fin (side n) → Fin n → ℤ)) :
    (Fin (side n) → Space N) × (Fin (side n) → Space N) :=
  (fun i => latticePoint B (Z.1 i), fun i => latticePoint B (Z.2 i))

omit [Fact q.Prime] in
private theorem linear (A : Mat n q) (Z : Fin (side n) → Fin n → ℤ) (j) (u : Fin n → ℤ) :
    ∑ i, ((A i j).val : ℝ) • latticePoint B (Z i) + (q : ℝ) • latticePoint B u =
      latticePoint B fun l => ∑ i, (A i j).val * Z i l + q * u l := by
  simp only [latticePoint, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, add_smul, Finset.sum_smul,
    mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]

omit [Fact q.Prime] in
private theorem exists_tuples {A : Mat n q} {Y} (hY : Y ∈ tensorDual (lattice B) A) : ∃ Z, tuples B Z = Y := by
  obtain ⟨Y₁, Y₂⟩ := Y
  choose Z₁ h₁ using fun i => mem_lattice.1 (hY.1 i)
  obtain rfl : (fun i => latticePoint B (Z₁ i)) = Y₁ := funext h₁
  have second (j) : ∃ z, latticePoint B z = Y₂ j := by
    obtain ⟨_, mem, e⟩ := hY.2 j
    obtain ⟨u, rfl⟩ := mem_lattice.1 mem
    exact ⟨_, (e.trans (linear A Z₁ j u)).symm⟩
  choose Z₂ h₂ using second
  exact ⟨(Z₁, Z₂), Prod.ext rfl (funext h₂)⟩

private theorem tuples_mem_iff (hB : LinearIndependent ℝ B) (A : Mat n q) (Z) :
    tuples B Z ∈ tensorDual (lattice B) A ↔ residues q Z.2 = Aᵀ * residues q Z.1 := by
  refine ⟨fun h => Matrix.ext fun j l => ?_, fun h => ⟨fun i => latticePoint_mem B _, fun j => ?_⟩⟩
  · obtain ⟨_, mem, e⟩ := h.2 j
    obtain ⟨u, rfl⟩ := mem_lattice.1 mem
    simp [residues, Matrix.mul_apply, latticePoint_injective hB (e.trans (linear A Z.1 j u))]
  · choose u hu using fun l => (ZMod.intCast_zmod_eq_zero_iff_dvd (Z.2 j l - ∑ i, (A i j).val * Z.1 i l) q).1
      (by simpa [sub_eq_zero, residues, Matrix.mul_apply] using congrFun (congrFun h j) l)
    exact ⟨_, latticePoint_mem B u,
      (congrArg (latticePoint B) (funext fun l => eq_add_of_sub_eq' (hu l))).trans (linear A Z.1 j u).symm⟩

/-- The mass of `L ⊗ qΛ_A*`, as a sum over classes modulo `q`. -/
theorem hasSum_tensorDual (hB : LinearIndependent ℝ B) {T : ℝ} (hT : 0 < T) (A : Mat n q) :
    HasSum (fun Y : tensorDual (lattice B) A => ∏ i, rho T (Y.val.1 i) * rho T (Y.val.2 i))
      (dualSum (classMass (atWidth (gram ℝ B) T)) A) := by
  have hS := posDef_atWidth (posDef_gram_of_linearIndependent hB) hT
  let e : {Z // tuples B Z ∈ tensorDual (lattice B) A} ≃ tensorDual (lattice B) A := by
    refine .ofBijective (fun Z => ⟨tuples B Z, Z.2⟩) ⟨fun Z Z' h => Subtype.ext (Prod.ext ?_ ?_), fun ⟨Y, hY⟩ => ?_⟩
    · exact funext fun i => latticePoint_injective hB (congrArg (·.val.1 i) h)
    · exact funext fun i => latticePoint_injective hB (congrArg (·.val.2 i) h)
    obtain ⟨Z, rfl⟩ := exists_tuples hY
    exact ⟨⟨Z, hY⟩, rfl⟩
  have sum := hasSum_sum (s := .univ) fun (Y : Matrix (Fin (side n)) (Fin n) (ZMod q)) _ =>
    (hasSum_residues hS Y).mul_real (hasSum_residues hS (Aᵀ * Y))
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at sum
  refine e.hasSum_iff.1 (((Subtype.val_injective.hasSum_iff fun Z hZ => ?_).2 sum).congr_fun fun Z => ?_)
  · rw [ite_eq_right fun h => hZ ⟨⟨Z, (tuples_mem_iff hB A Z).2 h⟩, rfl⟩, mul_zero]
  · rw [Function.comp_apply, Function.comp_apply, ite_eq_left ((tuples_mem_iff hB A Z).1 Z.2), Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => rho_eq_weight B T (ofInt (Z.val.1 i)))
      (Finset.prod_congr rfl fun i _ => rho_eq_weight B T (ofInt (Z.val.2 i)))

end Smoothing

/-- **Theorem 10.1.** -/
theorem smoothing : Smoothing := by
  filter_upwards [rankSum_classMass_le] with n bound q _ prime hq N B hB light
  have := Fact.mk prime
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 prime.pos
  refine ⟨_, ?_, Smoothing.hasSum_tensorDual hB (by positivity)⟩
  rw [atWidth, mul_pow, sq_sqrt pos.le]
  exact (ex_dualSum_le (classMass_nonneg _)).trans
    (bound q hq _ (posDef_gram_of_linearIndependent hB) (mass_one_lattice hB ▸ light))

end LatticeGap
