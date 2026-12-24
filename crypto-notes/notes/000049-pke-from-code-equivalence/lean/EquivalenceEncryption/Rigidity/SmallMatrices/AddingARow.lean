import EquivalenceEncryption.Rigidity.Modules.CyclicQuotients
import EquivalenceEncryption.Rigidity.Modules.Invariants

/-! # Adding a row and a column to a matrix (Steps 1 and 4 of Lemma 10.4)

An entry of the Weyr characteristic rises by at most 1, and only if `u(v)` vanishes there, where `v` is the new row without its
diagonal entry. If an eigenspace grows, then the diagonal entry is determined too. The paper gets this from a determinant over the
algebraic closure. Here two values of the entry are compared directly, over the field itself. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Matrix Fin
open scoped Classical
variable {F : Type} [Field F] {n : ℕ} {π : F[X]}

/-- Drops the last coordinate. -/
def front : (Fin (n + 1) → F) →ₗ[F] Fin n → F := LinearMap.funLeft F F castSucc

/-- The last unit vector `e`. -/
def lastUnit : Fin (n + 1) → F := snoc 0 1

theorem front_snoc (y : Fin n → F) (a : F) : front (snoc y a : Fin (n + 1) → F) = y := by
  ext i
  simp [front]

theorem front_lastUnit : front (lastUnit : Fin (n + 1) → F) = 0 := front_snoc 0 1

theorem eq_add_smul_lastUnit {y z : Fin (n + 1) → F} (same : front y = front z) : y = z + (y (last n) - z (last n)) • lastUnit :=
  funext <| lastCases (by simp [lastUnit]) fun i => by simp [lastUnit, show y i.castSucc = z i.castSucc from congrFun same i]

variable (N : Matrix (Fin (n + 1)) (Fin (n + 1)) F)

/-- The matrix without its last row and column. -/
def corner : Matrix (Fin n) (Fin n) F := N.submatrix castSucc castSucc

/-- The last row, without its diagonal entry. -/
def lastRow : Fin n → F := front (N (last n))

theorem front_vecMul (y : Fin (n + 1) → F) :
    front (N.vecMulLinear y) = (corner N).vecMulLinear (front y) + y (last n) • lastRow N :=
  funext fun _ => sum_univ_castSucc _

/-! ## The entries off the diagonal -/

/-- The cyclic submodule of `e` lies over that of the last row. -/
theorem mem_cyclic_lastUnit {y : Fin (n + 1) → F} (h : front y ∈ cyclic (corner N).vecMulLinear (lastRow N)) :
    y ∈ cyclic N.vecMulLinear lastUnit := by
  have row : lastRow N ∈ (cyclic N.vecMulLinear lastUnit).map front :=
    ⟨_, invariant_cyclic _ _ (self_mem_cyclic _ _), by rw [front_vecMul, front_lastUnit]; simp [lastUnit]⟩
  have invariant : (cyclic N.vecMulLinear lastUnit).map front ∈ End.invtSubmodule (corner N).vecMulLinear := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ (z (last n)) row)).1 ⟨_, invariant_cyclic _ _ hz, front_vecMul N z⟩
  obtain ⟨z, hz, same⟩ := cyclic_le row invariant h
  rw [eq_add_smul_lastUnit same.symm]
  exact add_mem hz (Submodule.smul_mem _ _ (self_mem_cyclic _ _))

/-- The new module modulo `⟨e⟩` is the old one modulo the cyclic submodule of the last row. -/
theorem isQuotient_lastUnit : IsQuotient N.vecMulLinear lastUnit (quotientOperator (corner N).vecMulLinear (lastRow N))
    ((cyclic (corner N).vecMulLinear (lastRow N)).mkQ ∘ₗ front) := by
  have old := isQuotient_mkQ (corner N).vecMulLinear (lastRow N)
  have hom : (cyclic (corner N).vecMulLinear (lastRow N)).mkQ ∘ₗ front ∈ Hom N.vecMulLinear (quotientOperator _ _) := fun y => by
    rw [LinearMap.comp_apply, front_vecMul, map_add, map_smul, old.eq_zero_iff.2 (self_mem_cyclic _ _), smul_zero, _root_.add_zero]
    exact old.hom _
  exact ⟨old.surjective.comp fun y => ⟨_, front_snoc y 0⟩, hom, le_antisymm
    (fun y hy => mem_cyclic_lastUnit N (old.eq_zero_iff.1 hy)) (cyclic_le (by simp [front_lastUnit]) (invariant_ker hom))⟩

/-- **Step 1.** The new Weyr characteristic is `μ - u(v) + u(e)`. So where an entry rises, it rises by 1, `u(v)` is 0 and `u(e)`
is 1. -/
theorem of_weyrOf_rises {ν : Index F} (rises : weyrOf (corner N) ν < weyrOf N ν) :
    weyrOf N ν = weyrOf (corner N) ν + 1 ∧ ν ∉ weyrDrop (corner N).vecMulLinear (lastRow N) ∧
      ν ∈ weyrDrop N.vecMulLinear lastUnit := by
  have old := (isQuotient_mkQ (corner N).vecMulLinear (lastRow N)).weyr_eq ν
  have new := (isQuotient_lastUnit N).weyr_eq ν
  unfold weyrOf at rises ⊢
  split at old <;> split at new <;> first | omega | exact ⟨by omega, ‹_›, ‹_›⟩

/-! ## The diagonal entry -/

/-- If a kernel grows, then one of its vectors uses the new coordinate. -/
theorem exists_last_ne_zero {f : F[X]} (grows : nullity (corner N).vecMulLinear f < nullity N.vecMulLinear f) :
    ∃ y, aeval N.vecMulLinear f y = 0 ∧ y (last n) ≠ 0 := by
  by_contra! zero
  let K := LinearMap.ker (aeval N.vecMulLinear f)
  have invariant : ∀ x ∈ K, N.vecMulLinear x ∈ K :=
    invariant_ker (B := N.vecMulLinear) fun x => (map_aeval (τ := N.vecMulLinear) (mem_Hom.2 fun _ => rfl) f x).symm
  have hom : front ∘ₗ K.subtype ∈ Hom (N.vecMulLinear.restrict invariant) (corner N).vecMulLinear := fun y =>
    (front_vecMul N y).trans (by rw [zero y y.2, zero_smul, _root_.add_zero]; rfl)
  have maps (y) (hy : y ∈ K) : front y ∈ LinearMap.ker (aeval (corner N).vecMulLinear f) := by
    have killed : aeval (N.vecMulLinear.restrict invariant) f ⟨y, hy⟩ = 0 :=
      Subtype.ext ((map_aeval (τ := K.subtype) (B := N.vecMulLinear) (mem_Hom.2 fun _ => rfl) f _).trans hy)
    exact (map_aeval hom f ⟨y, hy⟩).symm.trans (by rw [killed, map_zero])
  refine grows.not_ge (LinearMap.finrank_le_finrank_of_injective (f := front.restrict maps) fun y z same => Subtype.ext ?_)
  simpa [zero y y.2, zero z z.2] using eq_add_smul_lastUnit (y := y.val) (z := z.val) (congrArg Subtype.val same)

section
variable {V : Type} [AddCommGroup V] [Module F V] {A A' : V →ₗ[F] V} {e y : V}

theorem notMem_range_of_mem_weyrDrop [FiniteDimensional F V] (hπ : MonicIrreducible π) (h : (π, 0, 0) ∈ weyrDrop A e) :
    e ∉ LinearMap.range (aeval A π) := fun mem => by
  have count := card_block_inter_weyrDrop A e hπ 1
  rw [pow_one, inf_eq_right.2 (cyclic_le mem (invariant_range_aeval A π))] at count
  have pos : 0 < (block π 1 ∩ weyrDrop A e).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_inter.2 ⟨mem_block.2 ⟨rfl, Nat.one_pos, hπ.natDegree_pos⟩, h⟩⟩
  omega

/-- Let `A - A'` map every vector to a multiple of `e`, and `y` to a non-zero one. If `π(A')` kills `y`, then `π(A) y = h(A) e`
for a non-zero `h` of smaller degree. As `h` is prime to `π`, the vector `e` lies in the image of `π(A)`. -/
theorem mem_range_of_perturbation {φ : V → F} (difference : ∀ x, A x = A' x + φ x • e) (moved : φ y ≠ 0)
    (hπ : MonicIrreducible π) (kills : aeval A' π y = 0) : e ∈ LinearMap.range (aeval A π) := by
  have horner (T : V →ₗ[F] V) (g : F[X]) (c : F) (x : V) : aeval T (X * g + C c) x = T (aeval T g x) + c • x := by
    rw [map_add, LinearMap.add_apply, aeval_mul_apply, aeval_X, aeval_C_apply]
  have expand (k : ℕ) (f : F[X]) (monic : f.Monic) (degree : f.natDegree = k + 1) :
      ∃ h : F[X], h ≠ 0 ∧ h.natDegree = k ∧ aeval A f y = aeval A' f y + aeval A h e := by
    induction k generalizing f with
    | zero =>
      obtain ⟨g, c, hg, constant, rfl⟩ := exists_horner monic degree
      obtain rfl := eq_one_of_monic_natDegree_zero hg constant
      refine ⟨C (φ y), C_ne_zero.2 moved, natDegree_C _, ?_⟩
      rw [horner, horner, aeval_C_apply, map_one, map_one, difference]
      exact _root_.add_right_comm ..
    | succ k ih =>
      obtain ⟨g, c, hg, smaller, rfl⟩ := exists_horner monic degree
      obtain ⟨h, nonzero, lower, value⟩ := ih g hg smaller
      have higher : (X * h + C (φ (aeval A' g y))).natDegree = k + 1 := by rw [natDegree_add_C, natDegree_X_mul nonzero, lower]
      refine ⟨_, ne_zero_of_natDegree_gt (n := k) (by omega), higher, ?_⟩
      rw [horner, horner, horner, value, map_add, difference]
      abel
  obtain ⟨h, nonzero, degree, value⟩ := expand _ π hπ.monic (Nat.sub_add_cancel hπ.natDegree_pos).symm
  obtain ⟨s, t, one⟩ : IsCoprime π h :=
    hπ.irreducible.coprime_iff_not_dvd.2 (not_dvd_of_natDegree_lt nonzero (by have := hπ.natDegree_pos; omega))
  rw [kills, _root_.zero_add] at value
  refine ⟨aeval A s e + aeval A t y, ?_⟩
  rw [map_add, ← aeval_mul_apply, ← aeval_mul_apply, mul_comm π, mul_comm π, aeval_mul_apply t, value, ← aeval_mul_apply,
    ← LinearMap.add_apply, ← map_add, one, map_one, End.one_apply]

end

/-- **Step 4.** At most one value of the new diagonal entry makes a given eigenspace grow. -/
theorem eq_of_eigenspace_grows {N N' : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hπ : MonicIrreducible π)
    (agree : ∀ i j, i ≠ last n ∨ j ≠ last n → N i j = N' i j) (grows : weyrOf (corner N) (π, 0, 0) < weyrOf N (π, 0, 0))
    (grows' : weyrOf (corner N') (π, 0, 0) < weyrOf N' (π, 0, 0)) : N = N' := by
  have difference (x : Fin (n + 1) → F) :
      N.vecMulLinear x = N'.vecMulLinear x + (x (last n) * (N (last n) (last n) - N' (last n) (last n))) • lastUnit := by
    have rows (i : Fin n) (j) := agree i.castSucc j (.inl (castSucc_lt_last i).ne)
    have columns (i) (j : Fin n) := agree i j.castSucc (.inr (castSucc_lt_last j).ne)
    refine funext (lastCases ?_ fun j => by simp [vecMul, dotProduct, lastUnit, columns])
    simp [vecMul, dotProduct, sum_univ_castSucc, lastUnit, rows, _root_.mul_sub]
  obtain ⟨y, kills, uses⟩ := exists_last_ne_zero N' (f := π) <| by
    simpa only [← weyr_first_mul_natDegree _ hπ] using Nat.mul_lt_mul_of_pos_right grows' hπ.natDegree_pos
  have diagonal : N (last n) (last n) = N' (last n) (last n) := by_contra fun ne =>
    notMem_range_of_mem_weyrDrop hπ (of_weyrOf_rises N grows).2.2
      (mem_range_of_perturbation difference (mul_ne_zero uses (sub_ne_zero.2 ne)) hπ kills)
  ext i j
  by_cases h : i = last n ∧ j = last n
  exacts [by rw [h.1, h.2, diagonal], agree i j (not_and_or.1 h)]

end EquivalenceEncryption.Rigidity
