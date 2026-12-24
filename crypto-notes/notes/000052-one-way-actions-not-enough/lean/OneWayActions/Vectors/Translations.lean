import OneWayActions.Towers.Linear
import OneWayActions.Actions.InQuotients
import Shared.Cryptography.Definitions.Attackers
import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.Triangular
import Shared.LinearAlgebra.Rank
import Shared.LinearAlgebra.Growth

/-!
# Binary vectors, seen through random parities

For Theorem 1.1 our positions are the vectors of `n` bits, and a hash consists of at most `2 n / 5` random parities
(Sections 2.2 and 7.2). A secret of `n / 2` bits is added to the first half of a vector. The secret is longer than the hash.
So many secrets have the same hash, and nearly always every hash is that of some secret.
-/

noncomputable section
namespace OneWayActions.Vectors
open Complexity Cryptography Matrix Shared

/-- The towers of linear hashes on binary vectors. -/
@[reducible] def towers : Towers Str :=
  have small : PolyBounded fun n => n + 5000 * Fintype.card F2 ^ 5 := by fun_prop
  { tower n := linearTower F2 (Fin n) 0 (2 * n / 5)
    degree := small.choose
    card_le n := le_of_eq_of_le (by simp) (Nat.pow_le_pow_right two_pos ((Nat.le_add_right n _).trans (small.choose_spec n)))
    loss_le n := (Nat.le_add_left _ n).trans (small.choose_spec n) }

variable {n : ℕ}

/-- A vector of `n / 2` bits, followed by zeros. -/
def pad : Str (n / 2) →+ Str n := Function.ExtendByZero.hom F2 (Fin.castLE (n.div_le_self 2))

theorem pad_castLE (v : Str (n / 2)) (i : Fin (n / 2)) : pad v (i.castLE (n.div_le_self 2)) = v i :=
  (Fin.castLE_injective _).extend_apply v 0 i

theorem pad_of_le (v : Str (n / 2)) {i : Fin n} (le : n / 2 ≤ i) : pad v i = 0 :=
  Function.extend_apply' v (0 : Str n) i fun ⟨k, eq⟩ => le.not_gt (eq ▸ k.2)

theorem pad_injective : Function.Injective (pad (n := n)) := Function.extend_injective (Fin.castLE_injective _) 0

variable (n) in
/-- The group of secrets, written multiplicatively. -/
abbrev Secret : Type := Multiplicative (Str (n / 2))

/-- A secret is added to the first half of a vector. -/
instance : MulAction (Secret n) (Str n) := .compHom _ (pad (n := n)).toMultiplicative

theorem smul_def (k : Secret n) (z : Str n) : k • z = pad k.toAdd + z := rfl

/-- The hash of a sum is the sum of the hashes. -/
theorem invariant : (towers.tower n).Invariant (Secret n) := fun _ W k z z' (same : W *ᵥ z = W *ᵥ z') =>
  show W *ᵥ (k • z) = W *ᵥ (k • z') by rw [smul_def, smul_def, mulVec_add, mulVec_add, same]

/-- Few parities leave many secrets with the hash zero. -/
theorem many_in_kernel {j : ℕ} (le : j ≤ 2 * n / 5) (W : Matrix (Fin (rowsAt F2 0 j)) (Fin n) F2) :
    2 ^ (n / 10) ≤ Nat.card {v : Str (n / 2) // W *ᵥ pad v = 0} := by
  let φ := W.mulVecLin.toAddMonoidHom.comp pad
  have values : φ.ker.index ≤ 2 ^ j :=
    (AddSubgroup.index_ker φ).trans_le ((Finite.card_subtype_le _).trans (by simp [rowsAt_two]))
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos j)
  calc 2 ^ (n / 10) * 2 ^ j ≤ 2 ^ (n / 2) := pow_add 2 _ j ▸ Nat.pow_le_pow_right two_pos (by omega)
    _ = Nat.card φ.ker * φ.ker.index := by rw [AddSubgroup.card_mul_index]; simp
    _ ≤ _ := Nat.mul_le_mul_left _ values

/-- **A hash does not determine the secret.** -/
theorem hasLargeClasses (start : Law (Str n)) {N : ℝ} (le : N ≤ 2 ^ (n / 10)) :
    (towers.tower n).HasLargeClasses (Secret n) start N := fun j low W z _ => by
  have same : Nat.card {v : Str (n / 2) // W *ᵥ pad v = 0} = Nat.card {k : Secret n // W *ᵥ (k • z) = W *ᵥ z} :=
    Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd fun v => by simp [smul_def, mulVec_add])
  exact le.trans (by exact_mod_cast (many_in_kernel low W).trans_eq same)

/-- The secrets nearly always hash onto all values, since the first half of the matrix nearly always has full rank. -/
theorem pr_not_onto_le (j : ℕ) :
    ((unif (Matrix (Fin j) (Fin n) F2)).pr fun W => ¬Function.Surjective fun v => W *ᵥ pad v) ≤ 2 ^ j / 2 ^ (n / 2) := by
  let half (W : Matrix (Fin j) (Fin n) F2) := W.submatrix id (Fin.castLE (n.div_le_self 2))
  have hash_pad (W v) : half W *ᵥ v = W *ᵥ pad v := funext fun a =>
    Fintype.sum_of_injective _ (Fin.castLE_injective (n.div_le_self 2)) _ _
      (fun i outside => by rw [pad_of_le v (not_lt.1 fun h => outside ⟨⟨i, h⟩, rfl⟩), mul_zero])
      fun i => by rw [pad_castLE]; rfl
  calc _ ≤ (law half).pr fun A => A.rank ≠ Fintype.card (Fin j) := by
        rw [law, Law.pr_map]
        refine Law.pr_mono _ fun W => mt fun full y => ?_
        obtain ⟨v, eq⟩ := rank_eq_card_height_iff_surjective.1 full y
        exact ⟨v, (hash_pad W v).symm.trans eq⟩
    _ ≤ 2 ^ j / 2 ^ (n / 2) := by
        rw [law_submatrix Function.injective_id (Fin.castLE_injective _)]
        exact pr_rank_ne_card_height_le.trans (by simp)

/-- **A hash does not show the orbit.** -/
theorem mergesOrbits (start : Law (Str n)) {ε : ℝ} (le : 1 / 2 ^ (n / 10) ≤ ε) :
    (towers.tower n).MergesOrbits (Secret n) start 1 ε := fun j (low : j ≤ 2 * n / 5) => by
  classical
  calc _ ≤ (unif (Matrix (Fin (rowsAt F2 0 j)) (Fin n) F2)).pr fun W => ¬Function.Surjective fun v => W *ᵥ pad v := by
        rw [Law.pr_eq (unif _)]
        refine Law.ex_mono _ fun W => ?_
        split_ifs with onto
        · refine (Law.pr_eq_zero _ fun z => not_not.2 ?_).le
          obtain ⟨v, eq : W *ᵥ pad v = _⟩ := onto (W *ᵥ z.2 0 - W *ᵥ z.1 0)
          have moves : W *ᵥ (pad v + z.1 0) = W *ᵥ z.2 0 := by rw [mulVec_add, eq, sub_add_cancel]
          exact ⟨.ofAdd v, Fin.forall_fin_one.2 moves⟩
        · exact Law.pr_le_one _ _
    _ ≤ 2 ^ j / 2 ^ (n / 2) := (pr_not_onto_le _).trans_eq (by simp [rowsAt_two])
    _ ≤ 1 / 2 ^ (n / 10) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ ε := le

/-! ## The orbits -/

variable (n) in
/-- A vector with `n / 2 + r` random bits, followed by zeros. The last `r` of them name its orbit. -/
def start (r : ℕ) : Law (Str n) := Law.pi fun i : Fin n => if i < n / 2 + r then unif F2 else .pure 0

theorem start_map_smul (r : ℕ) (k : Secret n) : (start n r).map (k • ·) = start n r := by
  refine (Law.pi_map _ fun i b => pad k.toAdd i + b).symm.trans (congrArg Law.pi (funext fun i => ?_))
  split_ifs with random
  · exact law_add_left _
  · simp [pad_of_le _ (show n / 2 ≤ i by omega)]

/-- Two vectors are in one orbit if they have the same second half. -/
theorem exists_smul_eq_iff (z z' : Str n) : (∃ k : Secret n, k • z = z') ↔ ∀ i : Fin n, n / 2 ≤ i → z' i = z i := by
  refine ⟨fun ⟨k, eq⟩ i le => by simp [← eq, smul_def, pad_of_le _ le], fun same => ?_⟩
  refine ⟨.ofAdd fun i => (z' - z) (i.castLE (n.div_le_self 2)), funext fun i => ?_⟩
  rcases lt_or_ge i.val (n / 2) with first | second
  · exact add_eq_of_eq_sub (pad_castLE _ ⟨i, first⟩)
  · simp [smul_def, pad_of_le _ second, same i second]

/-- So there are `2 ^ r` orbits of equal probability. -/
theorem pr_orbit {r : ℕ} (fits : 2 * r ≤ n) {z : Str n} (possible : z ∈ (start n r).support) :
    ((start n r).pr fun z' => ∃ k : Secret n, k • z = z') = 1 / 2 ^ r := by
  have bit (i : Fin n) : ((if i < n / 2 + r then unif F2 else .pure 0).pr fun b => n / 2 ≤ i → b = z i) =
      if i.val ∈ Finset.Ico (n / 2) (n / 2 + r) then 1 / 2 else 1 := by
    by_cases random : i < n / 2 + r
    · by_cases named : n / 2 ≤ i <;> simp [random, named, ← Law.mass_def, mass_unif]
    · have zero : z i = 0 := by simpa [random] using Law.mem_support_pi.1 possible i
      simp [random, zero, Law.pr_pure]
  have inside : Finset.Ico (n / 2) (n / 2 + r) ⊆ Finset.range n := fun i mem =>
    Finset.mem_range.2 (by have := Finset.mem_Ico.1 mem; omega)
  calc _ = ∏ i : Fin n, if i.val ∈ Finset.Ico (n / 2) (n / 2 + r) then (1 / 2 : ℝ) else 1 := by
        rw [Law.pr_congr _ (exists_smul_eq_iff z), start, Law.pr_pi_forall _ fun (i : Fin n) b => n / 2 ≤ i → b = z i]
        exact Finset.prod_congr rfl fun i _ => bit i
    _ = ∏ _i ∈ Finset.Ico (n / 2) (n / 2 + r), (1 / 2 : ℝ) := by
        rw [Fin.prod_univ_eq_prod_range fun i => if i ∈ Finset.Ico (n / 2) (n / 2 + r) then (1 / 2 : ℝ) else 1,
          Finset.prod_ite_mem, Finset.inter_eq_right.2 inside]
    _ = 1 / 2 ^ r := by simp

end OneWayActions.Vectors
