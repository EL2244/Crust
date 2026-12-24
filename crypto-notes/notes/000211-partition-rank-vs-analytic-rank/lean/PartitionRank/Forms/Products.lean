import PartitionRank.Forms.Bias
import PartitionRank.Multilinear.Zeros

/-! # A short sum of products is biased -/

namespace PartitionRank

open Function Finset Pointwise

variable {ι : Type} [DecidableEq ι] [Fintype ι] {K : Type} [Field K]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {P P' : (∀ i, V i) → K} {T : MultilinearMap K V K}
  {m n : ℕ}

theorem isProduct_iff : IsProduct P ↔ ∃ (S : Finset ι) (a b : (∀ i, V i) → K), S.Nonempty ∧ Sᶜ.Nonempty ∧
    IsMultilinearIn K S a ∧ IsMultilinearIn K Sᶜ b ∧ ∀ x, P x = a x * b x :=
  ⟨fun ⟨S, a, b, hS, hS', eq⟩ => ⟨S, _, _, hS, hS', ⟨a, fun _ => rfl⟩, ⟨b, fun _ => rfl⟩, eq⟩,
    fun ⟨S, _, _, hS, hS', ⟨a, ha⟩, ⟨b, hb⟩, eq⟩ => ⟨S, a, b, hS, hS', fun x => by rw [eq, ha, hb]⟩⟩

theorem isSumOfProducts_iff : IsSumOfProducts P m ↔ P ∈ m • {Q : (∀ i, V i) → K | IsProduct Q} := by
  simp [Set.mem_nsmul_iff_sum, IsSumOfProducts, funext_iff, eq_comm]

theorem IsSumOfProducts.add (h : IsSumOfProducts P m) (h' : IsSumOfProducts P' n) :
    IsSumOfProducts (P + P') (m + n) := by
  simp only [isSumOfProducts_iff, add_nsmul] at *
  exact Set.add_mem_add h h'

theorem IsSumOfProducts.prank_le (h : IsSumOfProducts T m) : prank T ≤ m := Nat.sInf_le h

theorem IsSumOfProducts.shortest (h : IsSumOfProducts T m) : IsSumOfProducts T (prank T) :=
  Nat.sInf_mem (s := {m | IsSumOfProducts T m}) ⟨m, h⟩

/-- **Kazhdan–Ziegler and Lovett.** Each product has a factor that ignores the `i`-th argument. If these `m` factors all
vanish, which happens with probability at least `q^(-m)`, then `T` vanishes identically in that argument. -/
theorem IsSumOfProducts.arank_le [Fintype K] [∀ i, Fintype (V i)] [Nontrivial ι] (h : IsSumOfProducts T m) :
    arank T ≤ m := by
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  obtain ⟨P, hP, sum⟩ := h
  have factor (j) : ∃ (S : Finset ι) (a : (∀ i, V i) → K),
      S.Nonempty ∧ IsMultilinearIn K S a ∧ ∀ x v, a x = 0 → P j (update x i v) = 0 := by
    obtain ⟨S, a, b, hS, hS', ha, hb, eq⟩ := isProduct_iff.1 (hP j)
    by_cases hi : i ∈ S
    · exact ⟨Sᶜ, b, hS', hb, fun x v zero => by rw [eq, hb.update_of_notMem (by simpa), zero, mul_zero]⟩
    · exact ⟨S, a, hS, ha, fun x v zero => by rw [eq, ha.update_of_notMem hi, zero, zero_mul]⟩
  choose S a hS ha kills using factor
  have biased : 1 ≤ (Fintype.card K : ℝ) ^ m * bias T := by
    rw [bias_eq_pr T i]
    refine (one_le_mul_pr_forall_zero hS ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Law.pr_mono _ fun x zero v => (sum _).trans (sum_eq_zero fun j _ => kills j x v (zero j))
  rwa [arank, ← Real.logb_inv, Real.logb_le_iff_le_rpow (one_lt_card K) (inv_pos.2 (bias_pos T)), Real.rpow_natCast,
    inv_le_iff_one_le_mul₀ (bias_pos T)]

end PartitionRank
