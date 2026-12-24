import Shared.LinearAlgebra.Definitions.Tensors
import Shared.LinearAlgebra.Rank

/-! # Tensor rank

The least number of products is attained. Rank does not grow under linear maps, is subadditive and submultiplicative,
and is at least the rank of a flattening. -/

open Finset

namespace Shared

variable {F σ ι κ μ ι' κ' μ' : Type*} [Finite ι] [Finite κ] [Finite μ] [Finite ι'] [Finite κ'] [Finite μ']

section Semiring

variable [CommSemiring F]

/-- Any decomposition bounds the rank. -/
theorem tensorRank_le_card [Fintype σ] {T : ι → κ → μ → F} (a : σ → ι → F) (b : σ → κ → F) (c : σ → μ → F)
    (h : ∀ i j k, T i j k = ∑ s, a s i * b s j * c s k) : tensorRank T ≤ Fintype.card σ :=
  let e := (Fintype.equivFin σ).symm
  Nat.sInf_le ⟨a ∘ e, b ∘ e, c ∘ e, fun i j k => (h i j k).trans (e.sum_comp _).symm⟩

/-- A tensor is a sum of as many products as its rank. -/
theorem exists_eq_sum_tensorRank (T : ι → κ → μ → F) :
    ∃ (a : Fin (tensorRank T) → ι → F) (b : Fin (tensorRank T) → κ → F) (c : Fin (tensorRank T) → μ → F),
      ∀ i j k, T i j k = ∑ s, a s i * b s j * c s k := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin (ι × κ)).symm
  refine Nat.sInf_mem (s := {r | ∃ (a : Fin r → ι → F) (b : Fin r → κ → F) (c : Fin r → μ → F),
    ∀ i j k, T i j k = ∑ s, a s i * b s j * c s k})
    ⟨_, fun s i => if (e s).1 = i then 1 else 0, fun s j => if (e s).2 = j then 1 else 0, fun s => T (e s).1 (e s).2,
      fun i j k => ?_⟩
  rw [e.sum_comp fun p => (if p.1 = i then 1 else 0) * (if p.2 = j then 1 else 0) * T p.1 p.2 k]
  simp [Fintype.sum_prod_type]

theorem tensorRank_le_iff {T : ι → κ → μ → F} {r : ℕ} : tensorRank T ≤ r ↔
    ∃ (a : Fin r → ι → F) (b : Fin r → κ → F) (c : Fin r → μ → F), ∀ i j k, T i j k = ∑ s, a s i * b s j * c s k := by
  refine ⟨fun h => ?_, fun ⟨a, b, c, h⟩ => (tensorRank_le_card a b c h).trans_eq (Fintype.card_fin r)⟩
  induction r, h using Nat.le_induction with
  | base => exact exists_eq_sum_tensorRank T
  | succ r _ ih =>
    obtain ⟨a, b, c, h⟩ := ih
    exact ⟨Fin.cons 0 a, Fin.cons 0 b, Fin.cons 0 c, by simpa [Fin.sum_univ_succ] using h⟩

@[simp] theorem tensorRank_eq_zero_iff {T : ι → κ → μ → F} : tensorRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, tensorRank_le_iff]
  exact ⟨fun ⟨_, _, _, h⟩ => funext fun i => funext fun j => funext (h i j), fun h => ⟨0, 0, 0, h ▸ fun _ _ _ => rfl⟩⟩

theorem tensorRank_le_card_mul_card [Fintype ι] [Fintype κ] (T : ι → κ → μ → F) :
    tensorRank T ≤ Fintype.card ι * Fintype.card κ := by
  classical
  exact (tensorRank_le_card (σ := ι × κ) (fun p i => if p.1 = i then 1 else 0) (fun p j => if p.2 = j then 1 else 0)
    (fun p => T p.1 p.2) (by simp [Fintype.sum_prod_type])).trans_eq (Fintype.card_prod ι κ)

theorem tensorRank_swap (T : ι → κ → μ → F) : tensorRank (fun j i k => T i j k) = tensorRank T :=
  eq_of_forall_ge_iff fun r => by
    simp only [tensorRank_le_iff]
    constructor <;> exact fun ⟨a, b, c, h⟩ => ⟨b, a, c, fun i j k => (h j i k).trans (sum_congr rfl fun _ _ => by ring)⟩

theorem tensorRank_rotate (T : ι → κ → μ → F) : tensorRank (fun j k i => T i j k) = tensorRank T :=
  eq_of_forall_ge_iff fun r => by
    simp only [tensorRank_le_iff]
    exact ⟨fun ⟨b, c, a, h⟩ => ⟨a, b, c, fun i j k => (h j k i).trans (sum_congr rfl fun _ _ => by ring)⟩,
      fun ⟨a, b, c, h⟩ => ⟨b, c, a, fun j k i => (h i j k).trans (sum_congr rfl fun _ _ => by ring)⟩⟩

/-- Deleting, repeating and renaming indices does not raise the rank. -/
theorem tensorRank_le_of_eq_comp {S : ι' → κ' → μ' → F} {T : ι → κ → μ → F} (f : ι' → ι) (g : κ' → κ) (h : μ' → μ)
    (e : ∀ i j k, S i j k = T (f i) (g j) (h k)) : tensorRank S ≤ tensorRank T :=
  let ⟨a, b, c, hT⟩ := exists_eq_sum_tensorRank T
  tensorRank_le_iff.2 ⟨fun s => a s ∘ f, fun s => b s ∘ g, fun s => c s ∘ h, fun i j k => (e i j k).trans (hT _ _ _)⟩

/-- Linear maps on the three factors do not raise the rank. -/
theorem tensorRank_restrict_le [Fintype ι] [Fintype κ] [Fintype μ] (T : ι → κ → μ → F) (A : Matrix ι' ι F)
    (B : Matrix κ' κ F) (C : Matrix μ' μ F) :
    tensorRank (fun x y z => ∑ i, ∑ j, ∑ k, A x i * B y j * C z k * T i j k) ≤ tensorRank T := by
  obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank T
  refine tensorRank_le_iff.2 ⟨fun s x => ∑ i, A x i * a s i, fun s y => ∑ j, B y j * b s j, fun s z => ∑ k, C z k * c s k,
    fun x y z => Eq.symm ?_⟩
  have expand (u : ι → F) (v : κ → F) (w : μ → F) :
      (∑ i, u i) * (∑ j, v j) * (∑ k, w k) = ∑ i, ∑ j, ∑ k, u i * v j * w k := by
    rw [mul_assoc, sum_mul_sum univ univ v w, sum_mul]
    simp only [mul_sum, mul_assoc]
  simp only [expand]
  simp only [h, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ => sum_comm.trans
    (sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_)))
  ring

theorem tensorRank_map_le {F' : Type*} [CommSemiring F'] (f : F →+* F') (T : ι → κ → μ → F) :
    tensorRank (fun i j k => f (T i j k)) ≤ tensorRank T := by
  obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank T
  exact tensorRank_le_iff.2 ⟨fun s i => f (a s i), fun s j => f (b s j), fun s k => f (c s k), fun i j k => by
    simp only [h, map_sum, map_mul]⟩

theorem tensorRank_smul_le (x : F) (T : ι → κ → μ → F) : tensorRank (x • T) ≤ tensorRank T := by
  obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank T
  exact tensorRank_le_iff.2 ⟨x • a, b, c, fun i j k => by simp only [Pi.smul_apply, smul_eq_mul, h, mul_sum, mul_assoc]⟩

theorem tensorRank_add_le (S T : ι → κ → μ → F) : tensorRank (S + T) ≤ tensorRank S + tensorRank T := by
  obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank S
  obtain ⟨a', b', c', h'⟩ := exists_eq_sum_tensorRank T
  refine (tensorRank_le_card (Sum.elim a a') (Sum.elim b b') (Sum.elim c c') fun i j k => ?_).trans_eq (by simp)
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (h i j k) (h' i j k)

theorem tensorRank_sum_le (s : Finset σ) (T : σ → ι → κ → μ → F) :
    tensorRank (∑ x ∈ s, T x) ≤ ∑ x ∈ s, tensorRank (T x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (tensorRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The rank of a Kronecker product is at most the product of the ranks. -/
theorem tensorRank_kronecker_le (S : ι → κ → μ → F) (T : ι' → κ' → μ' → F) :
    tensorRank (fun (i : ι × ι') (j : κ × κ') (k : μ × μ') => S i.1 j.1 k.1 * T i.2 j.2 k.2) ≤
      tensorRank S * tensorRank T := by
  obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank S
  obtain ⟨a', b', c', h'⟩ := exists_eq_sum_tensorRank T
  refine (tensorRank_le_card (σ := Fin _ × Fin _) (fun s i => a s.1 i.1 * a' s.2 i.2) (fun s j => b s.1 j.1 * b' s.2 j.2)
    (fun s k => c s.1 k.1 * c' s.2 k.2) fun i j k => ?_).trans_eq (by simp)
  rw [h, h', sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-! ## Tensors of any order -/

variable {d : ℕ} {α : Fin d → Type*} [∀ j, Finite (α j)]

theorem tensorRankOfOrder_le_card [Fintype σ] {T : (∀ j, α j) → F} (c : σ → F) (v : σ → ∀ j, α j → F)
    (h : ∀ x, T x = ∑ s, c s * ∏ j, v s j (x j)) : tensorRankOfOrder T ≤ Fintype.card σ :=
  let e := (Fintype.equivFin σ).symm
  Nat.sInf_le ⟨c ∘ e, v ∘ e, fun x => (h x).trans (e.sum_comp _).symm⟩

theorem tensorRankOfOrder_le_iff {T : (∀ j, α j) → F} {r : ℕ} : tensorRankOfOrder T ≤ r ↔
    ∃ (c : Fin r → F) (v : Fin r → ∀ j, α j → F), ∀ x, T x = ∑ s, c s * ∏ j, v s j (x j) := by
  refine ⟨fun h => ?_, fun ⟨c, v, h⟩ => (tensorRankOfOrder_le_card c v h).trans_eq (Fintype.card_fin r)⟩
  induction r, h using Nat.le_induction with
  | base =>
    classical
    have := Fintype.ofFinite (∀ j, α j)
    let e := (Fintype.equivFin (∀ j, α j)).symm
    refine Nat.sInf_mem (s := {r | ∃ (c : Fin r → F) (v : Fin r → ∀ j, α j → F), ∀ x, T x = ∑ s, c s * ∏ j, v s j (x j)})
      ⟨_, fun s => T (e s), fun s j y => if e s j = y then 1 else 0, fun x => ?_⟩
    rw [e.sum_comp fun y => T y * ∏ j, if y j = x j then 1 else 0, Fintype.sum_eq_single x fun y hy => ?_]
    · simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]
  | succ r _ ih =>
    obtain ⟨c, v, h⟩ := ih
    exact ⟨Fin.cons 0 c, Fin.cons 0 v, by simpa [Fin.sum_univ_succ] using h⟩

/-- The two notions of rank agree in order three. -/
theorem tensorRankOfOrder_three (T : ι → ι → ι → F) :
    tensorRankOfOrder (fun x : Fin 3 → ι => T (x 0) (x 1) (x 2)) = tensorRank T :=
  eq_of_forall_ge_iff fun r => by
    simp only [tensorRankOfOrder_le_iff, tensorRank_le_iff, Fin.prod_univ_three, ← mul_assoc]
    exact ⟨fun ⟨c, v, h⟩ => ⟨fun s i => c s * v s 0 i, (v · 1), (v · 2), fun i j k => h ![i, j, k]⟩,
      fun ⟨a, b, c, h⟩ => ⟨1, fun s => ![a s, b s, c s], fun x => by simp only [Pi.one_apply, one_mul]; exact h _ _ _⟩⟩

end Semiring

section Field

variable [Field F]

/-- In order two, tensor rank is the rank of the matrix. -/
theorem tensorRankOfOrder_two [Fintype ι] (A : Matrix ι ι F) :
    tensorRankOfOrder (fun x : Fin 2 → ι => A (x 0) (x 1)) = A.rank :=
  eq_of_forall_ge_iff fun r => by
    simp only [tensorRankOfOrder_le_iff, Matrix.rank_le_iff_exists_sum, Fin.prod_univ_two, ← mul_assoc]
    exact ⟨fun ⟨c, v, h⟩ => ⟨fun s i => c s * v s 0 i, (v · 1), fun i j => h ![i, j]⟩,
      fun ⟨a, b, h⟩ => ⟨1, fun s => ![a s, b s], fun x => by simp only [Pi.one_apply, one_mul]; exact h _ _⟩⟩

/-- The rank of a flattening is a lower bound. -/
theorem rank_flatten_le_tensorRank [Fintype κ] [Fintype μ] (T : ι → κ → μ → F) :
    (Matrix.of fun i (p : κ × μ) => T i p.1 p.2).rank ≤ tensorRank T :=
  let ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank T
  Matrix.rank_le_iff_exists_sum.2 ⟨a, fun s p => b s p.1 * c s p.2, fun i p => by simp only [Matrix.of_apply, h, mul_assoc]⟩

/-- So is the rank of any combination of the slices. -/
theorem rank_sum_slices_le_tensorRank [Fintype ι] [Fintype μ] (T : ι → κ → μ → F) (x : ι → F) :
    (Matrix.of fun j k => ∑ i, x i * T i j k).rank ≤ tensorRank T := by
  obtain ⟨a, b, c, h⟩ := exists_eq_sum_tensorRank T
  refine Matrix.rank_le_iff_exists_sum.2 ⟨fun s j => ∑ i, x i * a s i * b s j, c, fun j k => ?_⟩
  simp only [Matrix.of_apply, h, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- The diagonal tensor of size `n` has rank `n`. -/
theorem tensorRank_unit [Fintype ι] [DecidableEq ι] :
    tensorRank (fun i j k : ι => if i = j ∧ i = k then (1 : F) else 0) = Fintype.card ι := by
  refine le_antisymm (tensorRank_le_card (fun s i => if s = i then 1 else 0) (fun s j => if s = j then 1 else 0)
    (fun s k => if s = k then 1 else 0) fun i j k => ?_) (le_trans ?_ (rank_flatten_le_tensorRank _))
  · rw [Fintype.sum_eq_single i fun s hs => by simp [hs], ite_eq_left (rfl : i = i), one_mul, ite_zero_mul_ite_zero, mul_one]
  · exact Matrix.card_le_rank_of_triangular id (fun i => (i, i)) (fun _ => 0) (by simp) fun i j h => by simp [h]

end Field

end Shared
