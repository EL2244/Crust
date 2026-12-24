import RigidMatrices.RankCode.Words

/-!
# Blocks

The tests work on matrices whose order is a constant multiple of `N`. Such a matrix is held as its blocks of order `N`.
So, unlike in the paper, blocks never have to be cut out and packed again.
-/

noncomputable section

namespace RigidMatrices.RankCode

open Finset

variable {L : Type} {N T r a b : ℕ} {M M' : Matrix ℕ ℕ L}

/-- The block of order `N` in the block row `a` and the block column `b`. -/
def block (N : ℕ) (M : Matrix ℕ ℕ L) (a b : ℕ) : Square N L := .of fun u v => M (a * N + u) (b * N + v)

theorem block_apply (u v : Fin N) : block N M a b u v = M (a * N + u) (b * N + v) := rfl

/-- Every index below `T N` lies in one of the first `T` blocks. -/
theorem exists_block_index {u : ℕ} (h : u < T * N) : ∃ a < T, ∃ i : Fin N, u = a * N + i :=
  have pos : 0 < N := Nat.pos_of_ne_zero fun zero => by simp [zero] at h
  ⟨u / N, (Nat.div_lt_iff_lt_mul pos).2 h, ⟨u % N, Nat.mod_lt u pos⟩, (Nat.div_add_mod' u N).symm⟩

theorem block_index_lt (h : a < T) (i : Fin N) : a * N + i < T * N :=
  (Nat.add_lt_add_left i.2 _).trans_le (Nat.succ_mul a N ▸ Nat.mul_le_mul_right N h)

theorem block_index_div (a : ℕ) (i : Fin N) : (a * N + i) / N = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ i.pos, Nat.div_eq_of_lt i.2, Nat.zero_add]

theorem block_index_mod (a : ℕ) (i : Fin N) : (a * N + i) % N = i := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]

variable [Field L]

/-- The matrix with given blocks. -/
def ofBlocks (y : ℕ → ℕ → Square N L) : Matrix ℕ ℕ L := .of fun u v =>
  if pos : 0 < N then y (u / N) (v / N) ⟨u % N, Nat.mod_lt u pos⟩ ⟨v % N, Nat.mod_lt v pos⟩ else 0

@[simp] theorem block_ofBlocks (y : ℕ → ℕ → Square N L) (a b : ℕ) : block N (ofBlocks y) a b = y a b := by
  ext u v
  simp only [block_apply, ofBlocks, Matrix.of_apply, dite_eq_left u.pos, block_index_div, block_index_mod]

theorem ofBlocks_zero : ofBlocks (fun _ _ => (0 : Square N L)) = 0 := by ext; simp [ofBlocks]

theorem block_zero : block N (0 : Matrix ℕ ℕ L) a b = 0 := rfl

theorem block_sub : block N (M - M') a b = block N M a b - block N M' a b := rfl

/-- Matrices are multiplied block by block. -/
theorem block_mulBelow : block N (mulBelow (T * N) M M') a b = ∑ c ∈ range T, block N M a c * block N M' c b := by
  ext u v
  simp only [block_apply, mulBelow_apply, Matrix.sum_apply, Matrix.mul_apply]
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, sum_range (n := N)]

theorem vanishesBelow_iff_blocks : VanishesBelow (T * N) M ↔ ∀ a < T, ∀ b < T, block N M a b = 0 := by
  refine ⟨fun h a ha b hb => Matrix.ext fun u v => h _ (block_index_lt ha u) _ (block_index_lt hb v),
    fun h u hu v hv => ?_⟩
  obtain ⟨a, ha, u, rfl⟩ := exists_block_index hu
  obtain ⟨b, hb, v, rfl⟩ := exists_block_index hv
  exact congrFun₂ (h a ha b hb) u v

/-- If all blocks have low rank, so has the matrix. -/
theorem rank_window_le (h : ∀ a < T, ∀ b < T, (block N M a b).rank ≤ r) : (window (T * N) M).rank ≤ T * (T * r) := by
  let place (a : ℕ) : Matrix (Fin (T * N)) (Fin N) L := .of fun u i => if u / N = a ∧ u % N = i then 1 else 0
  have sum : window (T * N) M = ∑ a ∈ range T, ∑ b ∈ range T, place a * block N M a b * (place b).transpose := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨a, ha, u, rfl⟩ := exists_block_index hu
    obtain ⟨b, hb, v, rfl⟩ := exists_block_index hv
    simp only [window, place, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.submatrix_apply, block_index_div, block_index_mod]
    simp [ite_and, Fin.val_inj, ha, hb, block_apply]
  rw [sum]
  refine (Matrix.rank_sum_le _ _).trans ((sum_le_sum (g := fun _ => T * r) fun a ha => ?_).trans (by simp))
  refine (Matrix.rank_sum_le _ _).trans ((sum_le_sum (g := fun _ => r) fun b hb => ?_).trans (by simp))
  exact (Matrix.rank_mul_mul_le _ _ _).trans (h a (mem_range.1 ha) b (mem_range.1 hb))

end RigidMatrices.RankCode
