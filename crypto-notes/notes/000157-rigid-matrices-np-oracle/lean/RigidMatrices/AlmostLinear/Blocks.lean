import RigidMatrices.AlmostLinear.Descriptions

/-!
# One level of the recursion on thin matrices

We adapt the recursion of Dvir, Golovnev and Weinstein. The paper calls it on each block in turn, and we run all the
calls of one level together.

At each level, what remains of the thin matrix is divided into blocks of `K w` rows, and the rows of a block are
combinations of `w` vectors, its *words*. That makes `r` words in all. Decomposing the coefficients, in square pieces,
splits off a sparse matrix times the list of these words, and leaves the same picture with `w / K` for `w`.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

/-- Row `u` combines the `2 ^ e` words of its block, with the coefficients `X u`. -/
def inBlocks {R : Type} [Semiring R] (ν e : ℕ) (X : ℕ → ℕ → R) (words : ℕ → ℕ → Fin (2 ^ logRank ν) → R) : Thin ν R :=
  .of fun u c => ∑ i : Fin (2 ^ e), X u i * words (u / 2 ^ (e + logRatio ν)) i c

/-- The square piece number `β` of the coefficients. -/
def piece {R : Type} (e : ℕ) (X : ℕ → ℕ → R) (β : ℕ) : Square (2 ^ e) R := .of fun i j => X (2 ^ e * β + i) j

/-- What one level splits off: a sparse `N × r` matrix, and a list of `r` words. -/
structure Level (p ν : ℕ) where
  sparse : Listing p ν (2 ^ logRank ν)
  words : Square (2 ^ logRank ν) (Fin p)

variable {p ν e : ℕ}

instance : Data (Level p ν) := .comap fun L => (L.sparse, L.words)

/-- The product of the two. -/
def Level.value (L : Level p ν) : Thin ν ℕ := L.sparse.value * naturals L.words

/-- The words of all blocks, listed block by block, fit into a list of length `r`. -/
theorem word_lt_rank (le : e ≤ logRank ν) (u : Fin (2 ^ ν)) (i : Fin (2 ^ e)) :
    2 ^ e * (u.val / 2 ^ (e + logRatio ν)) + i < 2 ^ logRank ν := by
  have := parameters ν
  have block : u.val / 2 ^ (e + logRatio ν) + 1 ≤ 2 ^ (logRank ν - e) :=
    Nat.div_lt_of_lt_mul (u.2.trans_eq (by rw [← Nat.pow_add]; congr 1; omega))
  exact (Nat.add_lt_add_left i.2 _).trans_le
    ((Nat.mul_le_mul_left _ block).trans_eq (by rw [← Nat.pow_add, Nat.add_sub_of_le le]))

variable [Fact p.Prime] {X : ℕ → ℕ → ZMod p} (words : ℕ → ℕ → Fin (2 ^ logRank ν) → ZMod p)

theorem Listing.sum_mul {w : ℕ} (L : Listing p ν w) (u) (f : Fin w → ZMod p) :
    ∑ v, residues p L.value u v * f v = ∑ j, (L.entry u j).val * f (L.column u j) := by
  simp only [residues, map_apply, Listing.value, of_apply, Nat.cast_sum, Finset.sum_mul]
  rw [sum_comm]
  simp

/-- If the coefficients are sparse, nothing remains after this level. -/
theorem inBlocks_of_sparse (le : e ≤ logRank ν)
    (sparse : RowSparse (2 ^ logSparsity ν) (.of fun (u : Fin (2 ^ ν)) (i : Fin (2 ^ e)) => X u i)) :
    ∃ L : Level p ν, inBlocks ν e X words = residues p L.value := by
  obtain ⟨L, same⟩ := exists_listing sparse
  obtain ⟨W, listed⟩ := exists_naturals (.of fun (t : Fin (2 ^ logRank ν)) => words (t / 2 ^ e) (t % 2 ^ e))
  refine ⟨⟨⟨fun u j => ⟨_, word_lt_rank le u (L.column u j)⟩, L.entry⟩, W⟩, Matrix.ext fun u c => ?_⟩
  have coefficient (i : Fin (2 ^ e)) : X u i = residues p L.value u i := by rw [same, of_apply]
  simp only [Level.value, residues_mul, listed, inBlocks, Matrix.mul_apply, of_apply, coefficient, Listing.sum_mul]
  simp only [Nat.mul_add_div (Nat.two_pow_pos e), Nat.mul_add_mod, Nat.div_eq_of_lt (L.column u _).2,
    Nat.mod_eq_of_lt (L.column u _).2, Nat.add_zero]

/-- The recursion ends when a block has at most `s` words. -/
theorem inBlocks_of_narrow (le : e ≤ logSparsity ν) : ∃ L : Level p ν, inBlocks ν e X words = residues p L.value :=
  inBlocks_of_sparse words (by have := parameters ν; omega)
    fun _ => ⟨univ, by simpa using Nat.pow_le_pow_right Nat.two_pos le, by simp⟩

/-- If each piece is `S + A B`, then the `S` are split off, the `A` are the new coefficients, and the `B` turn the old
words into the new ones. -/
theorem inBlocks_of_decomposable (le : e + logRatio ν ≤ logRank ν)
    (decomposable : ∀ β : Fin (2 ^ ν), Decomposable (2 ^ e) (2 ^ logSparsity ν) (piece (e + logRatio ν) X β)) :
    ∃ L : Level p ν, ∃ X' words',
      inBlocks ν (e + logRatio ν) X words = residues p L.value + inBlocks ν e X' words' := by
  choose S A B sparse split using fun β : ℕ => Decomposable.iff_factors.1 (decomposable (.ofNat _ β))
  obtain ⟨L, same⟩ := inBlocks_of_sparse (X := fun u i => S (u / 2 ^ (e + logRatio ν)) (.ofNat _ u) (.ofNat _ i))
    words le fun u => by
      simpa only [of_apply, Fin.ofNat_val_eq_self] using (sparse (u / 2 ^ (e + logRatio ν))).rows (.ofNat _ u)
  refine ⟨L, fun u j => A (u / 2 ^ (e + logRatio ν)) (.ofNat _ u) (.ofNat _ j),
    fun β j c => ∑ i, B β (.ofNat _ j) i * words (β / 2 ^ logRatio ν) i c, Matrix.ext fun u c => ?_⟩
  have entry (i : Fin (2 ^ (e + logRatio ν))) := congrFun (congrFun (split (u / 2 ^ (e + logRatio ν))) (.ofNat _ u)) i
  simp only [piece, of_apply, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt u.2),
    Nat.div_add_mod] at entry
  simp only [← same, inBlocks, Matrix.add_apply, of_apply, entry, Matrix.mul_apply, Fin.ofNat_val_eq_self, add_mul,
    sum_add_distrib, Nat.div_div_eq_div_mul, ← Nat.pow_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]

end RigidMatrices.AlmostLinear
