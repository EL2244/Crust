import ConstantDepthEncryption.SparseKeys.PlantedSum
import Shared.Cryptography.Noise.FixedWeight

/-!
# Regular keys, and keys of a fixed weight (Theorem 13.1)

If the key `k` has a single 1 in each block of columns, then `A k` is a planted sum, so `(A, A k)` looks uniform. A uniform key of
weight `w` is such a key, for `w` blocks that are chosen at random.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Finset Matrix
open Function (extend)

variable {V P ι : Type} [Fintype V] [Fintype ι] [DecidableEq ι] {B : GateSet} {n inputs s m d D t : ℕ} {ε : ℝ}

/-- The law of `(A, A k)`, for a uniform matrix `A` with `n` rows. -/
def withProduct (n : ℕ) (k : ι → F2) : Law (Matrix (Fin n) ι F2 × Str n) := law fun A => (A, A *ᵥ k)

/-- The key with a 1 at the position `π v` of each block `v`, when the map `blocks` places the blocks among the columns. -/
def regularKey (blocks : V × P ↪ ι) (π : V → P) : ι → F2 := fun i => if i ∈ univ.image fun v => blocks (v, π v) then 1 else 0

omit [Fintype V] [Fintype ι] [DecidableEq ι] in
private theorem ones_distinct (blocks : V × P ↪ ι) (π : V → P) : Function.Injective fun v => blocks (v, π v) :=
  fun _ _ eq => congrArg Prod.fst (blocks.injective eq)

theorem hammingNorm_regularKey (blocks : V × P ↪ ι) (π : V → P) : hammingNorm (regularKey blocks π) = Fintype.card V :=
  (congrArg card (ext fun i => by simp [regularKey])).trans (card_image_of_injective univ (ones_distinct blocks π))

/-- Such a key sums one column from each block. -/
theorem mulVec_regularKey (blocks : V × P ↪ ι) (π : V → P) (X : ι → Str n) :
    ofColumns X *ᵥ regularKey blocks π = ∑ v, X (blocks (v, π v)) := by
  funext row
  simp only [mulVec, dotProduct, regularKey, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, Finset.sum_apply]
  exact sum_image (ones_distinct blocks π).injOn

omit [Fintype V] [DecidableEq ι] in
/-- If the columns outside the blocks and the vector `δ` are fixed, then each bit that Eve sees is a test of one column. -/
private theorem symbolwise_columns [Nonempty V] [Nonempty P] (blocks : V × P ↪ ι) (others : ι → Str n) (δ : Str n) :
    Symbolwise fun X : V × P → Str n => (ofColumns (extend blocks X others), δ) := by
  have column_reads (column : ι) : ∃ i, DependsOn (fun X : V × P → Str n => extend blocks X others column) {i} := by
    by_cases inside : ∃ i, blocks i = column
    · obtain ⟨i, rfl⟩ := inside
      exact ⟨i, fun _ _ eq => by simpa only [blocks.injective.extend_apply] using eq i rfl⟩
    · exact ⟨Classical.arbitrary _, fun _ _ _ => by simp only [Function.extend_apply' _ _ _ inside]⟩
  rintro (⟨row, column, _⟩ | _)
  · exact (column_reads column).imp fun _ reads _ _ eq => congrFun (reads eq) row
  · exact ⟨Classical.arbitrary _, fun _ _ _ => rfl⟩

/-- A circuit that cannot see planted sums cannot tell `(A, A k)` from uniform, for a regular key `k`. -/
theorem HidesSum.regular_keys [Nonempty V] [Fintype P] [Nonempty P] (hides : HidesSum V P (Str n) B inputs s d ε)
    (size : len (Matrix (Fin n) ι F2 × Str n) ≤ inputs) (blocks : V × P ↪ ι) :
    LookAlike B s d ε ((law (regularKey blocks)).bind (withProduct n)) (unif _) := by
  -- Draw the columns outside the blocks first, and fix them.
  let matrix (others : ι → Str n) (X : V × P → Str n) := ofColumns (extend blocks X others)
  have uniform : unif _ = (unif _).bind fun others => law (matrix others) := by
    rw [← law_ofColumns, ← law_comp (law_extend blocks.injective), law_prod]
  -- Beside the matrix, Eve then sees either the planted sum of the columns in the blocks, or a uniform vector.
  have real : (law (regularKey blocks)).bind (withProduct n) =
      (unif _).bind fun others => law fun z => (matrix others z.1, plantedSum z) := by
    rw [law_bind]
    simp only [withProduct, ← unif_map fun A : Matrix (Fin n) ι F2 => (A, A *ᵥ _), uniform, Law.bind_map, law_map, law_prod',
      matrix, mulVec_regularKey, blocks.injective.extend_apply]
    exact Law.bind_comm ..
  have ideal : unif _ = (unif _).bind fun others => law fun z : _ × Str n => (matrix others z.1, z.2) := by
    rw [unif_prod, uniform]
    simp only [law_prod]
    rfl
  rw [real, ideal]
  exact .bind _ fun others _ => hides.sum_looks_uniform (symbolwise_columns blocks others) size

/-- **Theorem 13.1.** The matrix may have further columns outside the blocks. -/
theorem regular_keys_look_uniform [Fintype P] [Nonempty P] (pos : 1 ≤ D) (two : 2 ≤ t) (enough : 2 * t - 1 ≤ Fintype.card V)
    (blocks : V × P ↪ ι) :
    LookAlike (.fanIn .andOr m) s d (plantedError (Fintype.card P) s m d D t)
      ((law (regularKey blocks)).bind (withProduct n)) (unif _) :=
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  (planted_sum_hidden pos two enough).regular_keys le_rfl blocks

/-- **Blocks at random** (Step 2 of Lemma 13.3). The same holds for a uniform key of weight `w`, if there is room for `w`
blocks of `M` columns. -/
theorem fixed_weight_keys_look_uniform {ℓ w M : ℕ} [NeZero w] [NeZero M]
    (hides : HidesSum (Fin w) (Fin M) (Str n) B inputs s d ε) (size : len (Matrix (Fin n) (Fin ℓ) F2 × Str n) ≤ inputs)
    (room : w * M ≤ ℓ) : LookAlike B s d ε ((fixedWeight ℓ w).bind (withProduct n)) (unif _) := by
  obtain ⟨blocks⟩ : Nonempty (Fin w × Fin M ↪ Fin ℓ) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  have moved (σ : Equiv.Perm (Fin ℓ)) (π) : regularKey blocks π ∘ σ = regularKey (blocks.trans σ.symm.toEmbedding) π :=
    funext fun i => by simp [regularKey, Equiv.symm_apply_eq]
  -- A random permutation of the columns makes a regular key uniform. Drawn first, it only moves the blocks.
  have random_blocks :=
    calc fixedWeight ℓ w = (unif (Fin w → Fin M)).bind fun π => law fun σ : Equiv.Perm (Fin ℓ) => regularKey blocks π ∘ σ := by
          simp only [law_perm_eq_fixedWeight, hammingNorm_regularKey, Fintype.card_fin, Law.bind_const]
      _ = (unif (Equiv.Perm (Fin ℓ))).bind fun σ => law (regularKey (blocks.trans σ.symm.toEmbedding)) := by
          simp only [moved]
          exact Law.bind_comm ..
  rw [random_blocks, Law.bind_bind, ← Law.bind_const (unif (Equiv.Perm (Fin ℓ))) (unif (_ × _))]
  exact .bind _ fun σ _ => hides.regular_keys size _

end ConstantDepthEncryption
