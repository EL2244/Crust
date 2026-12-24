import QuantumMerkle.Security.Frames
import QuantumMerkle.Security.PuzzleOperator
import QuantumMerkle.Quantum.Composition

/-! # An adversary matrix for the protocol (Lemma 5.9)

The matrix `Γ` composes the operator of the outer puzzle with those of the inner ones, and `η = 34 / m`. A query to an
inner table moves it by `η²`. A query to a tag or a key matters only if it names a solution together with its entries, and
there the operator of that puzzle nearly vanishes. -/

noncomputable section
namespace QuantumMerkle.Setup.Frame
open Matrix Complexity Shared.Quantum
open scoped Kronecker ComplexOrder
variable {ℓ : ℕ} {S : Setup ℓ} (ξ : S.Frame)

/-- The outer table and the inner tables. -/
def apart : S.Tables ≃ S.Table (depth ℓ) × (S.Position (depth ℓ) → S.Table (depth ℓ)) := Equiv.piOptionEquivProd

/-- The matrix `Γ` of (5.7). The key of the inner puzzle `i` is the entry of the outer table at `i`. -/
def matrix : Op S.Tables :=
  (compose (fun F => F) (S.puzzleOperator (ξ.targets none)) fun i => S.puzzleOperator (ξ.targets (some i))).submatrix
    apart apart

theorem isEffect_matrix : IsEffect ξ.matrix :=
  isEffect_submatrix (isEffect_compose (fun _ => S.isEffect_puzzleOperator _) (S.isEffect_puzzleOperator _)) apart.injective

/-- **Step 1.** Each of the `k m` keys is read with probability at most `k / m`, and costs `η`. -/
theorem le_meanIn_matrix (large : 12 ≤ ℓ) :
    1 - 35 * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ ≤ meanIn (lawKet ξ.tables) ξ.matrix := by
  have product : lawKet ξ.tables = tensor (lawKet (S.planted (ξ.targets none)))
      (fun x : _ → _ => ∏ i, lawKet (S.planted (ξ.targets (some i))) (x i)) ∘ apart := by
    rw [tables, lawKet_pi]
    exact funext fun ω => Fintype.prod_option _
  rw [product, matrix, meanIn_submatrix]
  refine le_trans ?_ (le_meanIn_compose (fun _ => S.isEffect_puzzleOperator _) (S.movesAtMost_puzzleOperator _)
    (isState_lawKet _) fun _ => isState_lawKet _)
  have one : (1 : ℝ) ≤ leaves ℓ := Nat.one_le_cast.2 Nat.one_le_two_pow
  calc 1 - 35 * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ
      = 1 - (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ - 34 / 2 ^ ℓ * ∑ _i : S.Position (depth ℓ), (leaves ℓ : ℝ) / 2 ^ ℓ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, S.card_label, nsmul_eq_mul, leaves]
        push_cast
        field_simp
        ring
    _ ≤ _ := by
        refine sub_le_sub (le_trans ?_ (S.le_meanIn_puzzleOperator _ large)) (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun _ _ => sub_le_comm.1 (S.le_meanIn_puzzleOperator _ large)) (by positivity))
        gcongr 1 - ?_ / _
        exact le_self_pow₀ one two_ne_zero

/-- **Step 3.** A query to an inner table. -/
theorem movesAtMost_table (i p : S.Position (depth ℓ)) :
    MovesAtMost (fun ω => ω (some i) p) ξ.matrix ((34 / 2 ^ ℓ) ^ 2) :=
  ((movesAtMost_compose_table (fun i => S.isEffect_puzzleOperator (ξ.targets (some i))) (S.isEffect_puzzleOperator _)
    (S.movesAtMost_puzzleOperator _ i) (S.movesAtMost_puzzleOperator _ p)).submatrix apart.injective).mono (sq _).ge

/-- `C` is a solution of puzzle `i`, with the entries that it has in the table `F`. -/
abbrev Solves (i : S.Index) (C : S.Candidate (depth ℓ)) (F : S.Table (depth ℓ)) : Prop :=
  S.targetsOf C = ξ.targets i ∧ S.OccursIn C F

theorem solves_of_eq_restrict {i : S.Index} {C : S.Candidate (depth ℓ)} {F : S.Table (depth ℓ)} {z : S.Tuple (depth ℓ)}
    (h : C = S.restrict F z ∧ S.targetsOf C = ξ.targets i) : ξ.Solves i C F := ⟨h.2, h.1 ▸ fun _ => rfl⟩

open Classical in
/-- **Step 4, for an inner puzzle.** A query whose answer is `other` unless it names the maker's solution, and then depends
only on the puzzle's key. -/
theorem movesAtMost_inner (large : 12 ≤ ℓ) (i : S.Position (depth ℓ)) (C : S.Candidate (depth ℓ))
    (answer : Entry ℓ → Entry ℓ) (other : Entry ℓ) :
    MovesAtMost (fun ω => if ξ.IsMakers ω (some i) C then answer (ω none i) else other) ξ.matrix ((34 / 2 ^ ℓ) ^ 2) := by
  refine ((movesAtMost_compose_key (fun i => S.isEffect_puzzleOperator (ξ.targets (some i)))
    (S.isEffect_puzzleOperator (ξ.targets none)) (S.movesAtMost_puzzleOperator _ i)
    (fun key F => if ξ.IsMakers (fun _ => F) (some i) C then answer key else other) (ξ.Solves (some i) C)
    fun _ _ no => ite_eq_right (mt ξ.solves_of_eq_restrict no)).submatrix apart.injective).mono ?_
  have one : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ one_le_two
  calc _ ≤ (34 : ℝ) * (34 / 2 ^ ℓ * (1 / 2 ^ ℓ)) := by
        gcongr ?_ * (_ * ?_)
        · norm_num
        · exact (S.opNorm_puzzleOperator_mul_proj_le _ large C).trans
            (one_div_le_one_div_of_le (by positivity) (le_self_pow₀ one two_ne_zero))
    _ = _ := by ring

open Classical in
/-- **Step 4, for the outer puzzle.** A query whose answer is `other` unless it names the maker's solution, and then may
depend on the secret bit. -/
theorem movesAtMost_outer (large : 12 ≤ ℓ) (C : S.Candidate (depth ℓ)) (answer : F2 → Entry ℓ) (other : Entry ℓ) :
    MovesAtMost (fun r => if ξ.IsMakers r.1 none C then answer r.2 else other) (ξ.matrix ⊗ₖ pauliFlip)
      ((34 / 2 ^ ℓ) ^ 2) := by
  have vanishes : (ξ.matrix * proj fun ω : S.Tables => ξ.Solves none C (ω none)).opNorm ≤ 1 / (2 ^ ℓ) ^ 2 := by
    refine le_trans ?_ (S.opNorm_puzzleOperator_mul_proj_le (ξ.targets none) large C)
    refine le_trans ?_ (opNorm_compose_mul_proj_le (key := fun F => F)
      (fun i => S.isEffect_puzzleOperator (ξ.targets (some i))) _)
    rw [matrix]
    generalize compose (fun F => F) (S.puzzleOperator (ξ.targets none)) (fun i => S.puzzleOperator (ξ.targets (some i))) = Γ
    exact opNorm_submatrix_mul_proj_le Γ (fun x => ξ.Solves none C x.1) apart.injective
  refine (movesAtMost_flip_of_const_outside ξ.isEffect_matrix.posSemidef.isHermitian vanishes (y := other)
    fun _ no => ite_eq_right (mt ξ.solves_of_eq_restrict no)).mono ?_
  rw [div_pow, mul_one_div]
  gcongr
  norm_num

/-- Every query moves `Γ ⊗ X` by at most `η²`. -/
theorem movesAtMost_oracle (large : 12 ≤ ℓ) (K : F2 → Entry ℓ) :
    ∀ x, MovesAtMost (fun r => ξ.oracle r.1 (K r.2) x) (ξ.matrix ⊗ₖ pauliFlip) ((34 / 2 ^ ℓ) ^ 2)
  | .table i p => (ξ.movesAtMost_table i p).flip
  | .tag (some i) C => (ξ.movesAtMost_inner large i C (fun _ => ξ.tags (some i)) _).flip
  | .key (some i) C => (ξ.movesAtMost_inner large i C (fun key => key) _).flip
  | .tag none C => ξ.movesAtMost_outer large C (fun _ => ξ.tags none) _
  | .key none C => ξ.movesAtMost_outer large C K _

/-- **Lemma 5.9.** The outer key is `K 0` or `K 1`, and `Γ` is a `(35 k² / m, η²)`-adversary matrix for telling which. -/
theorem exists_adversaryMatrix (large : 12 ≤ ℓ) (ξ : S.Frame) (K : F2 → Entry ℓ) :
    ∃ Γ, IsAdversaryMatrix ξ.tables (fun ω c => ξ.oracle ω (K c)) (35 * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ) ((34 / 2 ^ ℓ) ^ 2) Γ :=
  ⟨ξ.matrix, .of_movesAtMost ξ.isEffect_matrix (ξ.le_meanIn_matrix large) (ξ.movesAtMost_oracle large K)⟩

end QuantumMerkle.Setup.Frame
