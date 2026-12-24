import OneHardCode.Pads.Tall
import OneHardCode.Pads.Routing

/-!
# Removing the copies

A tall matrix is a codeword times a shorter one, and cutting that one into groups of columns makes the pieces tall again.
After enough rounds, what is left is a block-diagonal matrix with many small blocks. Such a matrix is a submatrix of `T ⊗ I`
for a matrix `T` that holds all the blocks, so a pad on copies applies to it. This is the last part of the proof of
Proposition 11.1 (Section 11.6).
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

/-- A sphere contains no midpoint of two of its points. -/
theorem eq_of_midpoint {D q : ℕ} {β γ γ' : Grid D q × Grid D q} (row : γ.1 = β.1) (column : γ'.2 = β.2)
    (level : sqDist γ = sqDist β) (level' : sqDist γ' = sqDist β) (middle : ∀ t, (γ.1 t : ℕ) + γ.2 t = γ'.1 t + γ'.2 t) :
    γ = β ∧ γ' = β := by
  rw [row, column] at middle
  have total : ∑ t, 2 * (((γ.2 t : ℕ) : ℤ) - (β.2 t : ℕ)) ^ 2 = ((sqDist γ : ℕ) : ℤ) + (sqDist γ' : ℕ) - 2 * (sqDist β : ℕ) := by
    simp only [cast_sqDist, row, column, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show ((γ'.1 t : ℕ) : ℤ) = (β.1 t : ℕ) + (γ.2 t : ℕ) - (β.2 t : ℕ) by have := middle t; omega]
    ring
  rw [level, level'] at total
  have same (t) : ((γ.2 t : ℕ) : ℤ) = (β.2 t : ℕ) := by
    nlinarith [Finset.single_le_sum (f := fun t => 2 * (((γ.2 t : ℕ) : ℤ) - (β.2 t : ℕ)) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ t)]
  refine ⟨Prod.ext row ?_, Prod.ext ?_ column⟩ <;> ext t <;> have := same t <;> have := middle t <;> omega

/-- There is a pad on block-diagonal matrices with `2 ^ b` blocks, each with `2 ^ x` columns and `2 ^ e` times as many rows. -/
def Diagonal (b x e s r : ℕ) (ε : ℝ) : Prop :=
  ∀ (B m C : Type) [Fintype B] [DecidableEq B] [Fintype m] [Fintype C], card B ≤ 2 ^ b → card m ≤ 2 ^ (x + e) → card C ≤ 2 ^ x →
    Spanned (fun U : B → Matrix m C F2 => blockDiagonal U) s r ε

variable {b x e d s s' r ρ κ y y' H D δ N : ℕ} {ε : ℝ}

/-- **Many blocks fit into copies of one matrix** (Lemma 10.6). The block `(u, u')` is stored in row `u` and column `u'` of the
layer `‖u - u'‖²`, and is read from the copy `u + u'`. -/
theorem OnCopies.diagonal (h : OnCopies (H + δ + (x + e)) (H + δ) s ρ ε) (grid : H ≤ D * D) (overhead : 4 * D + 2 ≤ δ) :
    Diagonal (H + H) x e s (2 ^ ρ) ε := fun B m C _ _ _ _ blocks rows columns => by
  obtain ⟨c, enough, small, levels⟩ := exists_grid grid
  have points (c) : card (Grid D (2 ^ c)) = 2 ^ (c * D) := by simp [pow_mul]
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := Grid D (2 ^ c) × Grid D (2 ^ c))
    (by rw [card_prod, points, ← pow_add]; exact blocks.trans (two_pow_le (by omega)))
  obtain ⟨number⟩ := Function.Embedding.nonempty_of_card_le (α := Grid D (2 ^ (c + 1))) (β := Fin (2 ^ (H + δ)))
    (by rw [points, card_fin, Nat.succ_mul]; exact two_pow_le (by omega))
  let copy (β : B) := number fun t => ⟨(name β).1 t + (name β).2 t, by omega⟩
  let row (β : B) := ((name β).1, sqDist (name β))
  let column (β : B) := ((name β).2, sqDist (name β))
  have alone {β γ γ'} (hr : row γ = row β) (hc : column γ' = column β) (same : copy γ = copy γ') : γ = β ∧ γ' = β :=
    (eq_of_midpoint (Prod.mk.inj hr).1 (Prod.mk.inj hc).1 (Prod.mk.inj hr).2 (Prod.mk.inj hc).2
      fun t => congrArg Fin.val (congrFun (number.injective same) t)).imp (name.injective ·) (name.injective ·)
  clear_value copy row column
  have fits {o : Type} [Fintype o] (le : card o ≤ 2 ^ (x + e)) :
      card ((Grid D (2 ^ c) × Fin (D * (2 ^ c) ^ 2 + 1)) × o) ≤ 2 ^ (H + δ + (x + e)) := by
    rw [card_prod, card_prod, points, card_fin]
    exact (mul_le_two_pow (mul_le_two_pow le_rfl levels) le).trans (two_pow_le (by omega))
  refine (h.smaller _ _ (fits rows) (fits (columns.trans (two_pow_le (by omega))))).submatrix
    (fun U => .of fun i j => ∑ β, if i.1 = row β ∧ j.1 = column β then U β i.2 j.2 else 0)
    (fun i => ((row i.2, i.1), copy i.2)) (fun j => ((column j.2, j.1), copy j.2)) fun U => ?_
  ext ⟨i, γ⟩ ⟨j, γ'⟩
  by_cases same : copy γ = copy γ'
  · have own (β : B) : row γ = row β ∧ column γ' = column β ↔ γ = β ∧ γ' = β :=
      ⟨fun h => alone h.1 h.2 same, fun h => ⟨h.1 ▸ rfl, h.2 ▸ rfl⟩⟩
    simp only [submatrix_apply, kroneckerMap_apply, of_apply, own, same, one_apply_eq]
    simp [blockDiagonal_apply, ite_and, eq_comm (a := γ')]
  · simp [blockDiagonal_apply, same, mt (congrArg copy) same]

/-- A block-diagonal matrix of products `codeword A ψ * T` is one codeword times a block-diagonal matrix whose blocks are groups
of columns of the `T`. -/
theorem exists_regrouping (B ι m k : Type) {C C' G : Type} [Fintype B] [DecidableEq B] [Fintype ι] [Fintype k] [Fintype G]
    [DecidableEq G] (cut : C ↪ C' × G) :
    ∃ (list : (B → ι → Matrix m k F2) → B × ι → Matrix (m × B) (k × B × G) F2) (column : C × B → C' × B × G), Affine list ∧
      ∀ A (ψ : B → ι → F2) (T : B → Matrix k C F2), ∃ (T' : B × G → Matrix k C' F2) (ψ' : B × ι → F2),
        (blockDiagonal fun β => codeword (A β) (ψ β) * T β) =
          codeword (list A) ψ' * (blockDiagonal T').submatrix id column := by
  let list (A : B → ι → Matrix m k F2) (v : B × ι) : Matrix (m × B) (k × B × G) F2 :=
    .of fun i j => if j.2.1 = i.2 then if v.1 = i.2 then A v.1 v.2 i.1 j.1 else 0 else 0
  refine ⟨list, fun j => ((cut j.1).1, j.2, (cut j.1).2), by simp only [list]; affine, fun A ψ T =>
    ⟨fun β => .of fun i j => Function.extend cut (T β.1 i) 0 (j, β.2), fun v => ψ v.1 v.2, ?_⟩⟩
  have entry (i j) :
      codeword (list A) (fun v => ψ v.1 v.2) i j = if j.2.1 = i.2 then codeword (A i.2) (ψ i.2) i.1 j.1 else 0 := by
    by_cases h : j.2.1 = i.2 <;> simp [codeword_def, list, Matrix.sum_apply, sum_prod_type_right, h]
  ext i j
  rw [Matrix.mul_apply, sum_prod_type]
  simp only [entry, submatrix_apply, blockDiagonal_apply, id, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : j.2 = i.2 <;> simp [h, eq_comm (a := i.2), Matrix.mul_apply, cut.injective.extend_apply]

/-- One round: each block is a codeword times `2 ^ d` smaller blocks. -/
theorem Diagonal.step (next : Diagonal (b + d) x e s' r (loss κ y')) (tall : Tall x e d s (loss κ y))
    (size : b + x + d + e ≤ N) (short : b + s + s' ≤ N) :
    Diagonal b (x + d) e (b + s + s') r (loss κ (y' + (y + 6 * N + 2))) := by
  intro B m C _ _ _ _ blocks rows columns
  obtain ⟨k, ι, _, _, inner, few, tall⟩ := tall m C rows columns
  obtain ⟨cut⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin (2 ^ x) × Fin (2 ^ d))
    (by simpa [pow_add] using columns)
  obtain ⟨list, column, affine, regroup⟩ := exists_regrouping B ι m k cut
  have first : Hides (loss κ (y + b)) fun (U : B → Matrix m C F2) A => ∃ T, ∃ ψ : B × ι → F2,
      blockDiagonal U = codeword (V := Matrix (m × B) (k × B × Fin (2 ^ d)) F2) A ψ *
        (blockDiagonal (m := k) (α := F2) T).submatrix id column := by
    refine ((Hides.pi fun _ : B => tall).mono (mul_loss_le blocks)).map id list (fun U A h => ?_) affine
    choose ψ T eq using h
    obtain rfl : U = _ := funext eq
    exact regroup A ψ T
  have more : card (B × Fin (2 ^ d)) ≤ 2 ^ (b + d) := card_prod_le blocks (card_fin _).le le_rfl
  have smaller := (next (B × Fin (2 ^ d)) k (Fin (2 ^ x)) more inner (card_fin _).le).submatrix
    (U' := fun T => (blockDiagonal T).submatrix id column) (fun T => T) id column fun _ => rfl
  exact (Spanned.mul (N := N) first smaller (card_prod_le blocks few le_rfl) short (card_prod_le rows blocks (by omega))
    (card_prod_le inner more (by omega)) (card_prod_le columns blocks (by omega))).mono le_rfl le_rfl (by omega)

/-- `J` rounds. -/
theorem Diagonal.rounds {J : ℕ} (last : Diagonal H x e s' r (loss κ y')) (tall : ∀ i < J, Tall (x + i * d) e d s (loss κ y))
    (total : b + J * d = H) (size : H + x + e ≤ N) (short : s' + J * (H + s) ≤ N) :
    Diagonal b (x + J * d) e (s' + J * (H + s)) r (loss κ (y' + J * (y + 6 * N + 2))) := by
  induction J generalizing b with
  | zero => simpa [← total] using last
  | succ J ih =>
    simp only [Nat.add_one_mul J] at total short ⊢
    have next := (ih (b := b + d) (fun i _ => tall i (by omega)) (by omega) (by omega)).step (N := N)
      (tall J (by omega)) (by omega) (by omega)
    rw [← add_assoc x]
    exact fun B m C _ _ _ _ blocks rows columns => (next B m C blocks rows columns).mono (by omega) le_rfl (by omega)

/-- **From pads on copies to pads.** If relative rank `2 ^ (-a)` costs `ϱa` bits on copies, then it costs `O(ϱ⁴a)` bits without
them. -/
theorem remove_copies {ϱ g l : ℕ}
    (copies : ∀ a l, g ≤ a → ϱ * a ≤ l → l + 2 * (ϱ * a) ≤ N → OnCopies l (ϱ * a) (ϱ * a) (l + ϱ * a - a) (loss κ y))
    (pos : 0 < ϱ) (large : 400 * (ϱ ^ 4 * g) ≤ l) (fits : 2 * l ≤ N) (grid : N ≤ D * D) (overhead : 4 * D + 4 ≤ g)
    (secure : 0 < κ) (rare : N + κ ≤ 2 ^ g) :
    Spanned (fun U : Square l => U) (400 * (ϱ ^ 4 * g)) (2 ^ (l - g)) (loss κ (14 * ϱ ^ 2 * (y + 14 * N))) := by
  -- There are `2n` rounds, and each multiplies the number of blocks by `2 ^ g`.
  obtain ⟨n, rounds⟩ : ∃ n, n + 1 = 7 * ϱ ^ 2 := ⟨_, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))⟩
  have powers {i j : ℕ} (h : i ≤ j) := Nat.mul_le_mul_right g (Nat.pow_le_pow_right pos h)
  have : g ≤ ϱ * g ∧ ϱ * g ≤ ϱ ^ 2 * g ∧ ϱ ^ 2 * g ≤ ϱ ^ 4 * g :=
    ⟨Nat.le_mul_of_pos_left g pos, by simpa using powers one_le_two, powers (by omega)⟩
  have blocks : n * g + g = 7 * (ϱ ^ 2 * g) := by rw [← mul_assoc, ← rounds, Nat.succ_mul]
  have twice : 2 * n * g = n * g + n * g := by ring
  have secret : 2 * n * (n * g + n * g + 11 * (ϱ * g)) ≤ 350 * (ϱ ^ 4 * g) :=
    (Nat.mul_le_mul (show _ ≤ 14 * ϱ ^ 2 by omega) (show _ ≤ 25 * (ϱ ^ 2 * g) by omega)).trans_eq (by ring)
  obtain ⟨ω, half⟩ : ∃ ω, ω + 1 = 2 * (ϱ * g) := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨x, rfl⟩ : ∃ x, l = x + 2 * n * g := ⟨l - 2 * n * g, by omega⟩
  -- Each round uses a pad of relative rank `2 ^ (-2g)` on copies.
  have tall (i) (lt : i < 2 * n) : Tall (x + i * g) (2 * ω + 1) g (11 * (ϱ * g)) (loss κ (y + 7 * N)) := by
    intro m C _ _ rows columns
    have := Nat.mul_le_mul_right g lt.le
    have pad := copies (2 * g) (x + i * g + g + ω + 1)
    rw [mul_left_comm, ← half, show x + i * g + g + ω + 1 + (ω + 1) - 2 * g = x + i * g + ω + 1 - g + (ω + 1) by omega] at pad
    obtain ⟨k, ι, _, _, inner, few, h⟩ := (pad (by omega) (by omega) (by omega)).tall (by omega) (by omega) (by omega) secure
      (le_trans (by omega) (rare.trans (two_pow_le (by omega)))) m C rows columns
    exact ⟨k, ι, _, _, inner, few.trans (two_pow_le (by omega)), h.lose (by omega)⟩
  -- The last blocks are so many that they hold the copies for a pad whose relative rank makes up for their height.
  have last := copies (7 * (ϱ * g)) (n * g + g + (x + (2 * ω + 1)))
  rw [show ϱ * (7 * (ϱ * g)) = n * g + g by rw [blocks]; ring] at last
  have many := (last (by omega) (by omega) (by omega)).diagonal (D := D) (by omega) (by omega)
  have single := many.rounds (b := 0) (N := N) tall (by omega) (by omega) (by omega) Unit (Fin (2 ^ (x + 2 * n * g)))
    (Fin (2 ^ (x + 2 * n * g))) (by simp) ((card_fin _).trans_le (two_pow_le (by omega))) (card_fin _).le
  refine (single.submatrix (U' := fun U => U) (fun U _ => U) (·, ()) (·, ()) fun U => by ext; simp).mono (by omega)
    (two_pow_le (by omega)) ?_
  calc _ ≤ (y + 14 * N) + 2 * n * (y + 14 * N) := Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show 2 * n + 1 ≤ 14 * ϱ ^ 2 by omega))

end OneHardCode.Pads
