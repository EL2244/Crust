import OneHardCode.Objects.MinRank
import Shared.LinearAlgebra.RankBlocks

/-!
# Matrices that are hidden as codewords, up to low rank

Throughout this folder, sizes are given by their numbers of index bits. The given code has `κ` bits of security, and each
statement records how many of them have been lost. That loss includes the cost of computing the public matrices. The notion
`Spanned` corresponds to the paper's spanned matrices with a remainder (Section 11.1).
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

/-! ## Lost bits of security -/

/-- The advantage after `x` out of `κ` bits of security are lost. -/
def loss (κ x : ℕ) : ℝ := 2 ^ x / 2 ^ κ

variable {I J P Q : Type} [AddCommGroup P] [AddCommGroup Q] {κ x y c : ℕ}

theorem loss_nonneg : 0 ≤ loss κ x := by unfold loss; positivity

theorem loss_mono (h : x ≤ y) : loss κ x ≤ loss κ y :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two h) (by positivity)

theorem mul_loss_le (h : c ≤ 2 ^ y) : c * loss κ x ≤ loss κ (x + y) :=
  (mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ 2 ^ y by exact_mod_cast h) loss_nonneg).trans_eq (by unfold loss; ring)

theorem loss_add_le : loss κ x + loss κ y ≤ loss κ (x + y + 1) := by
  have twice : (2 : ℕ) * loss κ (x + y) ≤ loss κ (x + y + 1) := mul_loss_le le_rfl
  push_cast at twice
  linarith [loss_mono (κ := κ) (Nat.le_add_right x y), loss_mono (κ := κ) (Nat.le_add_left y x)]

theorem _root_.OneHardCode.Hides.lose {R : I → P → Prop} (h : Hides (loss κ x) R) (le : x ≤ y) : Hides (loss κ y) R :=
  h.mono (loss_mono le)

theorem _root_.OneHardCode.Hides.seq_loss {R : I → P → J → Prop} {R' : J → Q → Prop}
    (h : Hides (loss κ x) fun i p => ∃ j, R i p j) (h' : Hides (loss κ y) R') :
    Hides (loss κ (x + y + 1)) fun i (p : P × Q) => ∃ j, R i p.1 j ∧ R' j p.2 := (h.seq h').mono loss_add_le

theorem _root_.OneHardCode.Hides.map_loss {R : I → P → Prop} {R' : I → Q → Prop} {f : P → Q} (h : Hides (loss κ x) R)
    (hf : Ands f c) (y : ℕ) (cheap : c ≤ 2 ^ y) (H : ∀ i p, R i p → R' i (f p)) : Hides (loss κ (x + (y + 1))) R' :=
  (h.map_ands id hf H).mono <| by
    exact_mod_cast mul_loss_le (κ := κ) (x := x) (c := c + 1) (y := y + 1) (by have := Nat.two_pow_pos y; omega)

/-- The first `n` terms of a sequence. -/
theorem ands_initial {f : P → ℕ → Q} (n : ℕ) (h : ∀ j, Ands (fun p => f p j) c) :
    Ands (fun p j => if j < n then f p j else 0) (n * c) :=
  ((Ands.sum (Finset.range n) fun i => (h i).post fun q j => if j = i then q else 0).congr fun p => by
    funext j; simp [Finset.sum_apply]).mono (by simp)

theorem two_pow_le (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h

theorem mul_le_two_pow {a b : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) : a * b ≤ 2 ^ (x + y) := pow_add 2 x y ▸ Nat.mul_le_mul ha hb

theorem card_prod_le [Fintype I] [Fintype J] {z : ℕ} (hI : card I ≤ 2 ^ x) (hJ : card J ≤ 2 ^ y) (le : x + y ≤ z) :
    card (I × J) ≤ 2 ^ z := (card_prod I J).trans_le ((mul_le_two_pow hI hJ).trans (two_pow_le le))

/-! ## Submatrices and copies of a matrix -/

variable {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype n'] {r r' s s' : ℕ} {ε ε' : ℝ}

theorem submatrix_eq_mul {m' n' : Type} (f : m' → m) (g : n' → n) :
    ∃ (L : Matrix m' m F2) (R : Matrix n n' F2), ∀ A : Matrix m n F2, A.submatrix f g = L * A * R := by
  classical
  exact ⟨(1 : Matrix m m F2).submatrix f (Equiv.refl m), (1 : Matrix n n F2).submatrix (Equiv.refl n) g, fun A => by
    rw [one_submatrix_mul, mul_submatrix_one]; rfl⟩

theorem exists_retract [DecidableEq m] (h : card m ≤ card n) : ∃ (L : Matrix m n F2) (R : Matrix n m F2), L * R = 1 :=
  let ⟨L, R, e⟩ := rank_le_card_iff_exists_mul.1 ((rank_le_card_width (1 : Matrix m m F2)).trans h)
  ⟨L, R, e.symm⟩

/-- A matrix can be stored in a larger one. -/
theorem exists_extension [Fintype m'] (rows : card m ≤ card m') (columns : card n ≤ card n') :
    ∃ (L : Matrix m m' F2) (R : Matrix n' n F2) (store : Matrix m n F2 → Matrix m' n' F2),
      Affine store ∧ ∀ A, A = L * store A * R := by
  classical
  obtain ⟨L, L', left⟩ := exists_retract rows
  obtain ⟨R', R, right⟩ := exists_retract columns
  refine ⟨L, R, fun A => L' * A * R', by affine, fun A => ?_⟩
  simp only [← Matrix.mul_assoc, left, Matrix.one_mul]
  rw [Matrix.mul_assoc, right, Matrix.mul_one]

/-- Copies can be taken in two rounds. -/
theorem split_copies (m n : Type) {t v v' : ℕ} (h : t ≤ v + v') :
    ∃ f g, ∀ A : Matrix m n F2, A ⊗ₖ (1 : Square t) = ((A ⊗ₖ (1 : Square v)) ⊗ₖ (1 : Square v')).submatrix f g := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ t)) (β := Fin (2 ^ v) × Fin (2 ^ v'))
    (by simpa [pow_add] using two_pow_le h)
  refine ⟨fun x => ((x.1, (e x.2).1), (e x.2).2), fun x => ((x.1, (e x.2).1), (e x.2).2), fun A => ?_⟩
  ext x y
  have one : ((1 : Square v) ⊗ₖ (1 : Square v')) (e x.2) (e y.2) = (1 : Square t) x.2 y.2 := by
    rw [one_kronecker_one]; simp [Matrix.one_apply]
  exact (congrArg (A x.1 y.1 * ·) one.symm).trans (mul_assoc _ _ _).symm

theorem rank_copies_le (A : Matrix m n F2) (t : ℕ) : (A ⊗ₖ (1 : Square t)).rank ≤ A.rank * 2 ^ t := by
  rw [rank_kronecker, rank_one, card_fin]

omit [Fintype m] in
theorem rank_triangle {A B C : Matrix m n F2} (h : (A + B).rank ≤ r) (h' : (B + C).rank ≤ r') : (A + C).rank ≤ r + r' := by
  rw [show A + C = A + B + (B + C) by cancel_pairs]
  exact (rank_add_le _ _).trans (Nat.add_le_add h h')

theorem rank_sandwich {A B : Matrix m n F2} (h : (A + B).rank ≤ r) (L : Matrix m' m F2) (R : Matrix n n' F2) :
    (L * A * R + L * B * R).rank ≤ r := by
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  exact (rank_mul_mul_le _ _ _).trans h

theorem codeword_comp {ι : Type} [Fintype ι] [Module F2 P] [Module F2 Q] (φ : P → Q) (add : ∀ x y, φ (x + y) = φ x + φ y)
    (A : ι → P) (ψ : ι → F2) : codeword (fun k => φ (A k)) ψ = φ (codeword A ψ) := (map_codeword (.mk' φ add) A ψ).symm

theorem codeword_mul {ι ι' m n' : Type} [Fintype ι] [Fintype ι'] (A : ι → Matrix m n F2) (B : ι' → Matrix n n' F2)
    (ψ : ι → F2) (ψ' : ι' → F2) :
    codeword A ψ * codeword B ψ' = codeword (fun i : ι × ι' => A i.1 * B i.2) fun i => ψ i.1 * ψ' i.2 := by
  simp only [codeword_def, Fintype.sum_prod_type, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul]
  simp only [Matrix.mul_smul, mul_smul, Finset.smul_sum]

/-! ## Codewords up to low rank -/

/-- Each matrix `U i` can be hidden as a combination of `2 ^ s` public matrices plus a matrix of rank at most `r`. -/
def Spanned (U : I → Matrix m n F2) (s r : ℕ) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), card ι ≤ 2 ^ s ∧ Hides ε fun i (A : ι → Matrix m n F2) => ∃ ψ, (U i + codeword A ψ).rank ≤ r

namespace Spanned
variable {U : I → Matrix m n F2} {U' : J → Matrix m' n' F2}

omit [Fintype m] in
theorem mono (h : Spanned U s r (loss κ x)) (hs : s ≤ s') (hr : r ≤ r') (hx : x ≤ y) : Spanned U s' r' (loss κ y) :=
  let ⟨ι, _, few, h⟩ := h
  ⟨ι, _, few.trans (two_pow_le hs), (h.lose hx).imp fun _ _ h => h.imp fun _ h => h.trans hr⟩

omit [Fintype m] in
theorem map (h : Spanned U s r ε) (input : J → I) (φ : Matrix m n F2 → Matrix m' n' F2) (add : ∀ A B, φ (A + B) = φ A + φ B)
    (low : ∀ A, A.rank ≤ r → (φ A).rank ≤ r') (eq : ∀ j, U' j = φ (U (input j))) : Spanned U' s r' ε := by
  obtain ⟨ι, _, few, h⟩ := h
  refine ⟨ι, _, few, h.map input (fun A k => φ (A k)) (fun j A h => h.imp fun ψ h => ?_)
    (.pi fun k => (AffineIn.refl _).additive (fun A : ι → Matrix m n F2 => φ (A k)) fun _ _ => add _ _)⟩
  rw [eq, codeword_comp φ add, ← add]
  exact low _ h

theorem sandwich (h : Spanned U s r ε) (input : J → I) (L : Matrix m' m F2) (R : Matrix n n' F2)
    (eq : ∀ j, U' j = L * U (input j) * R) : Spanned U' s r ε :=
  h.map input (L * · * R) (by simp [Matrix.mul_add, Matrix.add_mul]) (fun _ => (rank_mul_mul_le _ _ _).trans) eq

omit [Fintype m] in
theorem submatrix (h : Spanned U s r ε) (input : J → I) (f : m' → m) (g : n' → n)
    (eq : ∀ j, U' j = (U (input j)).submatrix f g) : Spanned U' s r ε :=
  h.map input (·.submatrix f g) (fun _ _ => rfl) (fun _ => (rank_submatrix_le _ _ _).trans) eq

theorem copies (h : Spanned U s r ε) (t : ℕ) : Spanned (fun i => U i ⊗ₖ (1 : Square t)) s (r * 2 ^ t) ε :=
  h.map id (· ⊗ₖ (1 : Square t)) (fun _ _ => add_kronecker _ _ _)
    (fun A h => (rank_copies_le A t).trans (Nat.mul_le_mul_right _ h)) fun _ => rfl

omit [Fintype m] in
theorem join_copies {t v v' : ℕ} (h : Spanned (fun i => (U i ⊗ₖ (1 : Square v)) ⊗ₖ (1 : Square v')) s r ε) (le : t ≤ v + v') :
    Spanned (fun i => U i ⊗ₖ (1 : Square t)) s r ε :=
  let ⟨f, g, eq⟩ := split_copies m n le
  h.submatrix id f g fun _ => eq _

/-- The rule (Product). If `U` can be hidden as a codeword times a secret matrix, it is enough to hide that matrix. -/
theorem mul {ι : Type} [Fintype ι] {T : J → Matrix n' n F2} {N : ℕ}
    (first : Hides (loss κ x) fun i (A : ι → Matrix m n' F2) => ∃ j ψ, U i = codeword A ψ * T j)
    (next : Spanned T s' r (loss κ y)) (few : card ι ≤ 2 ^ s) (short : s + s' ≤ N)
    (rows : card m ≤ 2 ^ N) (inner : card n' ≤ 2 ^ N) (columns : card n ≤ 2 ^ N) :
    Spanned U (s + s') r (loss κ (x + y + 5 * N + 2)) := by
  obtain ⟨ι', _, few', next⟩ := next
  have products := Ands.biaffine fun (A : ι → Matrix m n' F2) (B : ι' → Matrix n' n F2) (v : ι × ι') => A v.1 * B v.2
  refine ⟨ι × ι', inferInstance, by simpa using mul_le_two_pow few few',
    ((first.seq_loss next).map_loss products (5 * N) ?_ ?_).lose (by omega)⟩
  · simp only [dim_fun, dim_matrix]
    exact (mul_le_two_pow (mul_le_two_pow few (mul_le_two_pow rows inner))
      (mul_le_two_pow few' (mul_le_two_pow inner columns))).trans (two_pow_le (by omega))
  · rintro i ⟨A, B⟩ ⟨j, ⟨ψ, eq⟩, ψ', low⟩
    refine ⟨fun v => ψ v.1 * ψ' v.2, ?_⟩
    dsimp only at eq low ⊢
    rw [← codeword_mul, eq, ← Matrix.mul_add]
    exact (rank_mul_le_right _ _).trans low

end Spanned
end OneHardCode.Pads
