import OneHardCode.Pads.Basic

/-!
# Products of public and secret matrices

The pads are built from alternating products `X₀ Z X₁ Z ⋯ X_k` with public matrices `X_i`. The notion `Factored` corresponds
to the paper's factorization procedures (Section 11.1). Unlike the paper, we use the same secret matrix `Z` in every place.
Then "`U` can be written with `Z`" is a transitive relation.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

section
variable {R : Type} [Monoid R]

/-- The product `X 0 * Z 0 * X 1 * ⋯ * Z (k - 1) * X k`. -/
def word (X Z : ℕ → R) : ℕ → R
  | 0 => X 0
  | k + 1 => word X Z k * Z k * X (k + 1)

theorem word_congr {X X' Z Z' : ℕ → R} {k : ℕ} (hX : ∀ i ≤ k, X i = X' i) (hZ : ∀ i < k, Z i = Z' i) :
    word X Z k = word X' Z' k := by
  induction k with
  | zero => exact hX 0 le_rfl
  | succ k ih => rw [word, word, ih (fun i _ => hX i (by omega)) fun i _ => hZ i (by omega), hX _ le_rfl, hZ k (by omega)]

theorem word_append (X X' : ℕ → R) (z c : R) (k j : ℕ) :
    word (fun i => if i < k then X i else if i = k then X k * c * X' 0 else X' (i - k)) (fun _ => z) (k + j) =
      word X (fun _ => z) k * c * word X' (fun _ => z) j := by
  induction j with
  | zero =>
    cases k with
    | zero => simp [word]
    | succ k =>
      rw [Nat.add_zero, word, word, word_congr (X' := X) (k := k) (fun i _ => ite_eq_left (by omega)) fun _ _ => rfl]
      simp [word, mul_assoc]
  | succ j ih =>
    rw [← Nat.add_assoc, word, ih, ite_eq_right (by omega), ite_eq_right (by omega), show k + j + 1 - k = j + 1 by omega]
    simp only [word, mul_assoc]

end

variable {I J P S S' m n o m' n' w w' : Type} [AddCommGroup P] [Fintype w] [DecidableEq w] [Fintype w'] [DecidableEq w']
  {k k' c c' r r' κ x x' : ℕ} {ε : ℝ} {Z : S → Matrix w w F2}

theorem rank_word_le (X : ℕ → Matrix w w F2) {Z Z' : ℕ → Matrix w w F2} (h : ∀ i < k, (Z i + Z' i).rank ≤ r) :
    (word X Z k + word X Z' k).rank ≤ k * r := by
  induction k with
  | zero => simp [word, F2.module_add_self]
  | succ k ih =>
    have old := rank_sandwich (ih fun i _ => h i (by omega)) (1 : Matrix w w F2) (Z k * X (k + 1))
    simp only [Matrix.one_mul, ← Matrix.mul_assoc] at old
    exact (rank_triangle old (rank_sandwich (h k (by omega)) _ _)).trans_eq (Nat.succ_mul _ _).symm

/-! ## Products as functions of a public string and a secret -/

/-- `F` is a product with `k` factors `Z`, whose public factors take `c` matrix multiplications to compute. -/
def IsWord (Z : S → Matrix w w F2) (k c : ℕ) (F : P → S → Matrix m n F2) : Prop :=
  ∃ (L : Matrix m w F2) (R : Matrix w n F2) (X : P → ℕ → Matrix w w F2), Ands X (c * card w ^ 4) ∧
    ∀ p ψ, F p ψ = L * word (X p) (fun _ => Z ψ) k * R

namespace IsWord
variable {F : P → S → Matrix m n F2}

theorem sandwich [Fintype m] [Fintype n] {F' : P → S → Matrix m' n' F2} (h : IsWord Z k c F) (A : Matrix m' m F2)
    (B : Matrix n n' F2) (eq : ∀ p ψ, F' p ψ = A * F p ψ * B) : IsWord Z k c F' :=
  let ⟨L, R, X, cheap, h⟩ := h
  ⟨A * L, R * B, X, cheap, fun _ _ => by simp only [eq, h, Matrix.mul_assoc]⟩

theorem submatrix [Fintype m] [Fintype n] {F' : P → S → Matrix m' n' F2} (h : IsWord Z k c F) (f : m' → m) (g : n' → n)
    (eq : ∀ p ψ, F' p ψ = (F p ψ).submatrix f g) : IsWord Z k c F' :=
  let ⟨A, B, e⟩ := submatrix_eq_mul f g
  h.sandwich A B fun p ψ => (eq p ψ).trans (e _)

theorem secret : IsWord Z 1 0 fun _ : P => Z := ⟨1, 1, fun _ _ => 1, .of_affine (.const _), by simp [word]⟩

theorem of_affine [Fintype m] [Fintype n] {f : P → Matrix m n F2} (h : Affine f) (rows : card m ≤ card w)
    (columns : card n ≤ card w) : IsWord Z 0 0 fun p _ => f p :=
  let ⟨L, R, store, affine, eq⟩ := exists_extension rows columns
  ⟨L, R, fun p _ => store (f p), .of_affine (.pi fun _ => h.map affine), fun _ _ => eq _⟩

theorem mul [Fintype n] {F' : P → S → Matrix n o F2} (h : IsWord Z k c F) (h' : IsWord Z k' c' F') :
    IsWord Z (k + k') (c + c' + 1) fun p ψ => F p ψ * F' p ψ := by
  obtain ⟨L, R, X, cheap, eq⟩ := h
  obtain ⟨L', R', X', cheap', eq'⟩ := h'
  have seam := (Ands.biaffine fun A B : Matrix w w F2 => A * (R * L') * B).pre
    fun Y : (ℕ → Matrix w w F2) × (ℕ → Matrix w w F2) => (Y.1 k, Y.2 0)
  have join := seam.share (.affine fun Y i => if i < k then Y.1.1 i else if i = k then Y.2 else Y.1.2 (i - k))
  refine ⟨L, R', _, (join.comp (cheap.pair cheap')).mono (le_of_eq (by rw [dim_matrix]; ring)), fun p ψ => ?_⟩
  dsimp only
  rw [word_append]
  simp only [eq, eq', Matrix.mul_assoc]

/-- A product of products. -/
theorem word {X : P → ℕ → Matrix w' w' F2} {G : P → S → ℕ → Matrix w' w' F2} (fits : card w' ≤ card w) (hX : Affine X)
    (hG : ∀ i < k, IsWord Z k' 0 fun p ψ => G p ψ i) : IsWord Z (k * k') (2 * k) fun p ψ => word (X p) (G p ψ) k := by
  have factor (i) : IsWord Z 0 0 fun p _ => X p i := of_affine (hX.additive (· i) fun _ _ => rfl) fits fits
  induction k with
  | zero => rw [Nat.zero_mul]; exact factor 0
  | succ k ih => rw [Nat.succ_mul]; exact ((ih fun i _ => hG i (by omega)).mul (hG k (by omega))).mul (factor (k + 1))

end IsWord

/-! ## Hiding a matrix as a product -/

variable [Fintype n] [Fintype n'] {U : I → Matrix m n F2}

/-- Each `U i` can be hidden as a product with `k` factors `Z ψ`, up to rank `r`. The outer matrices are fixed. -/
def Writes (U : I → Matrix m n F2) (Z : S → Matrix w w F2) (k r : ℕ) (ε : ℝ) : Prop :=
  ∃ (L : Matrix m w F2) (R : Matrix w n F2),
    Hides ε fun i (X : ℕ → Matrix w w F2) => ∃ ψ, (U i + L * word X (fun _ => Z ψ) k * R).rank ≤ r

theorem IsWord.writes {F : P → S → Matrix m n F2} {y W : ℕ} (word : IsWord Z k c F)
    (h : Hides (loss κ x) fun i p => ∃ ψ, (U i + F p ψ).rank ≤ r) (few : c ≤ 2 ^ y) (narrow : card w ≤ 2 ^ W) :
    Writes U Z k r (loss κ (x + (y + W * 4 + 1))) :=
  let ⟨L, R, _, cheap, eq⟩ := word
  ⟨L, R, h.map_loss cheap _ (mul_le_two_pow few (pow_mul 2 W 4 ▸ Nat.pow_le_pow_left narrow 4))
    fun _ p h => h.imp fun ψ h => eq p ψ ▸ h⟩

namespace Writes

theorem mono (h : Writes U Z k r (loss κ x)) (hr : r ≤ r') (hx : x ≤ x') : Writes U Z k r' (loss κ x') :=
  let ⟨L, R, h⟩ := h
  ⟨L, R, (h.lose hx).imp fun _ _ h => h.imp fun _ h => h.trans hr⟩

/-- A product for the secret matrix is substituted into the product. -/
theorem trans {Z' : S' → Matrix w' w' F2} {y W : ℕ} (h : Writes U Z k r (loss κ x)) (h' : Writes Z Z' k' r' (loss κ x'))
    (short : k ≤ 2 ^ y) (fits : card w ≤ card w') (narrow : card w' ≤ 2 ^ W) :
    Writes U Z' (k * k') (r + k * r') (loss κ (x + x' + y + 4 * W + 3)) := by
  obtain ⟨L, R, h⟩ := h
  obtain ⟨L', R', h'⟩ := h'
  have inner : IsWord Z' k' 0 fun (p : (ℕ → Matrix w w F2) × (ℕ → Matrix w' w' F2)) ψ =>
      L' * word p.2 (fun _ => Z' ψ) k' * R' := ⟨L', R', _, .of_affine (AffineIn.refl _).snd, fun _ _ => rfl⟩
  have outer := (IsWord.word (k := k) fits (AffineIn.refl _).fst fun _ _ => inner).sandwich L R fun _ _ => rfl
  refine (outer.writes (y := y + 1) ((h.seq_loss h').imp ?_) (by omega) narrow).mono le_rfl (by omega)
  exact fun i p ⟨ψ, h, ψ', h'⟩ => ⟨ψ', rank_triangle h (rank_sandwich (rank_word_le _ fun _ _ => h') _ _)⟩

/-- The secret matrix may be replaced by one that contains it. -/
theorem enlarge {Z' : S → Matrix w' w' F2} (h : Writes U Z k r ε) (A : Matrix w w' F2) (B : Matrix w' w F2) (one : A * B = 1)
    (eq : ∀ ψ, Z ψ = A * Z' ψ * B) : Writes U Z' k r ε := by
  obtain ⟨L, R, h⟩ := h
  have same (X : ℕ → Matrix w w F2) (ψ k) : word (fun i => B * X i * A) (fun _ => Z' ψ) k = B * word X (fun _ => Z ψ) k * A := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [word, ih]; simp only [eq, Matrix.mul_assoc]
  refine ⟨L * A, B * R, h.map id (fun X i => B * X i * A) fun i X h => h.imp fun ψ h => ?_⟩
  have cancel (C : Matrix w n F2) : A * (B * C) = C := by rw [← Matrix.mul_assoc, one, Matrix.one_mul]
  rw [same]
  simpa only [Matrix.mul_assoc, cancel, id] using h

end Writes

/-- **A factorization.** Each `U i` can be hidden, up to rank `r`, as a product of matrices on `W` index bits with at most `2 ^ h`
secret factors. These act on only `a` of the index bits, and are affine in a secret of length `2 ^ s`. -/
def Factored (U : I → Matrix m n F2) (W a s h r : ℕ) (ε : ℝ) : Prop :=
  ∃ (b t k : ℕ) (S : Space) (Γ : S → Square b), b ≤ a ∧ b + t ≤ W ∧ dim S ≤ 2 ^ s ∧ k ≤ 2 ^ h ∧ Affine Γ ∧
    Writes U (fun ψ => Γ ψ ⊗ₖ (1 : Square t)) k r ε

namespace Factored
variable {W W' a a' s s' h h' : ℕ}

theorem mono (H : Factored U W a s h r (loss κ x)) (hr : r ≤ r') (le : W ≤ W' ∧ a ≤ a' ∧ s ≤ s' ∧ h ≤ h' ∧ x ≤ x') :
    Factored U W' a' s' h' r' (loss κ x') :=
  let ⟨b, t, k, S, Γ, _, _, short, few, affine, H⟩ := H
  ⟨b, t, k, S, Γ, by omega, by omega, short.trans (two_pow_le (by omega)), few.trans (two_pow_le (by omega)), affine,
    H.mono hr (by omega)⟩

theorem sandwich [Fintype m] {U' : J → Matrix m' n' F2} (H : Factored U W a s h r ε) (input : J → I) (A : Matrix m' m F2)
    (B : Matrix n n' F2) (eq : ∀ j, U' j = A * U (input j) * B) : Factored U' W a s h r ε :=
  let ⟨b, t, k, S, Γ, hb, ht, short, few, affine, L, R, H⟩ := H
  ⟨b, t, k, S, Γ, hb, ht, short, few, affine, A * L, R * B,
    H.comap input fun _ _ h => h.imp fun _ h => by simpa only [eq, Matrix.mul_assoc] using rank_sandwich h A B⟩

theorem self {S : Space} {Γ : S → Square a} (affine : Affine Γ) (short : dim S ≤ 2 ^ s) (t κ : ℕ) :
    Factored (fun ψ => Γ ψ ⊗ₖ (1 : Square t)) (a + t) a s 0 0 (loss κ 0) :=
  ⟨a, t, 1, S, Γ, le_rfl, le_rfl, short, le_rfl, affine, 1, 1,
    (Hides.const (fun _ => 1) fun ψ => ⟨ψ, by simp [word, F2.module_add_self]⟩).mono loss_nonneg⟩

/-- Substituting a factorization for the secret factor. -/
theorem subst (H : Factored U W a s h r (loss κ x)) (wider : W ≤ W')
    (H' : ∀ (b t : ℕ) (S : Space) (Γ : S → Square b), b ≤ a → b + t ≤ W → dim S ≤ 2 ^ s → Affine Γ →
      Factored (fun ψ => Γ ψ ⊗ₖ (1 : Square t)) W' a' s' h' r' (loss κ x')) :
    Factored U W' a' s' (h + h') (r + 2 ^ h * r') (loss κ (x + x' + h + 4 * W' + 3)) := by
  obtain ⟨b, t, k, S, Γ, hb, ht, short, few, affine, H⟩ := H
  obtain ⟨b', t', k', S', Γ', hb', ht', short', few', affine', H'⟩ := H' b t S Γ hb ht short affine
  obtain ⟨A, B, one⟩ := exists_retract (m := Fin (2 ^ t')) (n := Fin (2 ^ (W' - b')))
    (by simpa using two_pow_le (show t' ≤ W' - b' by omega))
  have wide := H'.enlarge (Z' := fun ψ => Γ' ψ ⊗ₖ (1 : Square (W' - b'))) ((1 : Square b') ⊗ₖ A) ((1 : Square b') ⊗ₖ B)
    (by simp [← mul_kronecker_mul, one]) (by simp [← mul_kronecker_mul, one])
  refine ⟨b', W' - b', k * k', S', Γ', hb', by omega, short', mul_le_two_pow few few', affine',
    (H.trans wide few ?_ ?_).mono (by gcongr) le_rfl⟩
  all_goals simp only [card_prod, card_fin, ← pow_add]; exact two_pow_le (by omega)

end Factored
end OneHardCode.Pads
