import RigidMatrices.Decomposition.Sparse

/-!
# The words of the rank-metric code

A word is a polynomial in two matrices: the diagonal matrix `x` of the powers of `ω`, and the shift `y`. They commute up
to a scalar, so degrees add under multiplication, and so do the exponents of leading terms.

In the paper `ω` is a root of unity and the shift is cyclic. Here `ω` is any element of large order, and the matrices
are infinite. We only ever look at the window of their first `S` rows and columns.
-/

noncomputable section

namespace RigidMatrices.RankCode

open Finset

variable {L : Type} [Field L] {ω a a' : L} {S S' z z' i j i' j' u v : ℕ} {E E' E'' : ℕ → ℕ → Prop}
  {M M' : Matrix ℕ ℕ L}

/-- The product of two infinite matrices, cut off after `S` terms. -/
def mulBelow (S : ℕ) (A B : Matrix ℕ ℕ L) : Matrix ℕ ℕ L := .of fun u v => ∑ w ∈ range S, A u w * B w v

theorem mulBelow_apply : mulBelow S M M' u v = ∑ w ∈ range S, M u w * M' w v := rfl

theorem zero_mulBelow : mulBelow S 0 M = 0 := by ext; simp [mulBelow_apply]

theorem mulBelow_zero : mulBelow S M 0 = 0 := by ext; simp [mulBelow_apply]

theorem mulBelow_congr {A A' : Matrix ℕ ℕ L} (row : ∀ w < S, A u w = A' u w) (column : ∀ w < S, M w v = M' w v) :
    mulBelow S A M u v = mulBelow S A' M' u v := by
  simp only [mulBelow_apply]
  exact sum_congr rfl fun w hw => by rw [row w (mem_range.1 hw), column w (mem_range.1 hw)]

/-- The first `S` rows and columns. -/
def window (S : ℕ) (M : Matrix ℕ ℕ L) : Square S L := M.submatrix Fin.val Fin.val

/-- The window of `M` is zero. -/
def VanishesBelow (S : ℕ) (M : Matrix ℕ ℕ L) : Prop := ∀ u < S, ∀ v < S, M u v = 0

/-- The monomial `xⁱ yʲ`. Its `j`-th diagonal lists the `i`-th powers of `1, ω, ω², …`. -/
def pauli (ω : L) (i j : ℕ) : Matrix ℕ ℕ L := .of fun u v => if u + j = v then ω ^ (u * i) else 0

theorem pauli_apply : pauli ω i j u v = if u + j = v then ω ^ (u * i) else 0 := rfl

/-- The product of two monomials, by the rule `y x = ω x y`. -/
theorem mulBelow_pauli (hv : v < S) : mulBelow S (a • pauli ω i j) (a' • pauli ω i' j') u v =
    ((a * a' * ω ^ (j * i')) • pauli ω (i + i') (j + j')) u v := by
  simp only [mulBelow_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]
  by_cases h : u + (j + j') = v
  · rw [sum_eq_single (u + j), ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left h]
    · ring
    · exact fun w _ ne => by simp [ne.symm]
    · exact fun out => absurd (mem_range.2 (by omega)) out
  · rw [ite_eq_right h, mul_zero]
    exact sum_eq_zero fun w _ => by grind

/-- A monomial shifts and scales the rows of a matrix. -/
theorem mulBelow_pauli_left (h : u + j < S) : mulBelow S (a • pauli ω i j) M u v = a * ω ^ (u * i) * M (u + j) v := by
  rw [mulBelow_apply, sum_eq_single (u + j)]
  · simp [pauli_apply]
  · exact fun w _ ne => by simp [pauli_apply, ne.symm]
  · exact fun out => absurd (mem_range.2 h) out

/-- On the window, `M` is a combination of the monomials `xⁱ yʲ` with `E i j`. -/
inductive Word (ω : L) (S : ℕ) (E : ℕ → ℕ → Prop) : Matrix ℕ ℕ L → Prop
  | zero : Word ω S E 0
  | term (a : L) {i j : ℕ} : E i j → Word ω S E (a • pauli ω i j)
  | add {M M' : Matrix ℕ ℕ L} : Word ω S E M → Word ω S E M' → Word ω S E (M + M')
  | congr {M M' : Matrix ℕ ℕ L} : Word ω S E M → (∀ u < S, ∀ v < S, M' u v = M u v) → Word ω S E M'

/-- A codeword has degree less than `z` in each of `x` and `y`. -/
abbrev Codeword (ω : L) (S z : ℕ) : Matrix ℕ ℕ L → Prop := Word ω S fun i j => i < z ∧ j < z

namespace Word

theorem mono (h : Word ω S E M) (le : ∀ i j, E i j → E' i j) : Word ω S E' M := by
  induction h with
  | zero => exact .zero
  | term a e => exact .term a (le _ _ e)
  | add _ _ h h' => exact h.add h'
  | congr _ e h => exact h.congr e

theorem of_vanishes (h : VanishesBelow S M) : Word ω S E M := Word.zero.congr h

theorem smul (h : Word ω S E M) (c : L) : Word ω S E (c • M) := by
  induction h with
  | zero => exact of_vanishes fun _ _ _ _ => by simp
  | term a e => exact mul_smul c a (pauli ω _ _) ▸ .term _ e
  | add _ _ h h' => exact (h.add h').congr fun _ _ _ _ => by simp [mul_add]
  | congr _ e h => exact h.congr fun u hu v hv => by simp [e u hu v hv]

theorem sum {ι : Type} {I : Finset ι} {M : ι → Matrix ℕ ℕ L} (h : ∀ t ∈ I, Word ω S E (M t)) :
    Word ω S E (∑ t ∈ I, M t) :=
  sum_induction M _ (fun _ _ => .add) .zero h

/-- A word is supported on the diagonals that its exponents of `y` name. -/
theorem apply_eq_zero (h : Word ω S E M) (hu : u < S) (hv : v < S) (off : ∀ i j, E i j → u + j ≠ v) : M u v = 0 := by
  induction h with
  | zero => rfl
  | term a e => simp [pauli_apply, off _ _ e]
  | add _ _ h h' => simp [h, h']
  | congr _ e h => rw [e u hu v hv, h]

/-- Exponents add. -/
theorem mul (h : Word ω S E M) (h' : Word ω S E' M') (le : ∀ i j i' j', E i j → E' i' j' → E'' (i + i') (j + j')) :
    Word ω S E'' (mulBelow S M M') := by
  induction h with
  | zero => exact of_vanishes fun _ _ _ _ => by simp [mulBelow_apply]
  | add _ _ h₁ h₂ => exact (h₁.add h₂).congr fun _ _ _ _ => by simp [mulBelow_apply, add_mul, sum_add_distrib]
  | congr _ e h => exact h.congr fun u hu v _ => mulBelow_congr (e u hu) fun _ _ => rfl
  | term a e =>
    induction h' with
    | zero => exact of_vanishes fun _ _ _ _ => by simp [mulBelow_apply]
    | add _ _ h₁ h₂ => exact (h₁.add h₂).congr fun _ _ _ _ => by simp [mulBelow_apply, mul_add, sum_add_distrib]
    | congr _ e h => exact h.congr fun u _ v hv => mulBelow_congr (fun _ _ => rfl) fun w hw => e w hw v hv
    | term a' e' => exact (Word.term _ (le _ _ _ _ e e')).congr fun _ _ _ hv => mulBelow_pauli hv

end Word

/-! ## Leading terms -/

/-- The exponents `(i', j')` with `j' < z` that come before `(i, j)` in the lexicographic order. -/
abbrev Before (z i j i' j' : ℕ) : Prop := j' < z ∧ (i' < i ∨ i' = i ∧ j' < j)

/-- `M` is `a xⁱ yʲ` plus earlier terms. The coefficient `a` may be zero. -/
structure Leading (ω : L) (S z i j : ℕ) (a : L) (M : Matrix ℕ ℕ L) : Prop where
  lt : j < z
  rest : Word ω S (Before z i j) (M - a • pauli ω i j)

namespace Leading

theorem word (h : Leading ω S z i j a M) : Word ω S (Before z i (j + 1)) M := by
  have := h.lt
  refine ((h.rest.mono fun _ _ => ?_).add (.term a (i := i) (j := j) ?_)).congr fun _ _ _ _ => by simp
  all_goals unfold Before; omega

theorem add (h : Leading ω S z i j a M) (h' : Leading ω S z i j a' M') : Leading ω S z i j (a + a') (M + M') :=
  ⟨h.lt, (h.rest.add h'.rest).congr fun _ _ _ _ => by simp; ring⟩

theorem smul (h : Leading ω S z i j a M) (c : L) : Leading ω S z i j (c * a) (c • M) :=
  ⟨h.lt, (h.rest.smul c).congr fun _ _ _ _ => by simp; ring⟩

/-- Leading terms multiply. -/
theorem mul (h : Leading ω S z i j a M) (h' : Leading ω S z' i' j' a' M') :
    Leading ω S (z + z') (i + i') (j + j') (a * a' * ω ^ (j * i')) (mulBelow S M M') := by
  have := h.lt
  have := h'.lt
  have top : Word ω S (fun p q => p = i ∧ q = j) (a • pauli ω i j) := .term a ⟨rfl, rfl⟩
  refine ⟨by omega, ((h.rest.mul h'.word ?_).add (top.mul h'.rest ?_)).congr fun u _ v hv => ?_⟩
  · unfold Before; omega
  · unfold Before; omega
  · rw [Matrix.sub_apply, ← mulBelow_pauli hv]
    simp only [Matrix.add_apply, Matrix.sub_apply, mulBelow_apply, sub_mul, mul_sub, sum_sub_distrib]
    ring

/-- A later exponent has the coefficient zero. -/
theorem later (h : Leading ω S z i j a M) (lt : i < i' ∨ i = i' ∧ j < j') (hj : j' < z) : Leading ω S z i' j' 0 M :=
  ⟨hj, (h.word.mono fun _ _ => by unfold Before; omega).congr fun _ _ _ _ => by simp⟩

end Leading

/-- A word with no exponent after `(i, j)` has a coefficient there. -/
theorem Word.exists_coefficient (h : Word ω S (Before z i (j + 1)) M) (hj : j < z) : ∃ a, Leading ω S z i j a M := by
  induction h with
  | zero => exact ⟨0, hj, .of_vanishes fun _ _ _ _ => by simp⟩
  | @term a p q e =>
    by_cases top : p = i ∧ q = j
    · exact ⟨a, hj, .of_vanishes fun _ _ _ _ => by simp [top]⟩
    · exact ⟨0, hj, (Word.term a (i := p) (j := q) (by unfold Before at *; omega)).congr fun _ _ _ _ => by simp⟩
  | add _ _ h h' => exact ⟨_, h.choose_spec.add h'.choose_spec⟩
  | congr _ e h => exact h.imp fun a h => ⟨hj, h.rest.congr fun u hu v hv => by simp [e u hu v hv]⟩

/-- A codeword that does not vanish has a leading term. -/
theorem Word.exists_leading (h : Codeword ω S z M) (ne : ¬VanishesBelow S M) :
    ∃ i < z, ∃ j, ∃ a ≠ 0, Leading ω S z i j a M := by
  by_contra none
  -- Otherwise the exponents could be removed one by one, from the last to the first.
  have row (i) (hi : i < z) (j) (hj : j ≤ z) (h : Word ω S (Before z i j) M) : Word ω S (Before z i 0) M := by
    induction j with
    | zero => exact h
    | succ j ih =>
      obtain ⟨a, lead⟩ := h.exists_coefficient hj
      obtain rfl : a = 0 := not_not.1 fun ha => none ⟨i, hi, j, a, ha, lead⟩
      exact ih (by omega) (lead.rest.congr fun _ _ _ _ => by simp)
  have rows (i) (hi : i ≤ z) (h : Word ω S (Before z i 0) M) : False := by
    induction i with
    | zero => exact ne fun u hu v hv => h.apply_eq_zero hu hv (by unfold Before; omega)
    | succ i ih => exact ih (by omega) (row i hi z le_rfl (h.mono (by unfold Before; omega)))
  exact rows z le_rfl (h.mono (by unfold Before; omega))

end RigidMatrices.RankCode
