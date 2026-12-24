import ShiftConjugacy.Arithmetic.RegularRepresentation
/-!
# The size of the regular representation

Everything that is computed from a basis of small matrices is small: the Gram matrix, the coordinates, the
multiplication table and the dual basis. This is bookkeeping.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {O : Order V} {n n' c : ℕ}

theorem Small.entry_smul {M g : Matrix ι ι ℚ} (h : Small n M) (h' : Small n' g) (i j : ι) :
    Small (n * n') (M i j • g) := by
  have scalar : Small n (M i j • (1 : Matrix ι ι ℚ)) := by
    refine ⟨h.pos, fun v => ?_, fun v hv => ?_⟩ <;> rw [vecMul_smul, vecMul_one]
    · rw [standard.norm_smul]; gcongr; exact_mod_cast h.abs_le i j
    · rw [smul_smul]; exact standard.smul_mem (h.entry_mem i j) hv
  simpa only [Matrix.smul_mul, one_mul] using scalar.mul h'

/-- `c` bounds the basis and its structure constants, when `n` bounds the order. -/
structure Order.Basis.SizeLE (b : O.Basis ι) (n c : ℕ) : Prop where
  order : O.SizeLE n
  le : n ≤ c
  card_le : Fintype.card ι ≤ c
  vector : ∀ i, EntriesLE c (b.vector i).val
  gram : Small c b.gram.val
  one : Small c (of fun _ => b.coord 1)
  denominators : ∀ x i, c ! * b.coord x i ∈ ints
  left : ∀ i, Small c (b.left (b.vector i))
  dual : ∀ i, Small c (b.dual i)
  right : ∀ x : O.ring, EntriesLE n x.val → Small c (b.right x)

/-- Bounds the number of basis vectors and their entries. -/
def vectorBound (n : ℕ) : ℕ := (2 * solutionBound n n 2 + 1) ^ (n * n) + solutionBound n n 2 + n + 1

/-- Bounds the traces of products of up to three matrices of size `s`. -/
def gramBound (s : ℕ) : ℕ := s * (s * (s * s * (s * (s * s * s + s) * s))) + 1 + s

/-- Bounds the multiplication table. -/
def tableBound (s : ℕ) : ℕ := gramBound s * inverseBound (gramBound s)

/-- Bounds the dual basis, when `t` bounds the table. -/
def dualBound (s t : ℕ) : ℕ := s * (inverseBound (s * (s * (t * t)) + (t * t)! + s) * t) + 1

/-- Bounds all of these. -/
def basisBound (s : ℕ) : ℕ := s + gramBound s + inverseBound (gramBound s) + tableBound s + dualBound s (tableBound s)

theorem Order.Basis.small_dual (b : O.Basis ι) {s t : ℕ} (hι : Fintype.card ι ≤ s)
    (h : ∀ i, Small t (b.left (b.vector i))) (i : ι) : Small (dualBound s t) (b.dual i) := by
  have product (i j) : Small (t * t) _ := (h i).mul (h j)
  have gram : Small (s * (s * (t * t)) + (t * t)!) b.regularGram.val := by
    refine small_of_entries hι (Nat.factorial_pos _) (fun i j => ?_) fun i j => ?_
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (product i j).abs_le k k).trans ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right _ hι
    · have := sum_mem (S := ints) (t := univ) fun k _ => (product i j).entry_mem k k
      rwa [← Finset.mul_sum] at this
  exact Bounded.sum hι fun j _ => (Small.inv (gram.mono (Nat.le_add_right _ s)) (by omega)).entry_smul (h j) i j

/-- **A small order has a small regular representation.** -/
theorem Order.SizeLE.exists_small_basis (h : O.SizeLE n) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : O.Basis ι), b.SizeLE n (basisBound (vectorBound n)) := by
  obtain ⟨ι, _, _, b, hι, vector⟩ := h.exists_basis
  obtain ⟨s, hs, le, pos, hι, vector⟩ : ∃ s, vectorBound n = s ∧ n ≤ s ∧ 1 ≤ s ∧ Fintype.card ι ≤ s ∧
      ∀ i, EntriesLE s (b.vector i).val := by
    refine ⟨_, rfl, ?_, ?_, ?_, fun i => entriesLE_mono (vector i) ?_⟩ <;> unfold vectorBound <;> omega
  have hV := h.card_le.trans le
  have pairing {x : ι → O.ring} (hx : ∀ i, EntriesLE (s * s * s + s) (x i).val) :
      Small (gramBound s) (of fun i j => (O.trace (x i * b.vector j) : ℚ)) := by
    refine (small_of_entries hι one_pos (fun i j => ?_) fun i j => by simp).mono (Nat.le_add_right ..)
    rw [of_apply, ← Int.cast_abs, ← Int.cast_natCast, Int.cast_le]
    exact abs_sum_le hV fun v => entriesLE_mul hV (entriesLE_mono h.a_le le) (entriesLE_mul hV (hx i) (vector j)) v v
  have gram : Small (gramBound s) b.gram.val := by
    rw [Matrix.ext (N := of _) b.gram_apply]; exact pairing fun i => entriesLE_mono (vector i) (by omega)
  have inverse := gram.inv (hι.trans (Nat.le_add_left ..))
  -- Coordinates are traces, times the inverse of the Gram matrix.
  have table {x y : ι → O.ring} (hx : ∀ i, EntriesLE s (x i).val) (hy : ∀ i, EntriesLE s (y i).val) :
      Small (tableBound s) (of fun i => b.coord (x i * y i)) :=
    (pairing (x := fun i => x i * y i) fun i => entriesLE_mono (entriesLE_mul hV (hx i) (hy i)) (by omega)).mul inverse
  have left (i) : Small (tableBound s) (b.left (b.vector i)) := table (fun _ => vector i) vector
  have one (_ : ι) : EntriesLE s (1 : O.ring).val := entriesLE_mono entriesLE_one pos
  refine ⟨ι, _, _, b, ?_⟩
  rw [hs, basisBound]
  exact
    { order := h
      le := by omega
      card_le := by omega
      vector i := entriesLE_mono (vector i) (by omega)
      gram := gram.mono (by omega)
      one := Bounded.mono (by simpa only [mul_one] using table one one) (show tableBound s ≤ _ by omega)
      denominators x := (inverse.mono (by omega)).mem (fun j => O.trace (x * b.vector j)) fun _ => intCast_mem _ _
      left i := (left i).mono (by omega)
      dual i := (b.small_dual hι left i).mono (by omega)
      right x hx := (table vector fun _ => entriesLE_mono hx le).mono (by omega) }

end ShiftConjugacy.Arithmetic
