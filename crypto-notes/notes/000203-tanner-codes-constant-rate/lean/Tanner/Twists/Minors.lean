import Shared.Algebra.MvPolynomial.Determinant
import Tanner.Twists.Group
import Tanner.Twists.LocalCodes

/-!
# Minors have low degree on every coset (Lemma C.4, Step 1)

Multiplying on the right by an element of a Heisenberg group adds columns to later columns, inside blocks of three. A
minor on consecutive columns notices this only in the block that sticks out at its left edge. So however large it is,
the minor has degree at most `2` on every coset, and it is constant if a block starts at its first column.
-/

noncomputable section

namespace Tanner.Twists
open Finset Periodic

variable {F : Type} [Field F] {m : ℕ}

/-- Adding to each row a combination of earlier rows does not change a determinant. -/
theorem det_eq_of_sub_mem_span {n : ℕ} {A B : Fin n → Fin n → F}
    (h : ∀ b, B b - A b ∈ Submodule.span F (A '' ({b' | b' < b} : Finset _))) :
    (Matrix.of B).det = (Matrix.of A).det := by
  choose c hc using fun b => (Submodule.mem_span_image_finset_iff_exists_fun' F).1 (h b)
  let T : Matrix (Fin n) (Fin n) F := .of fun b b' => if b' < b then c b b' else 0
  have product : Matrix.of B = (1 + T) * Matrix.of A := by
    ext b a
    have := congrFun (hc b) a
    rw [Finset.sum_apply, sum_filter] at this
    rw [add_mul, one_mul]
    simp_all [T, Matrix.mul_apply]
  have unitriangular : (1 + T).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ fun b b' (h : b < b') => by simp [T, Matrix.one_apply_ne h.ne, h.not_gt]]
    simp [T]
  rw [product, Matrix.det_mul, unitriangular, one_mul]

/-! ## One minor -/

/-- The size of the minor `M_{k, j}`: the largest for which no entry has height more than `m`. -/
abbrev minorSize (m j : ℕ) : ℕ := (m + 2 - j) / 2

theorem height_le {j : ℕ} (a b : Fin (minorSize m j)) : j + a + b ≤ m := by
  have := a.2
  have := b.2
  simp only [minorSize] at *
  omega

/-- The column `k + b` of `x`, in the rows `k - j - a`. -/
def column (k : ZMod 3) (j : ℕ) (x : Periodic F m) (b a : Fin (minorSize m j)) : F :=
  x.entry (k - (j + a : ℕ)) (j + a + b)

/-- The minor `M_{k, j}`. Its corner nearest to the diagonal lies in the column `k` and has height `j`. -/
def minor (k : ZMod 3) (j : ℕ) (x : Periodic F m) : F := (Matrix.of (column k j x)).det

/-- On a coset of `Hₖ`, every entry is an affine function. -/
theorem hasDegreeLE_entry (x : Periodic F m) (k a : ZMod 3) {n : ℕ} (hn : n ≤ m) :
    HasDegreeLE (fun v => (x * block m k v).entry a n) 1 := by
  have term (b : ZMod 3) (l : ℕ) (i : Fin 3) : HasDegreeLE (fun v => (x * single m b l (v i)).entry a n) 1 := by
    simp only [entry_mul_single hn]
    split_ifs
    exacts [(hasDegreeLE_apply i).const_mul _, .const 0]
  simp only [block, mul_add, entry_add]
  exact (((HasDegreeLEIn.const _).add (term ..)).add (term ..)).add (term ..)

/-- If a block starts at the column `k + c`, then a column from there on changes only by earlier columns from there
on. -/
theorem column_mul_block_sub_mem (x : Periodic F m) (k : ZMod 3) (v : Fin 3 → F) {j c : ℕ} {b : Fin (minorSize m j)}
    (hb : c ≤ b) {V : Submodule F (Fin (minorSize m j) → F)} (earlier : ∀ b' < b, c ≤ b' → column k j x b' ∈ V) :
    column k j (x * block m (k + c) v) b - column k j x b ∈ V := by
  -- This term adds the column `o` of each block to its column `o + i`.
  have term (o i : ℕ) (t : F) (later : 0 < i) (inside : o + i < 3) :
      column k j (x * single m (k + c + o) i t) b ∈ V := by
    have hit (a : ℕ) : (i ≤ j + a + b ∧ k - (j + a : ℕ) + (j + a + b - i : ℕ) = k + c + o) ↔
        i ≤ j + a + b ∧ b % 3 = (c + o + i) % 3 := and_congr_right fun le => by
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_sub le]
      push_cast
      constructor <;> intro h <;> linear_combination h
    by_cases same : b % 3 = (c + o + i) % 3
    · have source : b.val - i < b ∧ c ≤ b.val - i := by omega
      convert V.smul_mem t (earlier ⟨b - i, source.1.trans b.2⟩ source.1 source.2)
      ext a
      rw [column, entry_mul_single (height_le a b), ite_eq_left ((hit a).2 ⟨by omega, same⟩), mul_comm,
        Nat.add_sub_assoc (by omega)]
      rfl
    · convert V.zero_mem
      ext a
      exact (entry_mul_single (height_le a b) t).trans (ite_eq_right fun h => same ((hit a).1 h).2)
  convert V.add_mem (V.add_mem (term 0 1 (v 0) (by omega) (by omega)) (term 1 1 (v 1) (by omega) (by omega)))
    (term 0 2 (v 2) (by omega) (by omega))
  ext a
  simp only [column, block, mul_add, mul_one, entry_add, Pi.add_apply, Pi.sub_apply, Nat.cast_zero, Nat.cast_one,
    add_zero]
  ring

/-- **A minor has degree at most `c` on a coset whose blocks start `c` columns inside it.** -/
theorem hasDegreeLE_minor (x : Periodic F m) (k : ZMod 3) (j c : ℕ) :
    HasDegreeLE (fun v => minor k j (x * block m (k + c) v)) c := by
  -- It is enough to change the first `c` columns.
  let A (v : Fin 3 → F) (b : Fin (minorSize m j)) :=
    if b < c then column k j (x * block m (k + c) v) b else column k j x b
  have same (v) : minor k j (x * block m (k + c) v) = (Matrix.of (A v)).det := det_eq_of_sub_mem_span fun b => by
    rcases Nat.lt_or_ge b c with hb | hb
    · simp [A, hb]
    · rw [show A v b = _ from ite_eq_right hb.not_gt]
      exact column_mul_block_sub_mem x k v hb fun b' lt le => Submodule.subset_span ⟨b', by simpa, ite_eq_right le.not_gt⟩
  have degree (b a) : HasDegreeLE (fun v => A v b a) (if b < c then 1 else 0) := by
    simp only [A]
    split_ifs
    exacts [hasDegreeLE_entry x _ _ (height_le a b), .const _]
  refine ((HasDegreeLEIn.det (A := fun v => (Matrix.of (A v)).transpose) fun a b => degree b a).congr
    fun v => by rw [same, Matrix.det_transpose]).mono ?_
  rw [← card_filter]
  exact (card_le_card_of_injOn Fin.val (fun b hb => by simpa using hb) Fin.val_injective.injOn).trans (card_range c).le

/-! ## The function `Φ` -/

/-- `Mₖ`, the product of the six minors `M_{k, 1}, …, M_{k, 6}`. -/
def sixMinors (k : ZMod 3) (x : Periodic F m) : F := ∏ j : Fin 6, minor k (j + 1) x

theorem hasDegreeLE_sixMinors (x : Periodic F m) (k k' : ZMod 3) :
    HasDegreeLE (fun v => sixMinors k (x * block m k' v)) (6 * (k' - k).val) := by
  simpa only [sixMinors, ZMod.natCast_zmod_val, add_sub_cancel, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    using HasDegreeLEIn.prod (I := univ) fun (j : Fin 6) _ => hasDegreeLE_minor x k (j + 1) (k' - k).val

variable {e : ℕ} [NeZero e]

/-- The exponent `q - 1` is shared: each of its binary digits goes to one of `M₀, M₁, M₂`. -/
def Φ (J : ZMod e → ZMod 3) (x : Periodic F m) : F := ∏ y, sixMinors (J y) x ^ 2 ^ y.val

/-- **`Φ` satisfies the local constraints.** On a coset of `Hₖ` the factor `Mₖ` is constant, so its digits go unused. -/
theorem Φ_mem_localCode (J : ZMod e → ZMod 3) (x : Periodic F m) (k : ZMod 3) :
    (fun v => Φ J (x * block m k v)) ∈ localCode F (Fin 3) J k := by
  obtain ⟨c, const⟩ := hasDegreeLEIn_zero_iff.1 ((hasDegreeLE_sixMinors x k k).mono (by simp))
  have others : (fun v => ∏ y with J y ≠ k, sixMinors (J y) (x * block m k v) ^ 2 ^ y.val) ∈ localCode F (Fin 3) J k :=
    Submodule.subset_span ⟨fun y v => sixMinors (J y) (x * block m k v),
      fun y => (hasDegreeLE_sixMinors x (J y) k).mono (by have := (k - J y).val_lt; omega), rfl⟩
  convert Submodule.smul_mem _ (∏ y with J y = k, c ^ 2 ^ y.val) others using 1
  ext v
  rw [Φ, ← prod_filter_mul_prod_filter_not univ (J · = k)]
  exact congrArg (· * _) (prod_congr rfl fun y hy => by rw [(mem_filter.1 hy).2, const v])

end Tanner.Twists
