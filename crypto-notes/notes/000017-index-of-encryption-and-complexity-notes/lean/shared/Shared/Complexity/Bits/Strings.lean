import Shared.Complexity.Bits.Affine

/-! Bit strings of fixed length: concatenation, division into blocks, truncation, padding, and sums indexed
by strings. -/

noncomputable section

namespace Complexity

variable {m n : ℕ}

/-- Strings of `m` bits. -/
abbrev V (m : ℕ) : Type := Fin m → F2

/-- The prefix of length `m`. -/
def left (z : V (m + n)) : V m := fun j => z (Fin.castAdd n j)
/-- The suffix of length `n`. -/
def right (z : V (m + n)) : V n := fun j => z (Fin.natAdd m j)

@[simp] theorem left_append (x : V m) (y : V n) : left (Fin.append x y) = x :=
  funext (Fin.append_left x y)
@[simp] theorem right_append (x : V m) (y : V n) : right (Fin.append x y) = y :=
  funext (Fin.append_right x y)

@[fun_prop] theorem isProj_left : IsProj (left : V (m + n) → _) := IsProj.pi fun _ => IsProj.apply _
@[fun_prop] theorem isProj_right : IsProj (right : V (m + n) → _) := IsProj.pi fun _ => IsProj.apply _
@[fun_prop] theorem isAffine_left : IsAffine (left : V (m + n) → _) := isProj_left.isAffine
@[fun_prop] theorem isAffine_right : IsAffine (right : V (m + n) → _) := isProj_right.isAffine

/-- Division of a string into `m` blocks. -/
def blocks (m n : ℕ) : V (m * n) ≃ₗ[F2] (Fin m → V n) where
  toFun z r i := z (finProdFinEquiv (r, i))
  invFun y p := y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := funext fun p => congrArg z (finProdFinEquiv.apply_symm_apply p)
  right_inv _ := funext fun _ => funext fun _ => by simp

/-! ## Truncation and padding -/

/-- Extend a string of `m` bits by zeros and keep the first `n` bits. -/
def resize (m n : ℕ) : V m →ₗ[F2] V n where
  toFun x i := if h : i.1 < m then x ⟨i, h⟩ else 0
  map_add' x y := funext fun i => by by_cases h : i.1 < m <;> simp [h]
  map_smul' c x := funext fun i => by by_cases h : i.1 < m <;> simp [h]

theorem resize_apply (x : V m) (i : Fin n) : resize m n x i = if h : i.1 < m then x ⟨i, h⟩ else 0 := rfl

@[simp] theorem resize_self (x : V m) : resize m m x = x := funext fun i => by simp [resize_apply]

/-- Truncating a padded string to its original length recovers it. -/
theorem resize_resize (h : m ≤ n) (x : V m) : resize n m (resize m n x) = x :=
  funext fun i => by simp [resize_apply, i.2.trans_le h]

theorem resize_injective (h : m ≤ n) : Function.Injective (resize m n) :=
  Function.LeftInverse.injective (resize_resize h)

@[fun_prop] theorem isProj_resize : IsProj (resize m n) := IsProj.pi fun i => by
  simp only [resize_apply]
  split_ifs <;> fun_prop

/-- Replace the first bits of a longer string by a short string. -/
def overwrite (x : V m) (r : V n) : V n := fun j => if h : j.1 < m then x ⟨j, h⟩ else r j

theorem resize_overwrite (h : m ≤ n) (x : V m) (r : V n) : resize n m (overwrite x r) = x :=
  funext fun i => by simp [resize_apply, overwrite, i.2.trans_le h]

theorem overwrite_resize (v : V n) : overwrite (resize n m v) v = v :=
  funext fun j => by simp [resize_apply, overwrite]

@[fun_prop] theorem isProj_overwrite : IsProj fun q : V m × V n => overwrite q.1 q.2 := IsProj.pi fun j => by
  unfold overwrite
  split_ifs <;> fun_prop

/-! ## Sums indexed by strings -/

variable {M : Type} [AddCommMonoid M]

/-- Summing over strings is the same as summing over the prefix and over the suffix. -/
theorem sum_left_right (f : V m → V n → M) :
    ∑ z : V (m + n), f (left z) (right z) = ∑ x, ∑ y, f x y := by
  rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv m n).sum_comp]
  exact Finset.sum_congr rfl fun p _ => by simp [Fin.appendEquiv]

/-- Summing over short strings is the same as summing over the long strings whose last bits are zero. -/
theorem sum_ite_resize (h : m ≤ n) (f : V n → M) :
    ∑ y, (if resize m n (resize n m y) = y then f y else 0) = ∑ x, f (resize m n x) :=
  sum_ite_pad_cut (resize_resize h) f

/-- Summation over those strings that coincide with `z` at all positions outside the range of `ε`. -/
theorem sum_ite_outside {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (ε : I ↪ I')
    (z : I' → F2) (f : (I' → F2) → M) :
    ∑ y, (if ∀ j, (∀ i, ε i ≠ j) → z j = y j then f y else 0) = ∑ x, f (Function.extend ε x z) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun x _ => Function.extend ε x z) (fun x _ => ?_)
    (fun _ _ _ _ eq => Function.extend_injective ε.injective z eq) (fun y hy => ⟨y ∘ ε, Finset.mem_univ _, ?_⟩)
    fun _ _ => rfl).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => (Function.extend_apply' _ _ _ (not_exists.2 hj)).symm⟩
  · funext j
    by_cases h : ∃ i, ε i = j
    · obtain ⟨i, rfl⟩ := h
      exact ε.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ h).trans ((Finset.mem_filter.1 hy).2 j (not_exists.1 h))

/-- Splitting the positions into two parts turns a sum over strings into a double sum. -/
theorem sum_cut {ι A B : Type} [Fintype ι] [Fintype A] [Fintype B] [DecidableEq ι] [DecidableEq A] [DecidableEq B]
    (ε : ι ≃ A ⊕ B) (f : (ι → F2) → M) :
    ∑ x, f x = ∑ x₀ : B → F2, ∑ x' : A → F2, f fun j => Sum.elim x' x₀ (ε j) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp ((Equiv.sumArrowEquivProdArrow A B F2).symm.trans (ε.symm.arrowCongr (.refl F2))) f).symm

end Complexity
