import Shared.Algebra.MvPolynomial.FiniteField

/-!
# Degree and finite differences

Over a prime field, a function has degree at most `d` exactly when any `d + 1` finite differences annihilate it. A function
is recovered from its differences by summing along the axes, and summing raises the degree by at most one.
-/

noncomputable section

open Finset MvPolynomial

variable {σ : Type*} {d : ℕ}

/-- The finite differences of `f` in the directions `hs`, taken one after another. -/
def iteratedDifference {V A : Type*} [Add V] [Sub A] : List V → (V → A) → V → A
  | [], f => f
  | h :: hs, f => iteratedDifference hs fun x => f (x + h) - f x

theorem iteratedDifference_eq_foldl {V A : Type*} [AddCommMonoid V] [AddCommGroup A] (hs : List V) (f : V → A) :
    iteratedDifference hs f = hs.foldl (fun g h => fwdDiff h g) f := by
  induction hs generalizing f with
  | nil => rfl
  | cons h hs ih => exact ih _

theorem HasDegreeLE.iteratedDifference {R : Type*} [CommRing R] {f : (σ → R) → R} (hf : HasDegreeLE f d)
    (hs : List (σ → R)) : HasDegreeLE (iteratedDifference hs f) (d - hs.length) := by
  induction hs generalizing f d with
  | nil => exact hf
  | cons h hs ih => exact (ih (hf.difference h)).mono (by simp only [List.length_cons]; omega)

theorem HasDegreeLE.iteratedDifference_eq_zero {R : Type*} [CommRing R] {f : (σ → R) → R} (hf : HasDegreeLE f d)
    {hs : List (σ → R)} (h : d < hs.length) : _root_.iteratedDifference hs f = 0 := by
  induction hs generalizing f d with
  | nil => simp at h
  | cons a hs ih =>
    obtain _ | ⟨b, hs⟩ := hs
    · obtain ⟨c, e⟩ := hasDegreeLEIn_zero_iff.1 (hf.mono (Nat.le_of_lt_succ h))
      exact funext fun x => by simp [_root_.iteratedDifference, e]
    · exact ih (hf.difference a) (by simp only [List.length_cons] at h ⊢; omega)

/-- Any function of one coordinate has degree below the size of the field. -/
theorem hasDegreeLE_comp_apply {F : Type*} [Field F] [Fintype F] (g : F → F) (i : σ) :
    HasDegreeLE (fun x : σ → F => g (x i)) (Fintype.card F - 1) :=
  ((hasDegreeLE_card fun y : Unit → F => g (y ())).comp_affine (g := fun (x : σ → F) _ => x i)
    fun _ => hasDegreeLE_apply i).mono (by simp)

variable {p : ℕ} [Fact p.Prime] {f : (σ → ZMod p) → ZMod p}

private theorem hasDegreeLE_sum_range_pow (i : σ) (k : ℕ) :
    HasDegreeLE (fun x : σ → ZMod p => ∑ t ∈ range (x i).val, (t : ZMod p) ^ k) (k + 1) := by
  induction k using Nat.strong_induction_on with | _ k ih
  obtain h | h := le_or_gt p (k + 1)
  · exact (hasDegreeLE_comp_apply (fun a : ZMod p => ∑ t ∈ range a.val, (t : ZMod p) ^ k) i).mono (by rw [ZMod.card]; omega)
  have hk : ((k + 1 : ℕ) : ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff _ p _).1 (Nat.not_dvd_of_pos_of_lt k.succ_pos h)
  have telescope (n : ℕ) :
      (n : ZMod p) ^ (k + 1) = ∑ j ∈ range (k + 1), (∑ t ∈ range n, (t : ZMod p) ^ j) * (k + 1).choose j := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ _ n, add_mul, sum_add_distrib, ← ih]
      rw [Nat.cast_succ, add_pow, sum_range_succ, add_comm]; simp
  refine ((((hasDegreeLE_apply i).pow (k + 1)).mono (mul_one _).le).sub (.sum (I := range k) fun j hj =>
    ((ih j (mem_range.1 hj)).mul_const ((k + 1).choose j)).mono (Nat.succ_le_succ (mem_range.1 hj).le))).mul_const
      ((k + 1 : ℕ) : ZMod p)⁻¹ |>.congr fun x => ?_
  have := telescope (x i).val
  rw [ZMod.natCast_zmod_val, sum_range_succ, Nat.choose_succ_self_right] at this
  rw [this, add_sub_cancel_left, mul_inv_cancel_right₀ hk]

variable [Fintype σ]

/-- Summing along an axis raises the degree by at most one. -/
theorem HasDegreeLE.sum_range_update [DecidableEq σ] (hf : HasDegreeLE f d) (i : σ) :
    HasDegreeLE (fun x : σ → ZMod p => ∑ t ∈ range (x i).val, f (Function.update x i t)) (d + 1) := by
  obtain ⟨q, hq, e⟩ := hf
  refine (HasDegreeLEIn.sum (I := q.support) fun s hs => (((hasDegreeLE_sum_range_pow i (s i)).mul
    (.prod (I := univ.erase i) fun j _ => (hasDegreeLE_apply j).pow (s j))).const_mul (q.coeff s)).mono ?_).congr fun x => ?_
  · have := (add_sum_erase univ s (mem_univ i)).trans_le ((sum_le_totalDegree hs).trans hq)
    simp only [mul_one]; omega
  · simp only [e, eval_eq', sum_mul, mul_sum]
    refine sum_comm.trans (sum_congr rfl fun t _ => sum_congr rfl fun s _ => congrArg _ ?_)
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)])

/-- It is enough to know the degrees of the differences along the axes. -/
theorem hasDegreeLE_succ_of_difference_single [DecidableEq σ]
    (h : ∀ i, HasDegreeLE (fun x => f (x + Pi.single i 1) - f x) d) : HasDegreeLE f (d + 1) := by
  have step (i) : HasDegreeLE (fun x => f x - f (Function.update x i 0)) (d + 1) :=
    ((h i).sum_range_update i).congr fun x => by
      have shift (t : ZMod p) : Function.update x i t + Pi.single i 1 = Function.update x i (t + 1) :=
        funext fun j => by by_cases e : j = i <;> simp [e]
      simpa only [shift, Nat.cast_succ, ZMod.natCast_zmod_val, Function.update_eq_self, Nat.cast_zero] using
        sum_range_sub (fun t : ℕ => f (Function.update x i t)) (x i).val
  suffices ∀ I : Finset σ, HasDegreeLE (fun x : σ → ZMod p => f fun j => if j ∈ I then x j else 0) (d + 1) by
    simpa using this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using HasDegreeLEIn.const _
  | insert i I hi ih =>
    refine (((step i).comp_affine (g := fun (x : σ → ZMod p) j => if j ∈ insert i I then x j else 0) fun j => ?_).add
      ih).congr fun x => ?_
    · by_cases e : j ∈ insert i I
      exacts [(hasDegreeLE_apply j).congr fun _ => (ite_eq_left e).symm, (HasDegreeLEIn.const 0).congr fun _ => (ite_eq_right e).symm]
    · rw [sub_add, sub_eq_self, sub_eq_zero]
      exact congrArg f (funext fun j => by by_cases e : j = i <;> simp [e, hi])

theorem hasDegreeLE_succ_iff : HasDegreeLE f (d + 1) ↔ ∀ h, HasDegreeLE (fun x => f (x + h) - f x) d := by
  classical exact ⟨HasDegreeLE.difference, fun h => hasDegreeLE_succ_of_difference_single fun _ => h _⟩

theorem hasDegreeLE_iff_iteratedDifference :
    HasDegreeLE f d ↔ ∀ hs : List (σ → ZMod p), hs.length = d + 1 → iteratedDifference hs f = 0 := by
  refine ⟨fun hf hs h => hf.iteratedDifference_eq_zero (by omega), fun H => ?_⟩
  induction d generalizing f with
  | zero => exact hasDegreeLEIn_zero_iff.2 ⟨f 0, fun x => by simpa [iteratedDifference, sub_eq_zero] using congrFun (H [x] rfl) 0⟩
  | succ d ih => exact hasDegreeLE_succ_iff.2 fun h => ih fun hs e => H (h :: hs) (congrArg Nat.succ e)
