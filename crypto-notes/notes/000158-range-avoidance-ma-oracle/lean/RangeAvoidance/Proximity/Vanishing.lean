import RangeAvoidance.Proximity.Definitions

/-!
# Vanishing polynomials

The vanishing polynomial number `t` is additive and has degree `2 ^ t`. Its value at a point forgets the first `t`
coordinates and determines the others.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

variable {F : Type} [Field F] {h n : ℕ} {b : ℕ → F}

@[simp] theorem eval_vanishing_zero (x : F) : (vanishing b 0).eval x = x := eval_X

theorem eval_vanishing_succ (t : ℕ) (x : F) :
    (vanishing b (t + 1)).eval x = (vanishing b t).eval x * ((vanishing b t).eval x + (vanishing b t).eval (b t)) := by
  rw [vanishing, eval_mul, eval_add, eval_C]

/-- A later vanishing polynomial is a polynomial in an earlier one. -/
theorem exists_vanishing_eq_comp (b : ℕ → F) (i k : ℕ) :
    ∃ q : F[X], q.natDegree ≤ 2 ^ k ∧ vanishing b (i + k) = q.comp (vanishing b i) := by
  induction k with
  | zero => exact ⟨X, natDegree_X_le, X_comp.symm⟩
  | succ k ih =>
    obtain ⟨q, deg, eq⟩ := ih
    refine ⟨q * (q + C ((vanishing b (i + k)).eval (b (i + k)))), natDegree_mul_le.trans ?_, ?_⟩
    · rw [natDegree_add_C]; omega
    · rw [mul_comp, add_comp, C_comp, ← eq]; rfl

theorem natDegree_vanishing_le (b : ℕ → F) (t : ℕ) : (vanishing b t).natDegree ≤ 2 ^ t := by
  obtain ⟨q, deg, eq⟩ := exists_vanishing_eq_comp b 0 t
  rw [Nat.zero_add] at eq
  rwa [eq, vanishing, comp_X]

@[simp] theorem eval_zero_vanishing (t : ℕ) : (vanishing b t).eval 0 = 0 := by
  induction t with
  | zero => exact eval_X
  | succ t ih => rw [eval_vanishing_succ, ih, zero_mul]

variable [Algebra F2 F]

@[simp] theorem point_zero : point b (0 : Str n) = 0 := by simp [point]

theorem point_single (k : Fin n) : point b (Pi.single k 1) = b k := by simp [point, Pi.single_apply]

theorem point_add (x y : Str n) : point b (x + y) = point b x + point b y := (Fintype.linearCombination F2 _).map_add x y

theorem Independent.injective (hb : Independent b n) : Function.Injective (point b : Str n → F) :=
  hb.fintypeLinearCombination_injective

theorem eval_vanishing_add (t : ℕ) (x y : F) :
    (vanishing b t).eval (x + y) = (vanishing b t).eval x + (vanishing b t).eval y := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [eval_vanishing_succ, ih]
    linear_combination CharTwo.add_self_eq_zero ((vanishing b t).eval x * (vanishing b t).eval y)

theorem eval_vanishing_basis {k t : ℕ} (lt : k < t) : (vanishing b t).eval (b k) = 0 := by
  induction lt with
  | refl => rw [eval_vanishing_succ, CharTwo.add_self_eq_zero, mul_zero]
  | step _ ih => rw [eval_vanishing_succ, ih, zero_mul]

/-- The value does not depend on the first `t` coordinates. -/
theorem eval_vanishing_congr {t : ℕ} {x y : Str n} (same : ∀ k : Fin n, t ≤ k.val → x k = y k) :
    (vanishing b t).eval (point b x) = (vanishing b t).eval (point b y) := by
  let Z : F →ₗ[F2] F := F2.linearMap (.mk' (fun x => (vanishing b t).eval x) (eval_vanishing_add t))
  change Z (∑ k, _) = Z (∑ k, _)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases le_or_gt t k.val with le | lt
  · rw [same k le]
  · rw [Z.map_smul, Z.map_smul, show Z (b k) = 0 from eval_vanishing_basis lt, smul_zero, smul_zero]

/-- Every root lies in the span of `b 0, …, b (t - 1)`. -/
theorem exists_point_of_root {t : ℕ} (le : t ≤ n) {z : F} (root : (vanishing b t).eval z = 0) :
    ∃ x : Str n, point b x = z ∧ ∀ k : Fin n, t ≤ k.val → x k = 0 := by
  induction t generalizing z with
  | zero => exact ⟨0, by rw [point_zero, ← root, eval_vanishing_zero], fun _ _ => rfl⟩
  | succ t ih =>
    rw [eval_vanishing_succ, ← eval_vanishing_add] at root
    rcases mul_eq_zero.1 root with root | root <;> obtain ⟨x, eq, low⟩ := ih (by omega) root
    · exact ⟨x, eq, fun k hk => low k (by omega)⟩
    · refine ⟨x + Pi.single ⟨t, le⟩ 1, ?_, fun k hk => ?_⟩
      · rw [point_add, point_single, eq, CharTwo.add_cancel_right]
      · rw [Pi.add_apply, low k (by omega), Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; omega)), add_zero]

/-- The value determines the coordinates from `t` on. -/
theorem Independent.eq_of_vanishing (hb : Independent b n) {t : ℕ} {x y : Str n}
    (eq : (vanishing b t).eval (point b x) = (vanishing b t).eval (point b y)) (k : Fin n) (le : t ≤ k.val) : x k = y k := by
  obtain ⟨z, hz, low⟩ := exists_point_of_root (b := b) (le.trans k.2.le) (z := point b (x + y))
    (by rw [point_add, eval_vanishing_add, eq, CharTwo.add_self_eq_zero])
  exact CharTwo.add_eq_zero.1 ((congrFun (hb.injective hz) k).symm.trans (low k le))

theorem Independent.vanishing_ne_zero (hb : Independent b n) {t : ℕ} (lt : t < n) : (vanishing b t).eval (b t) ≠ 0 :=
  fun zero => by
    simpa using hb.eq_of_vanishing (t := t) (x := Pi.single ⟨t, lt⟩ 1) (y := 0)
      (by rw [point_single, point_zero, eval_zero_vanishing]; exact zero) ⟨t, lt⟩ le_rfl

/-! ## The extension of a table -/

theorem card_str (n : ℕ) : Fintype.card (Str n) = 2 ^ n := by simp

theorem Independent.injOn_coset (hb : Independent b (h + 3)) (s : Str 3) :
    Set.InjOn (fun a : Str h => point b (Fin.append a s)) (Finset.univ : Finset (Str h)) := fun _ _ _ _ eq =>
  funext fun t => by simpa using congrFun (hb.injective eq) (Fin.castAdd 3 t)

theorem natDegree_extension_lt (b : ℕ → F) (s : Str 3) (T : Str h → F) : (extension b s T).natDegree < 2 ^ h :=
  (Lagrange.natDegree_interpolate_le T).trans_lt
    (by rw [Finset.card_univ, card_str]; exact Nat.sub_lt (Nat.two_pow_pos h) one_pos)

theorem eval_extension (hb : Independent b (h + 3)) (s : Str 3) (T : Str h → F) (a : Str h) :
    (extension b s T).eval (point b (Fin.append a s)) = T a :=
  Lagrange.eval_interpolate_at_node T (hb.injOn_coset s) (Finset.mem_univ a)

/-- A polynomial of degree less than `2 ^ h` is the extension of its values on any one coset. -/
theorem extension_eval (hb : Independent b (h + 3)) (s : Str 3) {p : F[X]} (deg : p.natDegree < 2 ^ h) :
    extension b s (fun a : Str h => p.eval (point b (Fin.append a s))) = p :=
  (Lagrange.eq_interpolate (hb.injOn_coset s)
    (mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt (by rwa [Finset.card_univ, card_str])))).symm

end RangeAvoidance
