import BraidConjugacy.Loops.Invariance

/-!
# Round loops and the boundary

The boundary of a disc is the least of all loops in the disc, and its inverse is the greatest. So no loop crosses it,
and round loops are simple. The powers of the boundary occupy the two ends of the order. Winding a loop along the
boundary moves it past any other loop.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {x y z : F} {lo hi n : ℕ}

/-- The inverse of a round loop comes last among the loops that begin at its pegs. -/
theorem le_around_inv_of_dir (hx : x ∈ Fr lo n) (h : dir x ≤ 2 * hi) : x ≤ (around lo hi)⁻¹ := by
  induction hi generalizing x with
  | zero => rw [dir_eq_zero.1 (Nat.le_zero.1 h)]; exact one_le_loop _
  | succ k ih =>
    by_cases hk : k < lo
    · rw [(dir_eq_zero (x := x)).1 (by have := dir_of_mem_Fr hx; omega)]
      exact one_le_loop _
    have earlier := dir_of_mem_Fr (inv_mem (around_mem_Fr (le_refl lo) (le_refl k)))
    have last := (dir_of_inv_mul k (around lo k)⁻¹).2 (by omega)
    rw [around_succ (by omega), mul_inv_rev]
    by_contra! lt
    have same := dir_mono lt.le
    have cyc := cyc_mul_left (of k) (.inl ⟨lt_of_dir_lt (x := 1) (by rw [dir_one]; omega), lt⟩)
    have below : (around lo k)⁻¹ < of k := lt_of_dir_lt (show _ < 2 * k + 1 by omega)
    simp only [mul_one, mul_inv_cancel_left, cyc_def, below.not_gt, false_and, and_false, or_false, false_or] at cyc
    have le : _ ≤ 2 * k + 1 := dir_mono cyc.2.le
    have := dir_of_mul k x
    have := dir_of_mem_Fr hx
    exact cyc.1.not_ge (ih (mul_mem (of_mem_Fr (by omega) (by omega)) hx) (by omega))

theorem le_around_inv (hx : x ∈ Fr lo hi) : x ≤ (around lo hi)⁻¹ :=
  le_around_inv_of_dir hx (by have := dir_of_mem_Fr hx; omega)

/-- No point lies between `1` and the boundary. -/
theorem not_cyc_around (hx : x ∈ Fr lo hi) : ¬Cyc 1 x (around lo hi) := fun h => by
  have := cyc_mul_left (around lo hi)⁻¹ h
  have last := le_around_inv (mul_mem (inv_mem (around_mem_Fr le_rfl le_rfl)) hx)
  simp [cyc_def, (one_le_loop _).not_gt, last.not_gt] at this

theorem around_le (hx : x ∈ Fr lo hi) (h : x ≠ 1) : around lo hi ≤ x :=
  not_lt.1 fun lt => not_cyc_around hx (.inl ⟨(one_le_loop x).lt_of_ne h.symm, lt⟩)

/-- No loop inside a round loop crosses it. -/
theorem apart_around (hx : x ∈ Fr lo hi) : Apart (around lo hi) x := fun _ h =>
  have hu := mem_Fr_of_mem_crossings (around_mem_Fr le_rfl le_rfl) hx h
  Or.elim h (fun h => not_cyc_around hu h.1) fun h => not_cyc_around (mul_mem hu hx) h.1

theorem simple_around (lo hi : ℕ) : Simple (around lo hi) := apart_around (around_mem_Fr le_rfl le_rfl)

theorem simple_of (i : ℕ) : Simple (of i : F) := by simpa using simple_around i (i + 1)

theorem isLoop_around (h : lo < hi) (hn : hi ≤ n) : IsLoop n (around lo hi) :=
  ⟨around_mem_Fr (Nat.zero_le _) hn, around_ne_one h, simple_around lo hi⟩

theorem essential_around (h : lo < hi) (hn : hi ≤ n) (proper : hi - lo < n) : Essential n (around lo hi) := by
  have length : (around lo hi).norm ≠ (around 0 n).norm := by simpa [FreeGroup.norm] using proper.ne
  exact ⟨isLoop_around h hn, fun e => length (by rw [e]), fun e => length (by rw [e, norm_inv_eq])⟩

/-! ## Winding along the boundary -/

/-- `x` is a loop among the first `n` pegs, simple or not, that does not just run along the boundary. -/
structure Interior (n : ℕ) (x : F) : Prop where
  mem : x ∈ Fr 0 n
  ne_zpow (k : ℤ) : x ≠ around 0 n ^ k

theorem Interior.zpow_mul (h : Interior n x) (k : ℤ) : Interior n (around 0 n ^ k * x) :=
  ⟨mul_mem (zpow_mem (around_mem_Fr le_rfl le_rfl) k) h.mem, fun j e =>
    h.ne_zpow (-k + j) (by rw [zpow_add, ← e, zpow_neg, inv_mul_cancel_left])⟩

theorem Interior.inv (h : Interior n x) : Interior n x⁻¹ :=
  ⟨inv_mem h.mem, fun k e => h.ne_zpow (-k) (by rw [zpow_neg, ← e, inv_inv])⟩

theorem Interior.mul_zpow (h : Interior n x) (k : ℤ) : Interior n (x * around 0 n ^ k) := by
  simpa using (h.inv.zpow_mul (-k)).inv

theorem Interior.one_lt (h : Interior n x) : 1 < x := (one_le_loop x).lt_of_ne (by simpa using (h.ne_zpow 0).symm)

theorem Interior.pos (h : Interior n x) : 0 < n := by
  have := dir_of_mem_Fr h.mem
  have := dir_eq_zero.not.2 h.one_lt.ne'
  omega

theorem around_mul_lt (h : x < y) (hy : y < (around 0 n)⁻¹) : around 0 n * x < around 0 n * y :=
  lt_of_cyc_one (by simpa using cyc_mul_left (around 0 n) (.inr (.inl ⟨h, hy⟩)))

theorem Interior.lt_inv_pow (h : Interior n x) (k : ℕ) : x < (around 0 n ^ (k + 1))⁻¹ := by
  induction k generalizing x with
  | zero => simpa using (le_around_inv h.mem).lt_of_ne (by simpa using h.ne_zpow (-1))
  | succ k ih =>
    have next : Interior n (around 0 n * x) := by simpa using h.zpow_mul 1
    have above := (around_le next.mem next.one_lt.ne').lt_of_ne (by simpa only [zpow_one] using (next.ne_zpow 1).symm)
    rw [pow_succ _ (k + 1), mul_inv_rev]
    exact lt_of_cyc_one (by simpa using cyc_mul_left (around 0 n)⁻¹ (.inl ⟨above, ih next⟩))

theorem Interior.pow_lt (h : Interior n x) (k : ℕ) : around 0 n ^ k < x := by
  induction k generalizing x with
  | zero => simpa using h.one_lt
  | succ k ih =>
    have next : Interior n ((around 0 n)⁻¹ * x) := by simpa using h.zpow_mul (-1)
    simpa [pow_succ'] using around_mul_lt (n := n) (ih next) (by simpa using next.lt_inv_pow 0)

/-- The essential loops are the simple interior loops, because a higher power of the boundary crosses itself. -/
theorem essential_iff_interior : Essential n x ↔ Simple x ∧ Interior n x := by
  refine ⟨fun h => ⟨h.simple, h.mem, ?_⟩, fun ⟨simple, h⟩ =>
    ⟨⟨h.mem, h.one_lt.ne', simple⟩, by simpa using h.ne_zpow 1, by simpa using h.ne_zpow (-1)⟩⟩
  have pos : 0 < n := by
    have := dir_of_mem_Fr h.mem
    have := dir_eq_zero.not.2 h.ne_one
    omega
  have last : dir (around 0 n)⁻¹ = 2 * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := dir_of_mem_Fr (inv_mem (around_mem_Fr (le_refl 0) (le_refl k)))
    rw [around_succ k.zero_le, mul_inv_rev]
    exact (dir_of_inv_mul k _).2 (by omega)
  have first : dir (around 0 n) ≤ 1 := dir_mono (around_le (of_mem_Fr le_rfl pos) (of_ne_one 0))
  -- The powers of the boundary increase, so the lifts of a higher power interleave.
  have powers (k : ℕ) : around 0 n ^ k < around 0 n ^ (k + 1) ∧ dir (around 0 n ^ (k + 1)) ≤ 1 := by
    induction k with
    | zero => simpa using And.intro ((one_le_loop _).lt_of_ne (around_ne_one pos).symm) first
    | succ k ih =>
      refine ⟨by simpa only [← pow_succ'] using around_mul_lt (n := n) ih.1 (lt_of_dir_lt (by omega)), ?_⟩
      rwa [pow_succ', dir, toWord_mul_of_dir (by omega), headSide_append (toWord_eq_nil_iff.not.2 (around_ne_one pos))]
  have spiral (k : ℕ) : ¬Essential n (around 0 n ^ k) := fun h => by
    rcases k with _ | _ | k
    · exact h.ne_one (pow_zero _)
    · exact h.ne_boundary (pow_one _)
    · exact h.simple (around 0 n) <| by
        have mono : StrictMono fun k : ℕ => around 0 n ^ k := strictMono_nat_of_lt_succ fun k => (powers k).1
        refine .inl ⟨.inl ⟨?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
        exacts [by simpa using mono Nat.zero_lt_one, by simpa using mono (show 1 < k + 2 by omega),
          by simpa using mono (show 0 < k + 2 by omega), pow_succ' (around 0 n) _ ▸ (powers _).1]
  rintro (k | k) rfl
  · exact spiral k (by simpa using h)
  · exact spiral (k + 1) (by simpa using h.inv)

theorem Essential.interior (h : Essential n x) : Interior n x := (essential_iff_interior.1 h).2

/-- Enough turns along the boundary move `x` past `y`. Otherwise infinitely many lifts of `x` would cross `y`. -/
theorem Interior.exists_lt_inv_pow_mul (hx : Interior n x) (hy : Interior n y) :
    ∃ k : ℕ, y < (around 0 n ^ k)⁻¹ * x := by
  by_contra! le
  have distinct : Function.Injective fun k : ℕ => (around 0 n ^ (k + 1))⁻¹ := by
    refine Function.Injective.of_lt_imp_ne fun j k lt e => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have : around 0 n ^ (d + 1) = 1 := mul_left_cancel (a := around 0 n ^ (j + 1)) <| by
      rw [← pow_add, mul_one, inv_injective e]
      exact congrArg _ (by omega)
    exact hx.one_lt.not_gt (by simpa [this] using hx.lt_inv_pow d)
  refine Set.infinite_range_of_injective distinct (((finite_crossings_loops y x).insert (y * x⁻¹)).subset ?_)
  rintro _ ⟨k, rfl⟩
  rcases (le (k + 1)).eq_or_lt with e | lt
  · exact .inl (by simp [← e])
  · have pos := (hx.zpow_mul (Int.negSucc k)).one_lt
    rw [zpow_negSucc] at pos
    exact .inr (.inr ⟨.inl ⟨pos, lt⟩, .inl ⟨hy.one_lt, hy.lt_inv_pow k⟩⟩)

theorem Interior.lt_inv_mul (h : Interior n x) : x < (around 0 n)⁻¹ * x := by
  obtain ⟨k, lt⟩ := h.exists_lt_inv_pow_mul h
  by_contra! le
  induction k with
  | zero => simp at lt
  | succ k ih =>
    have top := (h.zpow_mul (Int.negSucc k)).lt_inv_pow 0
    rw [zpow_negSucc, zero_add, pow_one] at top
    exact ih (by simpa [pow_succ, mul_assoc] using around_mul_lt (le.trans_lt lt) top)

theorem Interior.lt_mul (h : Interior n x) : x < x * around 0 n := by
  have := cyc_mul_left x (.inl ⟨(one_le_loop _).lt_of_ne (around_ne_one h.pos).symm, by simpa using h.inv.pow_lt 1⟩ :
    Cyc 1 (around 0 n) x⁻¹)
  simp only [mul_one, mul_inv_cancel, cyc_def, (one_le_loop _).not_gt, and_false, false_and, false_or] at this
  exact this.2

/-- A full twist moves every interior loop in the same direction. -/
theorem Interior.lt_conj (h : Interior n x) : x < (around 0 n)⁻¹ * x * around 0 n :=
  h.lt_inv_mul.trans (by simpa using (h.zpow_mul (-1)).lt_mul)

/-- Its powers move every interior loop past every other. -/
theorem Interior.exists_lt_conj (hx : Interior n x) (hy : Interior n y) :
    ∃ k : ℕ, y < (around 0 n ^ k)⁻¹ * x * around 0 n ^ k := by
  have le {z : F} (hz : Interior n z) (j : ℕ) : z ≤ z * around 0 n ^ j := by
    induction j with
    | zero => simp
    | succ j ih => exact ih.trans (by simpa [pow_succ, mul_assoc] using (hz.mul_zpow j).lt_mul.le)
  obtain ⟨k, lt⟩ := hx.exists_lt_inv_pow_mul hy
  exact ⟨k, lt.trans_le (le (by simpa using hx.zpow_mul (-k)) k)⟩

end BraidConjugacy
