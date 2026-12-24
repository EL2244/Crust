import AndGates.Monomial.Windows

/-!
# Prime length (Section 3.5)

For prime `n` and `k ≥ 2 √(n (r - 1))`, no two disjoint windows are tied, since both lie in one progression of `k` terms.
So a run of zeros can be put on any window that is not yet killed. Two such runs, chosen greedily, advance the search by
`k - r + 1` windows.
-/

namespace AndGates.Monomial

open Module

variable {L : Type} [Field L] {n k r : ℕ} {C : Submodule L (ℤ → L)} {S : Submodule L (Fin r → L)}

/-! ## Step 1: two disjoint windows are independent -/

/-- **Lemma 3.6** as the paper states it. If `t` is coprime to `n`, then any values can be prescribed at the residues `j`
for which `t j` lies in a given interval of `k` residues. -/
theorem IsGabidulin.independent (hC : IsGabidulin n k C) {t : ℤ} (coprime : IsCoprime t n) (c : ℤ) (y : ℤ → L) :
    ∃ w ∈ C, ∀ j i : ℤ, c ≤ i → i < c + k → (n : ℤ) ∣ t * j - i → w j = y (j % n) := by
  obtain ⟨s, u, bezout⟩ := coprime
  obtain ⟨w, mem, values⟩ := hC.prescribe s ⟨t, u, by rwa [mul_comm]⟩ (s * c) fun j => y (j % n)
  refine ⟨w, mem, fun j i le lt ⟨v, hv⟩ => ?_⟩
  obtain ⟨d, rfl⟩ := Int.le.dest le
  have congruent : (n : ℤ) ∣ j - (s * c + s * d) := ⟨s * v + u * j, by linear_combination s * hv - j * bezout⟩
  rw [hC.periodic w mem _ _ congruent, values d (by omega),
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd congruent)]

/-- No window that is disjoint from `W_0` is tied to it: zeros there allow any values on `W_0`. -/
def Untied (n r : ℕ) (C : Submodule L (ℤ → L)) : Prop :=
  ∀ j : ℤ, r ≤ j → j + r ≤ n → ∀ y, ∃ w ∈ C, head r w = y ∧ ZeroOn w j (j + r)

/-- By Dirichlet's approximation theorem for `j / n`, one of `j, 2 j, …, T j` is within `E` of a multiple of `n`. -/
private theorem exists_small_multiple {T E : ℕ} (hE : E < n) (many : n < (T + 1) * (E + 1)) (j : ℤ) :
    ∃ (t : ℕ) (e : ℤ), 0 < t ∧ t ≤ T ∧ e.natAbs ≤ E ∧ (n : ℤ) ∣ t * j - e := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨t, low, high, near⟩ := Real.exists_nat_abs_mul_sub_round_le (j / n) (show 0 < T by nlinarith)
  generalize round (t * (j / n : ℝ)) = v at near
  refine ⟨t, t * j - n * v, low, high, Nat.le_of_lt_succ ?_, by simp⟩
  rw [← mul_div_assoc, div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_div_iff₀ pos (by positivity)] at near
  rify at many ⊢
  nlinarith

private theorem four_mul_lt {q : ℕ} (pos : 0 < q) (proper : k < n) (wide : 4 * n * q ≤ k ^ 2) : 4 * q < k := by
  by_contra! le
  have := Nat.mul_lt_mul_of_lt_of_le proper le (by omega)
  linarith

theorem IsGabidulin.untied (hC : IsGabidulin n k C) (prime : n.Prime) (hr : 2 ≤ r) (proper : k < n)
    (wide : 4 * n * (r - 1) ≤ k ^ 2) : Untied n r C := by
  intro j low high y
  have pos : 0 < r - 1 := by omega
  have := four_mul_lt pos proper wide
  -- Multiplication by `t` stretches a window to a length of at most `k / 2`, and brings `j` within `k / 2` of 0.
  obtain ⟨t, e, ht, small, near, dvd⟩ :=
    exists_small_multiple (n := n) (T := k / (2 * (r - 1))) (E := (k - 1) / 2) (by omega) (j := j) <| by
      have := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_mul_div_succ k (show 0 < 2 * (r - 1) by omega))
        (show k ≤ 2 * ((k - 1) / 2 + 1) by omega) (by omega)
      exact Nat.lt_of_mul_lt_mul_left (a := 4 * (r - 1)) (by linarith)
  have stretch (l : ℕ) (hl : l < r) : 2 * (t * l) ≤ k :=
    calc _ ≤ 2 * (t * (r - 1)) := by gcongr; omega
      _ ≤ k := by rw [mul_left_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 small
  have coprime : Nat.Coprime t n := (prime.coprime_iff_not_dvd.2
    (Nat.not_dvd_of_pos_of_lt ht ((small.trans (Nat.div_le_self ..)).trans_lt proper))).symm
  obtain ⟨w, mem, values⟩ := hC.independent (Nat.isCoprime_iff_coprime.2 coprime) (min e 0)
    fun i => if h : i.toNat < r then y ⟨i.toNat, h⟩ else 0
  refine ⟨w, mem, funext fun l => ?_, fun i le lt => ?_⟩
  · have := stretch l l.2
    rw [head_apply, values l.val (t * l.val : ℕ) (by omega) (by omega) (by simp), Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  · obtain ⟨l, rfl⟩ := Int.le.dest le
    have := stretch l (by omega)
    rw [values _ (e + (t * l : ℕ)) (by omega) (by omega) (by convert dvd using 1; push_cast; ring),
      Int.emod_eq_of_lt (by omega) (by omega), dite_eq_right (by omega)]

/-! ## Step 2: the choice of the vectors -/

/-- While there is room, a new vector can be chosen to kill any given window. -/
theorem Untied.exists_new (untied : Untied n r C) (room : finrank L S < r) (j : ℤ) (low : r ≤ j) (high : j + r ≤ n) :
    ∃ w ∈ C, head r w ∉ S ∧ ZeroOn w j (j + r) := by
  obtain ⟨y, new⟩ := exists_notMem_of_finrank_lt room
  obtain ⟨w, mem, rfl, zeros⟩ := untied j low high y
  exact ⟨w, mem, new, zeros⟩

/-- Two more vectors kill all the windows inside the next `k` indices. -/
theorem Covers.advance {m b : ℤ} (h : Covers n k r C S m) (hC : IsGabidulin n k C) (untied : Untied n r C)
    (room : finrank L S + 2 ≤ r) (low : r ≤ m) (short : b ≤ m + k) (high : b ≤ n) :
    ∃ S', Covers n k r C S' (b + 1 - r) ∧ finrank L S' ≤ finrank L S + 2 := by
  by_cases none : b < m + r
  · exact ⟨S, h.mono, by omega⟩
  -- The first vector has as long a run of zeros as a new vector can have.
  let Run (p : ℤ) : Prop := ∃ w ∈ C, head r w ∉ S ∧ ZeroOn w m p
  by_cases whole : Run b
  · obtain ⟨w, mem, new, zeros⟩ := whole
    exact ⟨_, h.step mem new zeros, (finrank_sup_span_le ..).trans (by omega)⟩
  obtain ⟨p, _, _, ⟨w, mem, new, zeros⟩, longest⟩ :=
    exists_boundary Run (not_lt.1 none) (untied.exists_new (by omega) m low (by omega)) whole
  have dim := finrank_sup_span_le S (head r w)
  -- The second vector `y` kills the next window. We lengthen its run by subtracting a vector `u` that has one more zero
  -- than `w`, and is therefore not new.
  obtain ⟨y, hy, newer, window⟩ := untied.exists_new (dim.trans_lt (by omega)) (p + 1 - r) (by omega) (by omega)
  obtain ⟨u, hu, values⟩ := hC.consecutive m fun j => if j ≤ p then 0 else y j
  have old : head r u ∈ S := by_contra fun new =>
    longest ⟨u, hu, new, fun j le _ => (values j le (by omega)).trans (ite_eq_left (by omega))⟩
  refine ⟨_, (h.step mem new zeros).step (C.sub_mem hy hu) (fun h => newer ?_) fun j le _ => ?_,
    (finrank_sup_span_le ..).trans (by omega)⟩
  · simpa using Submodule.add_mem _ h (Submodule.mem_sup_left old)
  · rw [Pi.sub_apply, values j (by omega) (by omega)]
    split_ifs
    exacts [by rw [window j le (by omega), sub_zero], sub_self _]

/-- The core of **Theorem 3.3(iii)**. -/
theorem IsGabidulin.isolable_of_prime (hC : IsGabidulin n k C) (prime : n.Prime) (hr : 2 ≤ r) (proper : k < n)
    (long : r ^ 2 + 2 * n ≤ r * k) (wide : 4 * n * (r - 1) ≤ k ^ 2) : Isolable n r C := by
  have untied := hC.untied prime hr proper wide
  have := four_mul_lt (by omega) proper wide
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show r ≤ k by omega)
  have pairs (s : ℕ) (pos : 1 ≤ s) (room : 2 * s ≤ r) :
      ∃ S, Covers n k r C S (min (s * (b + 1) : ℕ) (n + 1 - r)) ∧ finrank L S ≤ 2 * s := by
    induction s, pos using Nat.le_induction with
    | base => exact (Covers.start hC hr (by omega)).imp fun S h => ⟨h.1.mono, h.2.1⟩
    | succ s pos ih =>
      replace ih := ih (by omega)
      obtain ⟨S, covers, dim⟩ := ih
      have := Nat.le_mul_of_pos_left (b + 1) pos
      have next := covers.advance (b := min ((s * (b + 1) : ℕ) + k) n) hC untied
        (by omega) (by omega) (by omega) (by omega)
      rw [Nat.succ_mul]
      exact next.imp fun _ h => ⟨h.1.mono, by omega⟩
  have enough : n < r / 2 * (b + 1) + (b + 1) := by
    have := Nat.mul_le_mul_right (b + 1) (show r ≤ 2 * (r / 2) + 1 by omega)
    rw [hb] at long
    linarith
  obtain ⟨S, covers, -⟩ := pairs (r / 2) (by omega) (by omega)
  exact covers.isolable hC (by omega) (by omega)

end AndGates.Monomial
