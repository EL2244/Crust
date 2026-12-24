import ShiftConjugacy.Periods
/-!
# How to exhibit least periods

A closed path that uses one of its edges only once does not repeat a shorter one. This gives the periods in
Corollary 1.3, and a finite check that gives all the long periods of a particular graph.
-/
namespace ShiftConjugacy
variable {ι : Type} {A : Matrix ι ι ℕ} {k : ℕ} {o : ι}

/-- A closed path of `k` edges that never repeats its first edge gives a point of least period `k`. -/
theorem exists_leastPeriod_of_cycle (pos : 0 < k) (p : ℕ → Edge ι) (valid : ∀ i < k, (p i).num < A (p i).src (p i).tgt)
    (path : ∀ i, i + 1 < k → (p i).tgt = (p (i + 1)).src) (closed : (p (k - 1)).tgt = (p 0).src)
    (once : ∀ i, 0 < i → i < k → p i ≠ p 0) : ∃ x ∈ edgeShift A, leastPeriod x = k := by
  refine ⟨fun i => p (i % k).toNat, fun i => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i (b := k) (by omega))
    have := Int.emod_lt_of_pos i (b := k) (by omega)
    dsimp only
    rw [← Int.emod_add_emod, hr]
    refine ⟨valid r (by omega), ?_⟩
    obtain rfl | ne := eq_or_ne k (r + 1)
    · simpa using closed
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact path r (by omega)
  · have divides : leastPeriod (fun i => p (i % k).toNat) ∣ k := Periods.periodic_natCast_iff.1 fun i => by simp
    have period := Periods.periodic_leastPeriod (fun i => p (i % k).toNat) 0
    generalize leastPeriod _ = j at divides period
    refine (Nat.le_of_dvd pos divides).eq_of_not_lt fun lt => once j (Nat.pos_of_dvd_of_pos divides pos) lt ?_
    simpa [Int.emod_eq_of_lt (Int.natCast_nonneg j) (Int.ofNat_lt.2 lt)] using period

/-- **A loop and a cycle of length 2 at the same vertex give every least period from 2 on**: go once around the cycle
and then around the loop. The three edges have the numbers `a`, `b` and `c`. -/
theorem all_periods_of_loop {w : ι} {a b c : ℕ} (loop : a < A o o) (out : b < A o w) (back : c < A w o)
    (distinct : w ≠ o ∨ a ≠ b ∧ c ≠ b) (k : ℕ) (hk : 2 ≤ k) : ∃ x ∈ edgeShift A, leastPeriod x = k := by
  apply exists_leastPeriod_of_cycle (by omega)
    (fun i => if i = 0 then ⟨o, w, b⟩ else if i = 1 then ⟨w, o, c⟩ else ⟨o, o, a⟩) <;> grind

/-! ## First returns to a vertex -/

variable [Fintype ι] [DecidableEq ι]

/-- Some path of `k + 1` edges leads from `v` to `o` without passing through `o`. -/
def firstArrival (A : Matrix ι ι ℕ) (o : ι) : ℕ → ι → Bool
  | 0, v => 0 < A v o
  | k + 1, v => ∃ w, 0 < A v w ∧ w ≠ o ∧ firstArrival A o k w

theorem exists_path_of_firstArrival {v : ι} (h : firstArrival A o k v) :
    ∃ p : ℕ → ι, p 0 = v ∧ p (k + 1) = o ∧ (∀ i ≤ k, 0 < A (p i) (p (i + 1))) ∧ ∀ i < k, p (i + 1) ≠ o := by
  induction k generalizing v with
  | zero => exact ⟨fun i => if i = 0 then v else o, by simpa [firstArrival] using h⟩
  | succ k ih =>
    obtain ⟨w, edge, ne, h⟩ := of_decide_eq_true h
    obtain ⟨p, rfl, last, edges, avoids⟩ := ih h
    exact ⟨fun | 0 => v | i + 1 => p i, rfl, last, fun | 0, _ => edge | i + 1, _ => edges i (by omega),
      fun | 0, _ => ne | i + 1, _ => avoids i (by omega)⟩

/-- The length of a first return is a least period. -/
theorem exists_leastPeriod_of_firstArrival (h : firstArrival A o k o) :
    ∃ x ∈ edgeShift A, leastPeriod x = k + 1 := by
  obtain ⟨p, first, last, edges, avoids⟩ := exists_path_of_firstArrival h
  exact exists_leastPeriod_of_cycle k.succ_pos (fun i => ⟨p i, p (i + 1), 0⟩) (fun i _ => edges i (by omega))
    (fun _ _ => rfl) (last.trans first.symm)
    fun | i + 1, _, _, e => avoids i (by omega) ((congrArg Edge.src e).trans first)

/-- Once every vertex that can arrive in some time can also arrive one step later, this stays so. -/
theorem firstArrival_mono {n : ℕ} (later : ∀ v, firstArrival A o n v → firstArrival A o (n + 1) v) (hk : n ≤ k) {v : ι}
    (h : firstArrival A o n v) : firstArrival A o k v := by
  have always : ∀ k, n ≤ k → ∀ v, firstArrival A o k v → firstArrival A o (k + 1) v :=
    Nat.le_induction later fun k _ ih v h =>
      let ⟨w, edge, ne, h⟩ := of_decide_eq_true h; decide_eq_true ⟨w, edge, ne, ih w h⟩
  exact Nat.le_induction (P := fun k _ => firstArrival A o k v) h (fun k hk => always k hk v) k hk

/-- So a finite check shows that there are orbits of every length greater than `n`. -/
theorem orbitCount_pos_of_check (o : ι) (n : ℕ) (returns : firstArrival A o n o)
    (later : ∀ v, firstArrival A o n v → firstArrival A o (n + 1) v) (k : ℕ) (hk : n < k) : 0 < orbitCount A k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  rw [orbitCount_pos A k.succ_pos]
  exact exists_leastPeriod_of_firstArrival (firstArrival_mono later (by omega) returns)

end ShiftConjugacy
