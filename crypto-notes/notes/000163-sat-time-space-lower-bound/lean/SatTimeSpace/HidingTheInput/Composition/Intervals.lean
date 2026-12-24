import SatTimeSpace.HidingTheInput.Composition.Segments
/-!
# Intervals

Dividing a run into intervals of segments, and an interval into batches.
-/
namespace SatTimeSpace.Hiding

variable {α : Type} [Enc α] {c : ℚ} {W : Algorithm c}

theorem cut_le (S : ℕ) (C : Tree × Bool) : sz (cut S C).1 ≤ S := by
  unfold cut; split
  · assumption
  · exact Nat.zero_le _

/-- Consecutive segments lead from `C` to `D` if and only if 2^z correct intervals do. The last line
has the form to which complementation applies. -/
theorem boundaries_iff (M : Machine α) (x r : α → ℕ) (p : α × List ℕ) (X : ℕ → Bool)
    (k z : ℕ) (C D : Tree × Bool) (long : x p.1 ≤ z) (fits : sz C.1 ≤ M.size p.1) :
    letI S := M.size p.1
    (segment M x r p X)^[2 ^ (k + z)] C = D ↔ ∃ Y : BitArray, Y.logLength = rowDepth z (S + 4) ∧
      (((boundary S Y 0).1 = C ∧ (boundary S Y (2 ^ z)).1 = D) ∧
        ∀ i < 2 ^ z, Copies S Y i (X i)) ∧
      (Y.logLength = rowDepth z (S + 4) ∧ ∀ i < 2 ^ z, IntervalCorrect M x r k p Y i) := by
  have : 2 ^ x p.1 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) long
  have := Nat.two_pow_pos z
  rw [pow_add, Function.iterate_mul]
  unfold IntervalCorrect Copies
  constructor
  · intro leads
    let checkpoint (i : ℕ) := ((segment M x r p X)^[2 ^ k])^[i] C
    have fit (i) : sz (checkpoint i).1 ≤ M.size p.1 := by
      simpa only [Function.iterate_mul] using segments_fit M x r p X (2 ^ k * i) fits
    obtain ⟨Y, length, rows⟩ := BitArray.exists_rows (fun i => (checkpoint i, X i)) z
      (M.size p.1 + 4) (2 ^ z + 1) (by rw [Nat.pow_succ]; omega) fun i _ => by
        have := fit i
        have := sz_bool (checkpoint i).2
        have := sz_bool (X i)
        show sz (checkpoint i).1 + sz (checkpoint i).2 + 1 + sz (X i) + 1 ≤ _
        omega
    have rows : ∀ i < 2 ^ z + 1, boundary (M.size p.1) Y i = (checkpoint i, X i) := rows
    refine ⟨Y, length, ⟨⟨by rw [rows 0 (by omega)]; rfl, by rw [rows _ (by omega)]; exact leads⟩,
      fun i hi => ?_⟩, length, fun i hi => ?_⟩
    · rw [rows _ (by omega)]
      exact ⟨rfl, fit _⟩
    · rw [segment_congr M x r p (X' := X) fun j hj => by rw [rows j (by omega)],
        rows i (by omega), rows (i + 1) (by omega), cut, ite_eq_left (fit _)]
      exact (Function.iterate_succ_apply' _ i C).symm
  · intro ⟨Y, _, ⟨⟨first, last⟩, copies⟩, _, correct⟩
    rw [segment_congr M x r p (X' := X) fun j hj => (copies j (by omega)).1] at correct
    rw [← first, ← last]
    exact iterate_of_chain (r := fun i => (boundary (M.size p.1) Y i).1)
      (fun i hi => by rw [← correct i hi, cut, ite_eq_left (copies i hi).2]) _ le_rfl

/-- The segments lead to acceptance if and only if P_ℓ(X, Y) holds for some Y, as in (8.1). -/
theorem accepting_iff_intervals (M : Machine α) (x r : α → ℕ) (p : α) (h : List ℕ)
    (X : ℕ → Bool) (k : ℕ) :
    letI length := rowDepth (x p) (M.size p + 4)
    Accepting M p ((segment M x r (p, h) X)^[2 ^ (k + x p)] (M.start p, false)) ↔
      ∃ Y : BitArray, Y.logLength = length ∧
        (Ends M x p Y ∧ ∀ i < 2 ^ x p, Copies (M.size p) Y i (X i)) ∧
        (Y.logLength = length ∧ ∀ i < 2 ^ x p, IntervalCorrect M x r k (p, h) Y i) := by
  have divide := fun D =>
    boundaries_iff M x r (p, h) X k (x p) (M.start p, false) D le_rfl (M.start_le p)
  constructor
  · intro accepts
    obtain ⟨Y, length, ⟨⟨first, last⟩, copies⟩, intervals⟩ := (divide _).1 rfl
    exact ⟨Y, length, ⟨⟨first, (congrArg (Accepting M p) last).mpr accepts⟩, copies⟩, intervals⟩
  · intro ⟨Y, length, ⟨⟨first, accepts⟩, copies⟩, intervals⟩
    have last := (divide _).2 ⟨Y, length, ⟨⟨first, rfl⟩, copies⟩, intervals⟩
    exact (congrArg (Accepting M p) last).mpr accepts

/-- If the result of an interval can be verified, then the truth value of "the interval is correct"
can be computed. -/
theorem interval_singleValued (M : Machine α) {g : α → Tree} {x r k : α → ℕ} {n : α → ℚ}
    (verified : NTime
      (fun w : ((α × List ℕ) × BitArray × ℕ) × Tree × Bool => W.Correct (g w.1.1.1))
      (fun w =>
        letI row := boundary (M.size w.1.1.1) w.1.2.1
        (segment M x r w.1.1 fun j => (row j).2)^[2 ^ k w.1.1.1]
          (cut (M.size w.1.1.1) (row w.1.2.2).1) = w.2)
      (fun w => n w.1.1.1)) :
    SingleValued W (fun p : α × List ℕ => g p.1) (fun p => IntervalCorrect M x r (k p.1) p)
      (fun p => n p.1) := by
  have := M.size_small
  have short (p : α × List ℕ) t X C :
      sz ((segment M x r p X)^[t] (cut (M.size p.1) C)) ≤ M.size p.1 + 2 :=
    Nat.succ_le_succ (Nat.add_le_add (segments_fit M x r p X t (cut_le _ C)) (sz_bool _))
  have compare := fun (R : (α × List ℕ) × BitArray × ℕ → Tree × Bool → Prop) hR =>
    NTime.of_graph (ok := fun z : (α × List ℕ) × BitArray × ℕ => W.Correct (g z.1.1))
      (n := fun z => n z.1.1) (S := fun z => M.size z.1.1 + 2)
      (F := fun z => (segment M x r z.1 fun j => (boundary (M.size z.1.1) z.2.1 j).2)^[2 ^ k z.1.1]
        (cut (M.size z.1.1) (boundary (M.size z.1.1) z.2.1 z.2.2).1))
      (R := R) verified (by pt) (fun z => short z.1 _ _ _) hR
  exact ⟨
    compare (fun z D => D = (boundary (M.size z.1.1) z.2.1 (z.2.2 + 1)).1) (by unfold boundary; pt),
    compare (fun z D => ¬ D = (boundary (M.size z.1.1) z.2.1 (z.2.2 + 1)).1) (by unfold boundary; pt)⟩

/-! ## Rounding the exponents -/

theorem round_up {x : α → ℕ} (hx : Small x) {y : ℚ} (hy : 0 ≤ y) :
    ∃ y' : α → ℕ, Small y' ∧ (∀ p, (y' p : ℚ) ≤ y * x p + 1) ∧ ∀ p, y * x p ≤ (y' p : ℚ) :=
  ⟨fun p => ⌊y * x p⌋₊ + 1, by pt, fun p => by simpa using Nat.floor_le (by positivity),
    fun p => (Nat.lt_succ_floor _).le⟩

/-- **Batches of about 2^(y x) segments.** However the run is cut into 2^(x + z) pieces, a piece is
covered by 2^R batches, and its cost 2^(R + c y') is that of one batch or the paper's
2^((c - 1) (η + y) x - z), whichever is larger. -/
theorem exists_batches (hc : 1 ≤ c) {β η y : ℚ} (hβ : 0 ≤ β) (hy : 0 ≤ y)
    (fills : β * (η - 1) ≤ y) {M : Machine α} {x r z : α → ℕ} (hx : Small x) (hr : Small r)
    (hz : Small z) (block : ∀ p, (r p : ℚ) ≤ (η - 1) * x p)
    (time : (fun p => (M.clock p : ℚ)) ≼ fun p => c * ((x p : ℚ) + (r p + 5))) {n : α → ℚ}
    (oneBatch : ∀ p, c * y * x p ≤ n p) (allBatches : ∀ p, (c - 1) * (η + y) * x p - z p ≤ n p) :
    ∃ R y' : α → ℕ, Small R ∧ Small y' ∧ (∀ p, β * (r p : ℚ) ≤ (y' p : ℚ)) ∧
      (∀ p, M.clock p ≤ r p + (R p + y' p + z p + x p)) ∧
      (fun p => (R p : ℚ) + c * (y' p : ℚ)) ≼ n := by
  obtain ⟨K, time⟩ := time
  obtain ⟨y', hy', below, above⟩ := round_up hx hy
  have := M.clock_small
  obtain ⟨R, hR, rest⟩ : ∃ R : α → ℕ, Small R ∧ ∀ p, R p = M.clock p - (r p + y' p + z p + x p) :=
    ⟨fun p => M.clock p - (r p + y' p + z p + x p), by pt, fun _ => rfl⟩
  refine ⟨R, y', hR, hy', fun p => ?_, fun p => by have := rest p; omega,
    LogLe.of_rat K (6 * c) fun p => ?_⟩
  · linarith [above p, mul_le_mul_of_nonneg_left (block p) hβ,
      mul_le_mul_of_nonneg_right fills (Nat.cast_nonneg (x p))]
  have slack : (0 : ℚ) ≤ K * lg p := by positivity
  obtain one | many : R p = 0 ∨ R p + r p + y' p + z p + x p = M.clock p := by
    have := rest p; omega
  · rw [one, Nat.cast_zero]
    linarith [oneBatch p, mul_le_mul_of_nonneg_left (below p) (zero_le_one.trans hc)]
  · have many : (R p + r p + y' p + z p + x p : ℚ) = M.clock p := by exact_mod_cast many
    linarith [allBatches p, time p, mul_le_mul_of_nonneg_left (below p) (sub_nonneg.2 hc),
      mul_le_mul_of_nonneg_left (block p) (sub_nonneg.2 hc)]

end SatTimeSpace.Hiding
