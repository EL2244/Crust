import SatTimeSpace.Background.Nondeterminism
import SatTimeSpace.SpeedupAndBatches.ThreeProperties
/-!
# Lists and intervals

Dividing many computations into lists, and one computation into intervals. Also the rounding of the
exponents.
-/
namespace SatTimeSpace.Lists

/-! ## Exponents -/

theorem le_mul {α : Type} [Enc α] {c : ℚ} (hc : 1 ≤ c) (y : α → ℕ) :
    (fun p => (y p : ℚ)) ≼ fun p => c * (y p : ℚ) :=
  LogLe.of_le fun _ => le_mul_of_one_le_left (Nat.cast_nonneg _) hc

theorem mul_rowDepth {γ : ℚ} (hγ : 0 ≤ γ) (j S : ℕ) : γ * (j : ℚ) ≤ γ * (rowDepth j S : ℚ) :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_rowDepth j S)) hγ

theorem _root_.SatTimeSpace.SingleValued.mono {c : ℚ} {W : Algorithm c} {β : Type} [Enc β]
    {g : β → Tree} {Q : β → BitArray → ℕ → Prop} {n m : β → ℚ} (h : SingleValued W g Q n)
    (hm : n ≼ m) : SingleValued W g Q m :=
  have h' := hm.comp (φ := fun z : β × BitArray × ℕ => z.1) (by pt)
  ⟨h.1.mono h', h.2.mono h'⟩

/-- Formulas that are polynomial in the input length are polynomial in the time. -/
theorem range_le {α : Type} [Enc α] {c : ℚ} (hc : 1 ≤ c) {x y N : ℕ} (hx : x ≤ y)
    (hN : c * (y : ℚ) ≤ N) (z : α × BitArray) (K : ℕ) : K * (x + lg z.1) ≤ K * (N + lg z) := by
  have : y ≤ N := by exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg y) hc).trans hN
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hx.trans this) (lg_le_pair_left z.1 z.2))

/-- In a list of 2^y ≥ 2^(β a) results, each is checked in time at most 2^(γ y). -/
theorem list_time {α : Type} [Enc α] {ν γ β : ℚ} {a y : α → ℕ} (hγ : 0 ≤ γ) (hβ : ν ≤ γ * β)
    (long : (fun p => β * (a p : ℚ)) ≼ fun p => (y p : ℚ)) :
    (fun p => ν * (a p : ℚ)) ≼ fun p => γ * (y p : ℚ) :=
  (LogLe.of_le fun p => by rw [← mul_assoc]; gcongr ?_ * _).trans (LogLe.smul hγ long)

/-! ## Lists -/

/-- A machine that can guess and verify a result can also certify that a claimed result is
incorrect. Case `i` claims that the computation with the input `u p A i` has the result `v p A i`. -/
theorem result_singleValued {c ν : ℚ} {W : Algorithm c} (speedup : Speedup W ν) {α β σ : Type}
    [Enc α] [Enc β] [Data β] [Enc σ] [Data σ] {g : β → Tree} {a S : β → ℕ} {start : β → σ}
    {step : β → σ → σ} (hg : PolyTime g) (ha : Small a) (hS : Small S) (hstart : PolyTime start)
    (hstep : PolyTime2 step) (space : ∀ p, ∀ j ≤ 2 ^ a p, sz ((step p)^[j] (start p)) ≤ S p)
    {g' : α → Tree} {a' : α → ℕ} {n : α → ℚ} (u : α → BitArray → ℕ → β)
    (v : α → BitArray → ℕ → σ) (hu : PolyTime3 u) (hv : PolyTime3 v)
    (sameAlgorithm : ∀ p A i, g (u p A i) = g' p) (sameTime : ∀ p A i, a (u p A i) = a' p)
    (time : (fun p => ν * (a' p : ℚ)) ≼ n) :
    SingleValued W g' (fun p A i =>
      (step (u p A i))^[2 ^ a (u p A i)] (start (u p A i)) = v p A i) n := by
  have right := speedup β σ g a S start step hg ha hS hstart hstep space
  have wrong := NTime.of_graph (ok := fun z : β × σ => W.Correct (g z.1))
    (n := fun z => ν * (a z.1 : ℚ)) (F := fun z => (step z.1)^[2 ^ a z.1] (start z.1))
    (S := fun z => S z.1) (R := fun z y => ¬ y = z.2)
    (right.comp (φ := fun w : (β × σ) × σ => (w.1.1, w.2)) (by pt))
    (by pt) (fun z => space z.1 _ le_rfl) (by pt)
  have claim : PolyTime fun z : α × BitArray × ℕ => (u z.1 z.2.1 z.2.2, v z.1 z.2.1 z.2.2) :=
    PolyTime.pair hu hv
  have time : (fun z : α × BitArray × ℕ => ν * (a (u z.1 z.2.1 z.2.2) : ℚ)) ≼ fun z => n z.1 := by
    simpa only [sameTime] using time.comp (φ := fun z : α × BitArray × ℕ => z.1) (by pt)
  have proviso (z : α × BitArray × ℕ) j (correct : W.Correct (g' z.1) j) :
      W.Correct (g (u z.1 z.2.1 z.2.2)) j := by rwa [sameAlgorithm]
  exact ⟨((right.comp claim).mono time).weaken proviso, ((wrong.comp claim).mono time).weaken proviso⟩

/-- List number `k` of the `H` results has been copied into `A`, as at most 2^y rows of size `Z`, and
all these rows are `Correct`. -/
def ListCorrect {τ : Type} [Enc τ] [Data τ] (Correct : τ → Prop) (inst : ℕ → τ) (y Z H k : ℕ)
    (A : BitArray) : Prop :=
  (∀ i < min (2 ^ y) (H - 2 ^ y * k),
    sz (inst (2 ^ y * k + i)) ≤ Z ∧ A.row Z i = inst (2 ^ y * k + i)) ∧
  A.logLength = rowDepth y Z ∧ ∀ i < min (2 ^ y) (H - 2 ^ y * k), Correct (A.row Z i)

/-- All results are correct if and only if each of 2^R lists is. -/
theorem lists_iff {τ : Type} [Enc τ] [Data τ] (Correct : τ → Prop) (inst : ℕ → τ) {R y Z H : ℕ}
    (few : H ≤ 2 ^ (R + y)) :
    (∀ j < H, sz (inst j) ≤ Z ∧ Correct (inst j)) ↔ ∀ k < 2 ^ R,
      ∃ A : BitArray, A.logLength = rowDepth y Z ∧ ListCorrect Correct inst y Z H k A := by
  have positive := Nat.two_pow_pos y
  constructor
  · intro all k _
    obtain ⟨A, length, rows⟩ := BitArray.exists_rows (fun i => inst (2 ^ y * k + i)) y Z
      (min (2 ^ y) (H - 2 ^ y * k)) (by omega) fun i hi => (all _ (by omega)).1
    refine ⟨A, length, fun i hi => ⟨(all _ (by omega)).1, rows i hi⟩, length, fun i hi => ?_⟩
    rw [rows i hi]
    exact (all _ (by omega)).2
  · intro lists j hj
    obtain ⟨A, -, copied, -, correct⟩ :=
      lists (j / 2 ^ y) ((Nat.div_lt_iff_lt_mul positive).2 (Nat.pow_add .. ▸ hj.trans_le few))
    have place := Nat.div_add_mod j (2 ^ y)
    have inside : j % 2 ^ y < min (2 ^ y) (H - 2 ^ y * (j / 2 ^ y)) :=
      lt_min (Nat.mod_lt j positive) (Nat.lt_sub_iff_add_lt'.2 (place.trans_lt hj))
    obtain ⟨short, row⟩ := copied _ inside
    rw [place] at short row
    exact ⟨short, row ▸ correct _ inside⟩

/-! ## Intervals -/

variable {σ : Type} [Enc σ]

/-- A guessed checkpoint may lead to long configurations. This step stays put instead. -/
def boundedStep (f : σ → σ) (S : ℕ) (C : σ) : σ := if sz (f C) ≤ S then f C else C

theorem boundedStep_le (f : σ → σ) (S : ℕ) (C : σ) (j : ℕ) :
    sz ((boundedStep f S)^[j] C) ≤ S + sz C := by
  induction j with
  | zero => exact Nat.le_add_left _ _
  | succ j ih => rw [Function.iterate_succ_apply', boundedStep]; split <;> omega

theorem boundedStep_eq {f : σ → σ} {S T : ℕ} {C : σ} (space : ∀ j ≤ T, sz (f^[j] C) ≤ S)
    (j : ℕ) (hj : j ≤ T) : (boundedStep f S)^[j] C = f^[j] C := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have short := space (j + 1) hj
    simp only [Function.iterate_succ_apply', ih (by omega)] at short ⊢
    exact ite_eq_left short

/-- A result is correct if and only if 2^k intervals between checkpoints lead to it. -/
theorem intervals_iff [Data σ] {f : σ → σ} {S a k : ℕ} {C : σ} (D : σ) (hk : k ≤ a)
    (space : ∀ j ≤ 2 ^ a, sz (f^[j] C) ≤ S) :
    f^[2 ^ a] C = D ↔ ∃ A : BitArray, A.logLength = rowDepth k S ∧
      (A.row S 0 = C ∧ A.row S (2 ^ k) = D) ∧ ∀ i < 2 ^ k,
        sz ((A.row S i, A.row S (i + 1)) : σ × σ) ≤ 2 * S + 1 ∧
        (boundedStep f S)^[2 ^ (a - k)] (A.row S i) = A.row S (i + 1) := by
  have total : 2 ^ (a - k) * 2 ^ k = 2 ^ a := pow_sub_mul_pow 2 hk
  have checkpoints (i) (hi : i ≤ 2 ^ k) : sz (((boundedStep f S)^[2 ^ (a - k)])^[i] C) ≤ S := by
    have early : 2 ^ (a - k) * i ≤ 2 ^ a := total ▸ Nat.mul_le_mul_left _ hi
    rw [← Function.iterate_mul, boundedStep_eq space _ early]
    exact space _ early
  rw [← boundedStep_eq space _ le_rfl, ← total, Function.iterate_mul,
    iterate_iff_rows _ C D k S checkpoints]
  refine exists_congr fun A => and_congr_right fun _ => and_congr_right fun ends =>
    ⟨fun intervals i hi => ⟨?_, intervals i hi⟩, fun intervals i hi => (intervals i hi).2⟩
  have short (i) (hi : i ≤ 2 ^ k) : sz (A.row S i : σ) ≤ S := by
    rw [← iterate_of_chain (r := A.row S) intervals i hi, ends.1]
    exact checkpoints i hi
  rw [sz_pair]
  linarith [short i hi.le, short (i + 1) hi]

/-- The logarithm of the number of intervals is x a, rounded down. -/
theorem exists_interval_count {α : Type} [Enc α] {a : α → ℕ} (ha : Small a) {β x : ℚ}
    (hβ : 0 ≤ β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (fills : β * (1 - x) ≤ x) :
    ∃ k : α → ℕ, Small k ∧ (∀ p, (k p : ℚ) ≤ x * a p) ∧ (∀ p, k p ≤ a p) ∧
      (fun p => β * ((a p - k p : ℕ) : ℚ)) ≼ fun p => (k p : ℚ) := by
  have fewer (p) : ⌊x * a p⌋₊ ≤ a p := Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) hx1)
  refine ⟨fun p => ⌊x * a p⌋₊, by pt, fun _ => Nat.floor_le (by positivity), fewer,
    LogLe.of_rat 0 (1 + β) fun p => ?_⟩
  have close := (Nat.lt_floor_add_one (x * a p)).le
  rw [Nat.cast_sub (fewer p)]
  linarith [mul_le_mul_of_nonneg_right fills (a p).cast_nonneg, mul_le_mul_of_nonneg_left close hβ]

end SatTimeSpace.Lists
