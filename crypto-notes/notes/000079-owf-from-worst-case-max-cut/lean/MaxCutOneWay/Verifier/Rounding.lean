import MerklePuzzles.Graphs.Cuts.Encoding

/-!
# From "at least `t`" to "exactly `t`"

Take a cut of weight at least `t`, and round off the bits of the weights and of `t`, one place at a time. At the last
place where the cut is still known to reach `t`, it exceeds the rounded target by only a few units. So polynomially many
questions about exact weights decide whether there is such a cut. Unlike the questions that find the maximum, these do
not depend on one another's answers.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles MerklePuzzles.Cuts Finset

variable {m h h' K E : ℕ}

/-! ## The weights are rounded down -/

theorem roundDown_zero (d : Numeral h K) : roundDown 0 d = d := funext fun _ => ite_eq_left (Nat.zero_le _)

theorem rounded_zero (f : Terms m (Numeral h K)) : rounded 0 f = f := by
  funext u v a b
  exact roundDown_zero _

theorem total_rounded_all (f : Terms m (Numeral h K)) (x : Fin m → Fin 2) {i : ℕ} (le : h ≤ i) :
    total (values (rounded i f)) x = 0 := by
  have nothing (d : Numeral h K) : value (roundDown i d) = 0 :=
    sum_eq_zero fun l _ => by rw [roundDown, ite_eq_right (by omega)]; simp
  simp [total, values, rounded, nothing]

theorem total_rounded_le (f : Terms m (Numeral h K)) (x : Fin m → Fin 2) (i : ℕ) (le : i ≤ h) :
    total (values (rounded i f)) x ≤ total (values f) x := by
  induction i with
  | zero => rw [rounded_zero]
  | succ i ih => exact le_trans (Nat.le.intro (total_rounded ⟨i, le⟩ f x).symm) (ih (Nat.le_of_succ_le le))

/-! ## The target is rounded up -/

/-- The target itself for `i = 0`, and otherwise the next multiple of `2 ^ i` above it. -/
def roundUp (t : Numeral h' 1) (i : ℕ) : ℕ := value (roundDown i t) + min i 1 * 2 ^ i

theorem roundUp_zero (t : Numeral h' 1) : roundUp t 0 = value t := by simp [roundUp, roundDown_zero]

theorem roundUp_succ (t : Numeral h' 1) (i : Fin h') :
    roundUp t i ≤ roundUp t (i + 1) ∧ roundUp t (i + 1) ≤ roundUp t i + 2 * 2 ^ i.val := by
  have := Nat.mul_le_mul_right (2 ^ i.val) (t i).is_le
  have := Nat.mul_le_mul_right (2 ^ i.val) (min_le_right i.val 1)
  rw [roundUp, roundUp, value_roundDown i t, min_eq_right (Nat.le_add_left 1 i), pow_succ]
  omega

theorem le_roundUp (t : Numeral h' 1) (i : ℕ) (le : i ≤ h') : value t ≤ roundUp t i := by
  induction i with
  | zero => rw [roundUp_zero]
  | succ i ih => exact (ih (Nat.le_of_succ_le le)).trans (roundUp_succ t ⟨i, le⟩).1

theorem dvd_roundUp (t : Numeral h' 1) (i : ℕ) : 2 ^ i ∣ roundUp t i := by
  refine dvd_add (dvd_sum fun l _ => ?_) (Dvd.intro_left _ rfl)
  unfold roundDown
  split_ifs with le
  exacts [(pow_dvd_pow 2 le).mul_left _, by simp]

/-- The number `roundUp t i + e 2 ^ i`, written in digits. -/
def nearTarget (t : Numeral h' 1) (i : ℕ) (e : Fin E) : Numeral h' (1 + E) :=
  addDigits (roundDown i t) (setDigit (fun _ => 0) i ⟨min i 1 + e.val, by omega⟩)

theorem value_nearTarget (t : Numeral h' 1) {i : ℕ} (lt : i < h') (e : Fin E) :
    value (nearTarget t i e) = roundUp t i + e * 2 ^ i := by
  have single (y : Fin (E + 1)) : value (setDigit (fun _ : Fin h' => 0) i y) = y * 2 ^ i := by
    rw [value, Fintype.sum_eq_single (⟨i, lt⟩ : Fin h') fun l ne => by simp [setDigit, Fin.val_ne_of_ne ne]]
    simp [setDigit]
  rw [nearTarget, value_addDigits, single, roundUp, add_assoc, ← add_mul]

/-! ## The two meet -/

/-- **A weight is at least `t` exactly if, after some rounding, it hits one of a few targets.** -/
theorem le_total_iff (pos : 0 < h) (longer : h ≤ h') (f : Terms m (Numeral h 1)) (t : Numeral h' 1)
    (x : Fin m → Fin 2) : value t ≤ total (values f) x ↔
      ∃ (i : Fin h) (e : Fin (m * m + 2)), total (values (rounded i f)) x = value (nearTarget t i e) := by
  have targets (i : Fin h) (e : Fin (m * m + 2)) := value_nearTarget t (i.2.trans_le longer) e
  simp only [targets]
  refine ⟨fun large => ?_, fun ⟨i, e, hit⟩ => ?_⟩
  · have beyond {i : ℕ} (le : h ≤ i) : total (values (rounded i f)) x < roundUp t i := by
      simp [total_rounded_all f x le, roundUp, pos.trans_le le]
    obtain ⟨i, reaches, falls⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun i => total (values (rounded i f)) x < roundUp t i)
      (by simpa [roundUp_zero, rounded_zero] using large) ⟨h, beyond le_rfl⟩
    lift i to Fin h using not_le.1 (mt beyond reaches)
    -- At the place `i` the cut exceeds the target by some number `e` of units, and one more rounding uses these up.
    obtain ⟨e, excess⟩ := Nat.dvd_sub (dvd_total_rounded i f x) (dvd_roundUp t i)
    have weight := total_rounded i f x
    have lost : total (fun u v a b => f u v a b i) x * 2 ^ i.val ≤ m * m * 1 * 2 ^ i.val :=
      Nat.mul_le_mul_right _ (sum_pairs_le fun _ _ => Fin.is_le _)
    have target : roundUp t (i + 1) ≤ roundUp t i + 2 * 2 ^ i.val := (roundUp_succ t ⟨i, i.2.trans_le longer⟩).2
    rw [mul_comm] at excess
    rw [mul_one] at lost
    exact ⟨i, ⟨e, Nat.lt_of_mul_lt_mul_right (a := 2 ^ i.val) (by rw [add_mul]; omega)⟩, by dsimp only; omega⟩
  · calc value t ≤ roundUp t i := le_roundUp t i (i.2.le.trans longer)
      _ ≤ total (values (rounded i f)) x := Nat.le.intro hit.symm
      _ ≤ total (values f) x := total_rounded_le f x i i.2.le

end MaxCutOneWay.Verifier
