import MerklePuzzles.Graphs.Cuts.Splitting

/-!
# The largest weight, one digit at a time (Lemma 12.11, third part)

Restore the digits of the weights from the most significant one down. Each digit raises the maximum by a small multiple
of its place value, and a few questions about exact weights tell which multiple. These multiples are the digits of the
maximum, if digits are allowed to exceed one. The paper rounds the weights of the edges, and here we round the terms.
-/

noncomputable section
namespace MerklePuzzles.Cuts
open Finset

/-- A number in base two with `h` digits, each of which may be as large as `K`. -/
abbrev Numeral (h K : ℕ) : Type := Fin h → Fin (K + 1)

variable {m h K : ℕ}

/-- The number that a numeral stands for. -/
def value (d : Numeral h K) : ℕ := ∑ l : Fin h, d l * 2 ^ l.val

/-- The same for all the terms of an instance. -/
def values (f : Terms m (Numeral h K)) : Terms m ℕ := fun u v a b => value (f u v a b)

theorem value_le (d : Numeral h K) : value d ≤ h * (K * 2 ^ h) :=
  (sum_le_sum fun l _ => Nat.mul_le_mul (d l).is_le (Nat.pow_le_pow_right two_pos l.2.le)).trans (by simp)

/-- Set the digits below the place `i` to zero. -/
def roundDown (i : ℕ) (d : Numeral h K) : Numeral h K := fun l => if i ≤ l.val then d l else 0

/-- The instance with every term rounded down. -/
def rounded (i : ℕ) (f : Terms m (Numeral h K)) : Terms m (Numeral h K) := fun u v a b => roundDown i (f u v a b)

theorem value_roundDown (i : Fin h) (d : Numeral h K) :
    value (roundDown i d) = value (roundDown (i + 1) d) + d i * 2 ^ i.val := by
  rw [value, value, ← Fintype.sum_ite_eq' i fun l => (d l).val * 2 ^ l.val, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [roundDown, Fin.ext_iff]
  split_ifs <;> first | omega | simp

/-- Restoring the digits at the place `i` adds their total times `2 ^ i`. -/
theorem total_rounded (i : Fin h) (f : Terms m (Numeral h K)) (x : Fin m → Fin 2) :
    total (values (rounded i f)) x =
      total (values (rounded (i + 1) f)) x + total (fun u v a b => f u v a b i) x * 2 ^ i.val := by
  simp only [total, values, rounded, value_roundDown i, sum_add_distrib, sum_mul]

theorem dvd_total_rounded (i : ℕ) (f : Terms m (Numeral h K)) (x : Fin m → Fin 2) :
    2 ^ i ∣ total (values (rounded i f)) x := by
  simp only [total, values, value, rounded, roundDown]
  refine dvd_sum fun u _ => dvd_sum fun v _ => dvd_sum fun l _ => ?_
  split_ifs with le
  exacts [(pow_dvd_pow 2 le).mul_left _, by simp]

/-- `t` is the largest weight of an assignment. -/
abbrev IsMaximum (f : Terms m ℕ) (t : ℕ) : Prop := IsGreatest (Set.range (total f)) t

/-- One more digit raises the maximum by at most `m * m * K` times its place value. -/
theorem IsMaximum.step {i : Fin h} {f : Terms m (Numeral h K)} {t : ℕ}
    (max : IsMaximum (values (rounded (i + 1) f)) t) :
    ∃ e : Fin (m * m * K + 1), IsMaximum (values (rounded i f)) (t + e * 2 ^ i.val) := by
  obtain ⟨⟨old, rfl⟩, le⟩ := max
  obtain ⟨best, -, greatest⟩ := exists_max_image univ (total (values (rounded i f))) univ_nonempty
  -- The two maxima differ by a multiple `e` of the place value, which the digits of the new best assignment bound.
  obtain ⟨e, eq⟩ := Nat.dvd_sub (dvd_total_rounded i f best)
    ((pow_dvd_pow 2 (Nat.le_succ i)).trans (dvd_total_rounded (i + 1) f old))
  have digit : total (fun u v a b => f u v a b i) best * 2 ^ i.val ≤ m * m * K * 2 ^ i.val :=
    Nat.mul_le_mul_right _ (sum_pairs_le fun _ _ => Fin.is_le _)
  have := greatest old (mem_univ _)
  have := total_rounded i f old
  have := total_rounded i f best
  have := le ⟨best, rfl⟩
  rw [mul_comm] at eq
  have sum : total (values (rounded (i + 1) f)) old + e * 2 ^ i.val = total (values (rounded i f)) best := by omega
  exact ⟨⟨e, Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right (by omega) (Nat.two_pow_pos i))⟩,
    ⟨best, sum.symm⟩, Set.forall_mem_range.2 fun x => (greatest x (mem_univ _)).trans sum.ge⟩

/-- The largest number for which the answer is yes. -/
def largest (yes : Fin (K + 1) → Bool) : Fin (K + 1) :=
  ⟨min (∑ e : Fin (K + 1), if yes e ∧ ∀ e', yes e' → e'.val ≤ e.val then e.val else 0) K,
    Nat.lt_succ_of_le (min_le_right ..)⟩

theorem largest_eq {yes : Fin (K + 1) → Bool} {e : Fin (K + 1)} (holds : yes e)
    (le : ∀ e', yes e' → e'.val ≤ e.val) : largest yes = e := by
  refine Fin.ext (?_ : min _ K = _)
  rw [Fintype.sum_eq_single e fun e' ne => ite_eq_right fun h => ne (Fin.ext (le_antisymm (le e' h.1) (h.2 e holds))),
    ite_eq_left ⟨holds, le⟩, min_eq_left e.is_le]

/-- Replace the digit at the place `i`. -/
def setDigit (d : Numeral h K) (i : ℕ) (e : Fin (K + 1)) : Numeral h K := fun l => if l.val = i then e else d l

theorem value_setDigit (d : Numeral h K) (i : Fin h) (e : Fin (K + 1)) :
    value (roundDown i (setDigit d i e)) = value (roundDown (i + 1) d) + e * 2 ^ i.val := by
  have high : roundDown (i + 1) (setDigit d i e) = roundDown (i + 1) d :=
    funext fun l => ite_congr rfl (fun _ => ite_eq_right (by omega)) fun _ => rfl
  rw [value_roundDown, high, setDigit, ite_eq_left rfl]

open Classical in
/-- The digits of the maximum, after the `s` most significant ones have been found. -/
def search (f : Terms m (Numeral h K)) : ℕ → Numeral h (m * m * K)
  | 0 => fun _ => 0
  | s + 1 =>
    let i := h - 1 - s
    setDigit (search f s) i <| largest fun e =>
      decide (Attained (values (rounded i f)) (value (roundDown i (setDigit (search f s) i e))))

/-- After `s` rounds, the search has the maximum of the instance that keeps the `s` most significant digits. -/
theorem isMaximum_rounded_search (f : Terms m (Numeral h K)) {s i : ℕ} (sum : i + s = h) :
    IsMaximum (values (rounded i f)) (value (roundDown i (search f s))) := by
  classical
  induction s generalizing i with
  | zero =>
    have zero {K : ℕ} (d : Numeral h K) : value (roundDown i d) = 0 :=
      sum_eq_zero fun l _ => by rw [roundDown, ite_eq_right (by omega)]; simp
    simp [IsGreatest, mem_upperBounds, total, values, rounded, zero]
  | succ s ih =>
    have lt : i < h := by omega
    obtain ⟨e, max⟩ := IsMaximum.step (i := ⟨i, lt⟩) (ih (i := i + 1) (by omega))
    have place : h - 1 - s = i := by omega
    have set (e) := value_setDigit (search f s) ⟨i, lt⟩ e
    dsimp only at set max
    rw [search, place, set, largest_eq (e := e)]
    · exact max
    · exact decide_eq_true (set e ▸ max.1)
    · intro e' yes
      obtain ⟨x, eq⟩ := of_decide_eq_true yes
      exact Nat.le_of_mul_le_mul_right (by have := max.2 ⟨x, eq⟩; have := set e'; omega) (Nat.two_pow_pos i)

/-- **The search finds the maximum.** -/
theorem isMaximum_search (f : Terms m (Numeral h K)) : IsMaximum (values f) (value (search f h)) := by
  have all {K : ℕ} (d : Numeral h K) : roundDown 0 d = d := funext fun _ => ite_eq_left (Nat.zero_le _)
  have found := isMaximum_rounded_search f (zero_add h)
  unfold rounded at found
  simpa only [all] using found

end MerklePuzzles.Cuts
