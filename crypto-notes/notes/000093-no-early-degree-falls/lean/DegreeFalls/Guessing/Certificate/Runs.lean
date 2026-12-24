import DegreeFalls.Guessing.Certificate.Checker
import DegreeFalls.Guessing.Recursion
import DegreeFalls.Guessing.UnionBound

/-!
# What a run establishes

Every entry of the packed table is a lower bound for the recursion (10.1). So a run that passes its check gives the
sufficient condition, with a margin, to each case that it serves.
-/

namespace DegreeFalls.MinRank
open Digits

namespace Run
variable {d q b j cap δ : ℕ} {marks : ℕ → ℕ} {starts : List ℕ}

/-! ## The table -/

theorem digit_ones (d b z : ℕ) : digit (ones d b) z = if z < (b + 1) * (d + 2) then min (z % (d + 2)) 1 else 0 := by
  rw [ones, digit_ofDigits (by simp)]
  grind

theorem digit_ones_le (d b z : ℕ) : digit (ones d b) z ≤ 1 := by
  rw [digit_ones]
  split <;> omega

theorem digit_onesUpTo_le (d b i z : ℕ) : digit (onesUpTo d b i) z ≤ digit (ones d b) z := by
  rw [onesUpTo, digit_mod_pow]
  split <;> omega

theorem le_of_digit_onesUpTo {t i c : ℕ} (nonzero : digit (onesUpTo d b t) (place d i c) ≠ 0) : i ≤ t := by
  rw [onesUpTo, digit_mod_pow, ite_ne_right_iff] at nonzero
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_right_lt nonzero.1))

theorem rise_succ (ceiling n table below rising : ℕ) :
    rise ceiling (n + 1) table below rising =
      let still := rising &&& (below + ceiling - table) / 2048
      if still = 0 then table else rise ceiling n (table + still) (below * 4096) still := by
  have choice (still next : ℕ) : ((still.beq 0).rec next table : ℕ) = if still = 0 then table else next := by
    cases still <;> rfl
  exact choice _ _

theorem exists_start_of_lt_begun {u i : ℕ} (lt : i < begun starts u) : ∃ start ≤ u, starts[i]? = some start := by
  induction starts generalizing i with
  | nil => exact absurd lt i.not_lt_zero
  | cons start later ih =>
    change i < ((start.ble u).rec 0 (begun later u + 1) : ℕ) at lt
    cases early : start.ble u <;> rw [early] at lt
    · exact absurd lt i.not_lt_zero
    cases i with
    | zero => exact ⟨start, Nat.le_of_ble_eq_true early, rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ lt)

/-- An entry gains `h` only if it was rising, and only if it passed the comparison in each of the first `h` rounds. -/
theorem digit_rise {ceiling : ℕ} (low : ∀ z, digit ceiling z < 2048) (n : ℕ) {table below rising : ℕ}
    (htable : ∀ z, digit table z ≤ digit ceiling z) (hbelow : ∀ z, digit below z < 2048)
    (hrising : ∀ z, 2047 * digit rising z ≤ digit ceiling z) (z : ℕ) :
    ∃ h, digit (rise ceiling n table below rising) z = digit table z + h ∧
      ∀ g < h, digit rising z ≠ 0 ∧ digit table z + g < digit (below * 4096 ^ g) z := by
  induction n generalizing table below rising with
  | zero => exact ⟨0, rfl, by simp⟩
  | succ n ih =>
    have compare (z : ℕ) :=
      digit_compare (mask := rising) (z := z) (by have := hrising z; have := low z; omega) htable hbelow low
    simp only [rise_succ]
    generalize rising &&& (below + ceiling - table) / 2048 = still at compare
    split_ifs
    · exact ⟨0, rfl, by simp⟩
    have fits (z : ℕ) : digit table z + digit still z ≤ digit ceiling z := by
      have := compare z; have := htable z; have := hbelow z; have := hrising z
      omega
    have sum := digit_add (a := table) (b := still) fun z => by have := fits z; have := low z; omega
    obtain ⟨h, gain, passed⟩ := ih (table := table + still) (below := below * 4096 ^ 1) (rising := still)
      (fun z => sum z ▸ fits z) (fun z => by rw [digit_mul_pow]; split; exacts [hbelow _, by decide])
      (fun z => (Nat.mul_le_mul_left _ (compare z).1).trans (hrising z))
    rw [sum] at gain passed
    refine ⟨digit still z + h, gain.trans (add_assoc _ _ _), fun g hg => ?_⟩
    have := compare z; have := hrising z; have := low z; have first := passed 0
    cases g with
    | zero => rw [pow_zero, mul_one]; omega
    | succ g =>
      have := passed g
      rw [mul_assoc, ← pow_add, add_comm 1 g] at this
      omega

theorem digit_ceiling (d b z : ℕ) : digit (2047 * ones d b) z = 2047 * digit (ones d b) z :=
  digit_mul (fun z => by have := digit_ones_le d b z; omega) z

/-- The table for `u` variables `y`. -/
noncomputable def table (d b cap : ℕ) (starts : List ℕ) : (u : ℕ) → ℕ
  | 0 => cap * onesUpTo d b 0
  | u + 1 => step d b starts (table d b cap starts u) u

theorem le_digit_of_checkRows {i₀ u₀ : ℕ} {ends : List ℕ}
    (check : checkRows d b cap starts i₀ u₀ (table d b cap starts u₀) ends) {i u : ℕ} (mem : ends[i]? = some u) :
    cap ≤ digit (table d b cap starts u) (place d (i + i₀ + 1) d) := by
  have steps (u n : ℕ) :
      (List.range' u n).foldl (step d b starts) (table d b cap starts u) = table d b cap starts (u + n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range'_1_concat, List.foldl_append, ih]; rfl
  induction ends generalizing i₀ u₀ i with
  | nil => simp at mem
  | cons u' later ih =>
    simp only [checkRows, steps, Bool.and_eq_true, decide_eq_true_eq] at check
    rw [Nat.add_sub_cancel' check.1.1] at check
    cases i with
    | zero => simpa [← Option.some.inj mem] using check.1.2
    | succ i => simpa only [add_assoc, add_comm 1 i₀] using ih check.2 mem

theorem digit_table_zero (small : cap < 2048) (z : ℕ) :
    digit (table d b cap starts 0) z = cap * digit (onesUpTo d b 0) z := by
  refine digit_mul (fun z => ?_) z
  have := Nat.mul_le_mul_left cap ((digit_onesUpTo_le d b 0 z).trans (digit_ones_le d b z))
  omega

/-- One step. The entry one row down and `g + 1` columns back is `d + 3 + g` places lower. -/
theorem digit_table_succ {u : ℕ} (le : ∀ z, digit (table d b cap starts u) z ≤ 2047 * digit (ones d b) z) (z : ℕ) :
    ∃ h, digit (table d b cap starts (u + 1)) z = digit (table d b cap starts u) z + h ∧
      ∀ g < h, digit (onesUpTo d b (begun starts u)) z ≠ 0 ∧
        digit (table d b cap starts u) z + g < digit (table d b cap starts u) (z - (d + 3 + g)) := by
  have small (z : ℕ) : 2047 * digit (ones d b) z < 2048 := by have := digit_ones_le d b z; omega
  have shifted (s z : ℕ) : digit (table d b cap starts u * 4096 ^ s) z ≤ digit (table d b cap starts u) (z - s) := by
    rw [digit_mul_pow]
    split <;> omega
  obtain ⟨h, gain, passed⟩ := digit_rise (ceiling := 2047 * ones d b) (fun z => digit_ceiling d b z ▸ small z) d
    (fun z => digit_ceiling d b z ▸ le z) (fun z => ((shifted (d + 3) z).trans (le _)).trans_lt (small _))
    (fun z => digit_ceiling d b z ▸ Nat.mul_le_mul_left 2047 (digit_onesUpTo_le d b (begun starts u) z)) z
  refine ⟨h, gain, fun g hg => ⟨(passed g hg).1, (passed g hg).2.trans_le ?_⟩⟩
  rw [mul_assoc, ← pow_add]
  exact shifted _ z

/-- The entries stay small, and the blank digits stay blank. -/
theorem digit_table_le (small : cap < 2048) (u z : ℕ) :
    digit (table d b cap starts u) z ≤ 2047 * digit (ones d b) z := by
  induction u generalizing z with
  | zero =>
    rw [digit_table_zero small]
    exact Nat.mul_le_mul (by omega) (digit_onesUpTo_le d b 0 z)
  | succ u ih =>
    obtain ⟨_ | g, gain, passed⟩ := digit_table_succ ih z
    · exact gain.trans_le (ih z)
    have := passed g g.lt_succ_self
    have := ih (z - (d + 3 + g))
    have := digit_ones_le d b (z - (d + 3 + g))
    have := digit_onesUpTo_le d b (begun starts u) z
    omega

/-! ## The recursion

Throughout, there are `δ` more variables `y` than the run counts. They make up for additional marks. -/

/-- For `i = 1, 2, …`, the listed number of variables gives `μⱼ(d, i, u) ≥ qⱼ`, and includes all `nᵢ` marked ones. -/
def Complete (d q : ℕ) (marks : ℕ → ℕ) (δ j : ℕ) (list : List ℕ) : Prop :=
  ∀ i u, list[i]? = some u → marks (i + 1) ≤ δ + u ∧ Fits d q marks j d (i + 1) (δ + u) (q + Nat.log 2 j)

/-- **Each entry of the table is a lower bound for the recursion.** -/
theorem fits_table (small : cap < 2048) (previous : Complete d q marks δ j starts) {u i c : ℕ}
    (nonzero : digit (table d b cap starts u) (place d i c) ≠ 0) :
    Fits d q marks (j + 1) c i (δ + u) (digit (table d b cap starts u) (place d i c)) := by
  induction u generalizing i c with
  | zero =>
    rw [digit_table_zero small] at nonzero
    obtain rfl : i = 0 := Nat.le_zero.1 (le_of_digit_onesUpTo (right_ne_zero_of_mul nonzero))
    exact .no_degree
  | succ u ih =>
    obtain _ | i := i
    · exact .no_degree
    obtain ⟨_ | g, gain, passed⟩ :=
      digit_table_succ (digit_table_le (d := d) (b := b) (starts := starts) small u) (place d (i + 1) c)
    · rw [gain] at nonzero ⊢
      exact (ih nonzero).mono le_rfl (δ + u).le_succ le_rfl
    -- The comparisons stop at the blank digit, so the gain `g + 1` is at most `c`.
    have within : g < c := by
      by_contra! beyond
      have blank : digit (ones d b) (i * (d + 2)) = 0 := by simp [digit_ones]
      have := (passed c (by omega)).2.trans_le (digit_table_le small u _)
      rw [show place d (i + 1) c - (d + 3 + c) = i * (d + 2) by rw [place, add_one_mul]; omega, blank] at this
      omega
    obtain ⟨rising, lower⟩ := passed g g.lt_succ_self
    have compared : place d (i + 1) c - (d + 3 + g) = place d i (c - (g + 1)) := by
      rw [place, place, add_one_mul]
      omega
    rw [compared] at lower
    -- The row is rising, so it is complete in the block before.
    obtain ⟨start, early, mem⟩ := exists_start_of_lt_begun (le_of_digit_onesUpTo rising)
    obtain ⟨past, complete⟩ := previous i start mem
    rw [gain]
    refine .new_variable (u := δ + u) (g + 1) (by omega) within ?_ ((ih (by omega)).mono le_rfl le_rfl lower)
    rw [Nat.add_sub_cancel]
    by_cases zero : digit (table d b cap starts u) (place d (i + 1) c) = 0
    · exact zero ▸ .new_block (complete.mono le_rfl (by omega) le_rfl)
    · exact ih zero

theorem complete_of_checkBlocks {claims : List (List ℕ)} (pos : 0 < q) (check : checkBlocks d q b j starts claims)
    (previous : Complete d q marks δ j starts) (a : ℕ) : Complete d q marks δ (j + a + 1) (claims.getD a []) := by
  induction claims generalizing j starts a with
  | nil => simp [Complete]
  | cons ends later ih =>
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨small, reached⟩, rest⟩ := check
    have complete : Complete d q marks δ (j + 1) ends := fun i u mem => by
      have reach := le_digit_of_checkRows (u₀ := 0) reached mem
      have taken : Complete d q marks δ j (starts.take ends.length) := fun i u mem => previous i u (by grind)
      have fits := (fits_table small taken (Nat.ne_zero_of_lt ((Nat.add_pos_left pos _).trans_le reach))).mono
        le_rfl le_rfl reach
      exact ⟨fits.marks_le (by omega), fits⟩
    cases a with
    | zero => exact complete
    | succ a => simpa [add_assoc, add_comm 1] using ih rest complete a

/-- A run that passes its check holds for all marks that exceed its own by at most `δ`, at `δ` more variables. -/
theorem fits_of_check {run : Run} (check : run.check) {n n' a l b u : ℕ}
    (entry : (run.enough.getD (a - 1) [])[b - 1]? = some u) (hn : u ≤ n) (hn' : u ≤ n' + run.marks.getD (b - l) 0) :
    Fits run.d run.q (fun i => if b < i + l then n - n' else 0) a run.d b n (run.q + Nat.log 2 a) := by
  simp only [Run.check, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨pos, sorted⟩, blocks⟩ := check
  have initial : Complete run.d run.q (fun i => if b < i + l then n - n' else 0) (n - u) 0 run.marks := by
    refine fun i s mem => ⟨?_, .no_block⟩
    obtain ⟨length, rfl⟩ := List.getElem?_eq_some_iff.1 mem
    have later (le : b - l ≤ i) : run.marks.getD (b - l) 0 ≤ run.marks[i] :=
      (List.getD_eq_getElem _ _ (le.trans_lt length)).trans_le (sorted.getElem_le_getElem_of_le le)
    beta_reduce
    split <;> omega
  obtain _ | a := a
  · exact .no_block
  obtain _ | b := b
  · exact .no_degree
  simpa only [zero_add, Nat.sub_add_cancel hn] using (complete_of_checkBlocks pos blocks initial a b u entry).2

theorem sufficient_of_serves {run : Run} (check : run.check) {M dimension weight m m' n n' k a l b : ℕ}
    (serves : run.serves M dimension weight m m' n n' k a l b) :
    ∃ s, weight ≤ 2 ^ s ∧ M + s < dimension ∧ Sufficient (M + s) m m' n n' k a l b := by
  simp only [Run.serves, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at serves
  generalize groups : min (m / run.d + 1 - a) (m' / run.d + 1 - k) = p at serves
  obtain ⟨⟨⟨spare, more⟩, few⟩, u, entry, hn, hn'⟩ := serves
  have : 0 < p := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt more)
  exact ⟨_, spare, by omega, run.d, p, run.q, by omega, Nat.mul_le_of_le_div _ _ _ (by omega),
    Nat.mul_le_of_le_div _ _ _ (by omega), fits_of_check check entry hn hn'⟩

end Run

/-- **A case that is served by a checked run has its margin.** -/
theorem Case.hasMargin_of_isServed {M K r t : ℕ} {runs : List Run} (checked : ∀ run ∈ runs, run.check) {c : Case}
    (served : c.isServed M K r t runs) : c.HasMargin M K r t :=
  have ⟨run, mem, serves⟩ := List.any_eq_true.1 served
  Run.sufficient_of_serves (checked run mem) serves

end DegreeFalls.MinRank
