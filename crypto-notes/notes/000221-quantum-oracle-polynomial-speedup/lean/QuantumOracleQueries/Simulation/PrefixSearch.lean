import QuantumOracleQueries.Rare.Eve
import QuantumOracleQueries.Simulation.Estimation
import Shared.Complexity.PermGroups.LocalSearch

/-!
# Finding a heavy position without sampling

This is Step 2 in the proof of Theorem 6.1(b). The search extends prefixes of positions bit by bit, and keeps those that pass a
test of their total weight. Every prefix of a heavy position passes. Few others do, because the weights add up to at most one.
The threshold for "heavy" is `β = 1 / N`.
-/

noncomputable section
namespace QuantumOracleQueries.PrefixSearch
open Finset Complexity Estimation

section
variable {n : ℕ}

/-! ## The search -/

/-- The prefix of length `l`, written as a string of full length that ends in zeros. -/
def firstBits (l : ℕ) (i : BitString n) : BitString n := fun b => decide (b.val < l) && i b

/-- A prefix of length `l`, followed by the bit `c`. -/
def withBit (l : ℕ) (x : BitString n) (c : Bool) : BitString n := fun b => if b.val = l then c else x b

/-- Extend prefixes of length `l` by one bit, and keep those that pass the test. Give up if there are more than `limit`. -/
def grow (test : ℕ → BitString n → Bool) (limit l : ℕ) (prefixes : Finset (BitString n)) : Finset (BitString n) :=
  let passed := (prefixes.biUnion fun x => {withBit l x false, withBit l x true}).filter fun x => test (l + 1) x = true
  if #passed ≤ limit then passed else ∅

/-- The prefixes of each length that are kept. -/
def kept (test : ℕ → BitString n → Bool) (limit : ℕ) : ℕ → Finset (BitString n)
  | 0 => ({fun _ => false} : Finset (BitString n)).filter fun x => test 0 x = true
  | l + 1 => grow test limit l (kept test limit l)

/-- The first whole position that is kept, if there is one. -/
def search (test : ℕ → BitString n → Bool) (limit : ℕ) : BitString n := (sorted (kept test limit n)).headD fun _ => false

/-! ## With correct tests, it finds a heavy position -/

/-- The total weight of the positions with a given prefix. -/
def prefixWeight (w : BitString n → ℝ) (l : ℕ) (x : BitString n) : ℝ := ∑ i ∈ univ.filter (firstBits l · = x), w i

/-- The test passes every prefix of weight at least `β`, and none of weight at most `3β / 4`. -/
def IsCorrect (w : BitString n → ℝ) (N : ℕ) (test : ℕ → BitString n → Bool) : Prop :=
  ∀ l ≤ n, ∀ x, (1 / N ≤ prefixWeight w l x → test l x = true) ∧ (prefixWeight w l x ≤ 3 / (4 * N) → ¬test l x = true)

variable {w : BitString n → ℝ} {N l limit : ℕ} {test : ℕ → BitString n → Bool} {i : BitString n}

theorem passes_of_mem_kept (h : i ∈ kept test limit l) : test l i = true := by
  cases l with
  | zero => exact (mem_filter.1 h).2
  | succ l =>
    simp only [kept, grow] at h
    split_ifs at h
    exacts [(mem_filter.1 h).2, absurd h (notMem_empty i)]

/-- At most `2 / β` prefixes of one length pass, so the search does not give up. -/
theorem IsCorrect.card_le (h : IsCorrect w N test) (hN : 0 < N) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i ≤ 1) (hl : l ≤ n)
    {passed : Finset (BitString n)} (pass : ∀ x ∈ passed, test l x = true) : #passed ≤ 2 * N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have share : #passed * (3 / (4 * N) : ℝ) ≤ 1 := calc
    _ = ∑ _x ∈ passed, (3 / (4 * N) : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ passed, prefixWeight w l x := sum_le_sum fun x hx => (not_le.1 fun light => (h l hl x).2 light (pass x hx)).le
    _ ≤ ∑ x, prefixWeight w l x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun i _ => nonneg i
    _ ≤ 1 := (sum_fiberwise univ (firstBits l) w).trans_le total
  rw [← mul_div_assoc, div_le_one (by positivity)] at share
  exact_mod_cast (by linarith : (#passed : ℝ) ≤ 2 * N)

/-- Every prefix of a heavy position is kept. -/
theorem IsCorrect.firstBits_mem_kept (h : IsCorrect w N test) (hN : 0 < N) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i ≤ 1)
    (heavy : 1 / N ≤ w i) (hl : l ≤ n) : firstBits l i ∈ kept test (2 * N) l := by
  have passes {l : ℕ} (hl : l ≤ n) : test l (firstBits l i) = true :=
    (h l hl _).1 (heavy.trans (single_le_sum (fun i _ => nonneg i) (mem_filter.2 ⟨mem_univ i, rfl⟩)))
  induction l with
  | zero => exact mem_filter.2 ⟨mem_singleton.2 (funext fun b => by simp [firstBits]), passes hl⟩
  | succ l ih =>
    have longer : firstBits (l + 1) i = withBit l (firstBits l i) (i ⟨l, hl⟩) := by
      ext ⟨b, hb⟩
      by_cases last : b = l
      · simp [firstBits, withBit, last]
      · simp [firstBits, withBit, last, show b < l + 1 ↔ b < l by omega]
    simp only [kept, grow]
    rw [ite_eq_left (h.card_le hN nonneg total hl fun _ hx => (mem_filter.1 hx).2)]
    refine mem_filter.2 ⟨mem_biUnion.2 ⟨_, ih (Nat.le_of_lt hl), ?_⟩, passes hl⟩
    rw [longer]
    cases i ⟨l, hl⟩ <;> simp

/-- If some position has weight `β`, then the search returns one of weight above `3β / 4`. -/
theorem IsCorrect.search_heavy (h : IsCorrect w N test) (hN : 0 < N) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i ≤ 1)
    (heavy : 1 / N ≤ w i) : 3 / (4 * N) < w (search test (2 * N)) := by
  have found : search test (2 * N) ∈ kept test (2 * N) n := by
    have some := mem_sorted.2 (h.firstBits_mem_kept hN nonneg total heavy le_rfl)
    rw [← mem_sorted, search]
    generalize sorted (kept test (2 * N) n) = positions at some
    cases positions
    exacts [absurd some List.not_mem_nil, List.mem_cons_self]
  have whole (x : BitString n) : firstBits n x = x := funext fun b => by simp [firstBits]
  exact not_le.1 fun light => (h n le_rfl _).2 (by simpa [prefixWeight, whole, sum_filter] using light) (passes_of_mem_kept found)

/-- If each test errs rarely enough, then all are correct with probability 3/4. So if there is a heavy position, the expected
weight of the result is at least half the threshold. -/
theorem findsHeavy_search (tests : Law (ℕ → BitString n → Bool)) (hN : 0 < N) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i ≤ 1)
    (h : ∀ l ≤ n, ∀ x, Decides (tests.map (· l x)) (1 / 2 ^ (2 * n + 3)) (1 / N ≤ prefixWeight w l x)
      (prefixWeight w l x ≤ 3 / (4 * N))) : FindsHeavy (1 / N) w (tests.map (search · (2 * N))) := by
  rintro ⟨i, heavy⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have rarely_wrong : (tests.pr fun test => ¬IsCorrect w N test) ≤ 1 / 4 := by
    have union := tests.pr_exists_le_card_mul_const fun p : Fin (n + 1) × BitString n =>
      (tests.pr_map _ _).ge.trans ((h p.1 p.1.is_le p.2).pr_wrong_le (by positivity))
    refine (tests.pr_mono fun test wrong => ?_).trans (union.trans ?_)
    · exact not_forall.1 fun all => wrong fun l hl x => all (⟨l, Nat.lt_succ_of_le hl⟩, x)
    · have lengths : (n + 1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
      calc _ = (n + 1) * 2 ^ n * (1 / 2 ^ (2 * n + 3) * 2 : ℝ) := by simp [mul_comm]
        _ ≤ 2 ^ n * 2 ^ n * (1 / 2 ^ (2 * n + 3) * 2) := by gcongr
        _ = 1 / 4 := by field_simp; ring
  have markov := (tests.pr_mono fun test (correct : IsCorrect w N test) => correct.search_heavy hN nonneg total heavy.le).trans
    (tests.pr_gt_le (fun _ => nonneg _) (by positivity))
  rw [Law.pr_not] at rarely_wrong
  calc (1 / N / 2 : ℝ) = 2 / 3 * (3 / (4 * N)) := by field_simp; ring
    _ ≤ _ := (le_div_iff₀ (by positivity)).1 (markov.trans' (by linarith))

end

/-! ## It takes polynomial time -/

/-- The search is efficient whatever the tests say, because it never keeps more than `limit` prefixes. -/
theorem ptime_search {α : Type} {e : α → Tree} {n limit : α → ℕ} {test : ∀ a, ℕ → BitString (n a) → Bool} (hn : PTime e n)
    (hlimit : PTime e limit) (htest : PTime (ext (ext e fun _ => ℕ) fun p => BitString (n p.1)) fun p => test p.1.1 p.1.2 p.2) :
    PTime e fun a => search (test a) (limit a) := by
  have small : SmallIf e fun a (s : Finset (BitString (n a))) => #s ≤ limit a + 1 :=
    .finset_card_le hlimit.succ.pbound (by ptime)
  have hkept : PTime e fun a => kept (test a) (limit a) (n a) := by
    refine PTime.recursion (σ := fun a => kept (test a) (limit a)) (fun a => grow (test a) (limit a)) (fun _ _ => rfl) small
      (fun a l _ => ?_) hn (by unfold kept; ptime) (by simp only [grow]; unfold withBit; ptime)
    cases l with
    | zero => exact (card_filter_le _ _).trans (by simp)
    | succ l => simp only [kept, grow]; split_ifs <;> [omega; simp]
  unfold search
  ptime

end QuantumOracleQueries.PrefixSearch
