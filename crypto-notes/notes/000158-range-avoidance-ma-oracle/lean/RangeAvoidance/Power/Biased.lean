import RangeAvoidance.Oracles.Padding
import Shared.Algebra.Codes.Volume
import Shared.Probability.Concentration.Hoeffding

/-!
# Biased strings can be compressed

Few strings have noticeably fewer ones than zeros, and such a string is recovered in polynomial time from its place in
the list of all of them.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Finset

/-- The number of strings of `m` bits with fewer than `k` ones. -/
def sparseCount (m k : ℕ) : ℕ := ∑ j ∈ range k, m.choose j

theorem sparseCount_succ (m k : ℕ) : sparseCount (m + 1) (k + 1) = sparseCount m (k + 1) + sparseCount m k := by
  simp only [sparseCount, sum_range_succ' _ k, Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right, Nat.succ_eq_add_one]
  omega

/-- `(m, k, r)` stands for the string number `r` among those of `m` bits with fewer than `k` ones. -/
abbrev Rank : Type := ℕ × ℕ × Binary ℕ

/-- The first bit of that string. -/
def Rank.head (R : Rank) : F2 := if R.2.2.val < sparseCount (R.1 - 1) R.2.1 then 0 else 1

/-- The rest of it. -/
def Rank.tail (R : Rank) : Rank :=
  if R.head = 0 then (R.1 - 1, R.2) else (R.1 - 1, R.2.1 - 1, ⟨R.2.2.val - sparseCount (R.1 - 1) R.2.1⟩)

/-- The whole string. -/
def unrank (m k r : ℕ) : Str m := fun i => Rank.head (Rank.tail^[i.val] (m, k, ⟨r⟩))

theorem exists_rank {m k : ℕ} (x : Str m) (sparse : hammingNorm x < k) : ∃ r < sparseCount m k, unrank m k r = x := by
  induction m generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨0, by simp [sparseCount, sum_range_succ'], funext fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hammingNorm_eq_sum, Fin.sum_univ_succ, ← hammingNorm_eq_sum fun i : Fin m => x i.succ] at sparse
    rw [sparseCount_succ]
    rcases F2.eq_zero_or_one (x 0) with first | first
    · obtain ⟨r, lt, eq⟩ := ih (k := k + 1) (fun i => x i.succ) (by omega)
      refine ⟨r, by omega, funext (Fin.cases ?_ fun i => ?_)⟩
      · simp [unrank, Rank.head, lt, first]
      · have tail : Rank.tail (m + 1, k + 1, ⟨r⟩) = (m, k + 1, ⟨r⟩) := by simp [Rank.tail, Rank.head, lt]
        rw [unrank, Fin.val_succ, Function.iterate_succ_apply, tail]
        exact congrFun eq i
    · obtain ⟨r, lt, eq⟩ := ih (k := k) (fun i => x i.succ) (by rw [first, ite_eq_right one_ne_zero] at sparse; omega)
      have head : Rank.head (m + 1, k + 1, ⟨sparseCount m (k + 1) + r⟩) = 1 := ite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ _))
      refine ⟨sparseCount m (k + 1) + r, by omega, funext (Fin.cases (head.trans first.symm) fun i => ?_)⟩
      have tail : Rank.tail (m + 1, k + 1, ⟨sparseCount m (k + 1) + r⟩) = (m, k, ⟨r⟩) := by simp [Rank.tail, head]
      rw [unrank, Fin.val_succ, Function.iterate_succ_apply, tail]
      exact congrFun eq i

/-- The string of `M` bits, with at most a fraction `1 / 2 - 1 / (2 q)` of ones, that has the number `d`. -/
def decompress {L : ℕ} (M q : ℕ) (d : Str L) : Str M := unrank M ((q - 1) * M / (2 * q) + 1) (num d)

/-- If the string is long enough, this saves `s` bits, by Hoeffding's inequality. -/
theorem exists_decompress {q s L : ℕ} (pos : 0 < q) (long : 2 * q ^ 2 * s ≤ L + s) (x : Str (L + s))
    (biased : (hammingNorm x : ℝ) ≤ (L + s : ℕ) * (1 / 2 - 1 / (2 * q))) : ∃ d : Str L, decompress (L + s) q d = x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast pos
  have threshold (w : ℕ) : w ≤ (q - 1) * (L + s) / (2 * q) ↔ (w : ℝ) ≤ (L + s : ℕ) * (1 / 2 - 1 / (2 * q)) := by
    rw [Nat.le_div_iff_mul_le (by omega), ← Nat.cast_le (α := ℝ),
      show ((L + s : ℕ) : ℝ) * (1 / 2 - 1 / (2 * q)) = (q - 1) * (L + s : ℕ) / (2 * q) by field_simp,
      le_div_iff₀ (by positivity)]
    push_cast [Nat.cast_sub pos]
    rfl
  obtain ⟨r, lt, eq⟩ := exists_rank x (Nat.lt_succ_of_le ((threshold _).2 biased))
  suffices sparseCount (L + s) ((q - 1) * (L + s) / (2 * q) + 1) ≤ 2 ^ L from
    ⟨bin L r, by rw [decompress, num_bin (lt.trans_le this), eq]⟩
  have rare : ((unif (Str (L + s))).pr fun y => hammingNorm y ≤ (q - 1) * (L + s) / (2 * q)) ≤ Real.exp (-s) := by
    have half : (1 / 2 : ℝ) ≤ (unif F2).pr (· ≠ 0) := by rw [Law.pr_eq, ex_unif_F2]; simp
    have := Law.hoeffding_count_lower (fun _ : Fin (L + s) => unif F2) univ (fun _ b => b ≠ 0) (ε := 1 / (2 * q))
      (fun _ _ => half) (by positivity)
    rw [← unif_pi, card_univ, Fintype.card_fin] at this
    refine ((Law.pr_mono _ fun y hy => (threshold _).1 hy).trans this).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [show 2 * ((L + s : ℕ) : ℝ) * (1 / (2 * q)) ^ 2 = (L + s : ℕ) / (2 * q ^ 2) by field_simp,
      le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast long
  have two : (2 : ℝ) ^ s ≤ Real.exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  rw [pr_unif, Code.card_hammingNorm_le, div_le_iff₀ (by simp), Real.exp_neg] at rare
  simp only [ZMod.card, Fintype.card_fin, Code.ballVolume_two, Fintype.card_fun] at rare
  refine Nat.cast_le (α := ℝ).1 (rare.trans ?_)
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  push_cast
  rw [pow_add, mul_comm]
  gcongr

variable {α : Type} {e : α → Tree}

theorem btime_sparseCount {m k : α → ℕ} (hm : PTime e m) (hk : PTime e k) : BTime e fun a => sparseCount (m a) (k a) :=
  .sumNat (f := fun a j => (m a).choose j) (by ptime) (.choose hm.weaken .var)

@[ptime] theorem Rank.ptime_head {R : α → Rank} (hR : PTime e R) : PTime e fun a => (R a).head :=
  .ite (.ltBinary (.val hR.snd.snd) (btime_sparseCount (by ptime) (by ptime))) (.const _) (.const _)

theorem Rank.ptime_tail {R : α → Rank} (hR : PTime e R) : PTime e fun a => (R a).tail :=
  .ite (by ptime) (by ptime) (.pair (by ptime) (.pair (by ptime)
    (.binaryMk ((BTime.val hR.snd.snd).subNat (btime_sparseCount (by ptime) (by ptime))))))

@[ptime] theorem ptime_decompress {L M q : α → ℕ} {d : ∀ a, Str (L a)} (hM : PTime e M) (hq : PTime e q) (hd : PTime e d) :
    PTime e fun a => decompress (M a) (q a) (d a) := by
  have hk : PTime e fun a => (q a - 1) * M a / (2 * q a) + 1 := by ptime
  have hr := btime_num hd
  have shrinks (R : Rank) (i : ℕ) :
      (Rank.tail^[i] R).1 ≤ R.1 ∧ (Rank.tail^[i] R).2.1 ≤ R.2.1 ∧ (Rank.tail^[i] R).2.2.val ≤ R.2.2.val := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', Rank.tail]; split <;> dsimp only <;> omega
  exact .lam (.fin hM) <| Rank.ptime_head <| .iterate_of_invariant
    ((SmallIf.le hM.weaken.pbound).prod ((SmallIf.le hk.weaken.pbound).prod (.le_binary hr.weaken)))
    (fun _ i _ => shrinks _ i) (Rank.ptime_tail .var) (PTime.finVal (n := fun p : Σ a, Fin (M a) => M p.1) .var)
    (hM.pair (hk.pair (.binaryMk hr))).weaken

end RangeAvoidance
