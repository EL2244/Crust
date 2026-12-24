import PermutablePRP.Sampler.Coins

/-!
# Rejection sampling around the mode

Rank the numbers by their distance from the mode. Under a unimodal law, the number of rank `k` has probability at most `2 / k`.
So a trial can pick one of the intervals of ranks `[1, 2), [2, 4), [4, 8), …`, pick a rank in it, and accept with a probability
that is proportional to the length of the interval and to the probability of that rank. There are few intervals, and so a
trial often accepts. The paper has separate intervals on the two sides of the mode, which we merge.
-/

noncomputable section
namespace PermutablePRP.Sampling
open Complexity Cryptography Finset

variable {ν : Law ℕ} {μ J : ℕ}

/-! ## Ranks -/

/-- The probabilities rise up to the mode `μ`, and then fall. -/
structure Unimodal (ν : Law ℕ) (μ : ℕ) : Prop where
  up : MonotoneOn ν.mass (Set.Iic μ)
  down : AntitoneOn ν.mass (Set.Ici μ)

/-- The place of `z` in the list `μ, μ - 1, μ + 1, μ - 2, …`, counted from 1. -/
def rank (μ z : ℕ) : ℕ := if μ ≤ z then 2 * (z - μ) + 1 else 2 * (μ - z)

/-- The number in place `k` of that list. -/
def unrank (μ k : ℕ) : ℕ := if 2 ∣ k then μ - k / 2 else μ + k / 2

@[simp] theorem unrank_rank (μ z : ℕ) : unrank μ (rank μ z) = z := by unfold rank unrank; split_ifs <;> omega

theorem rank_mem {n z : ℕ} (hμ : μ ≤ 2 ^ n) (hz : z ≤ 2 ^ n) : rank μ z ∈ Ico 1 (2 ^ (n + 1 + 1)) := by
  have := Nat.two_pow_pos n
  rw [mem_Ico, rank, pow_succ, pow_succ]
  split_ifs <;> omega

theorem mass_rank (ν : Law ℕ) (μ k : ℕ) :
    (ν.map (rank μ)).mass k = if rank μ (unrank μ k) = k then ν.mass (unrank μ k) else 0 := by
  split_ifs with h
  · exact ν.pr_congr fun z => ⟨fun eq => by rw [← eq, unrank_rank], fun eq => by rw [eq, h]⟩
  · exact ν.pr_eq_zero fun z (eq : rank μ z = k) => h (by rw [← eq, unrank_rank])

/-- Each number between `z` and the mode is at least as likely as `z`. -/
theorem Unimodal.mass_le (h : Unimodal ν μ) {z w : ℕ} (between : w ∈ Icc (min z μ) (max z μ)) : ν.mass z ≤ ν.mass w := by
  obtain ⟨le, le'⟩ | ⟨le, le'⟩ : z ≤ w ∧ w ≤ μ ∨ w ≤ z ∧ μ ≤ w := by rw [mem_Icc] at between; omega
  exacts [h.up (le.trans le') le' le, h.down le' (le'.trans le) le]

/-- **The rank `k` has probability at most `2 / k`,** since `k / 2` numbers are at least as likely. -/
theorem Unimodal.rank_mul_mass_le (h : Unimodal ν μ) (k : ℕ) : k * (ν.map (rank μ)).mass k ≤ 2 := by
  rw [mass_rank]
  generalize unrank μ k = z
  split_ifs with eq
  · have many : (k : ℝ) ≤ 2 * #(Icc (min z μ) (max z μ)) := by
      norm_cast
      rw [Nat.card_Icc, ← eq, rank]
      split_ifs <;> omega
    have total : #(Icc (min z μ) (max z μ)) * ν.mass z ≤ 1 :=
      calc _ = ∑ _w ∈ Icc (min z μ) (max z μ), ν.mass z := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ Icc (min z μ) (max z μ), ν.mass w := sum_le_sum fun _ => h.mass_le
        _ ≤ 1 := (sum_le_sum_of_subset_of_nonneg subset_union_left fun w _ _ => ν.mass_nonneg w).trans_eq
          (ν.sum_mass_of_subset subset_union_right)
    linarith [mul_le_mul_of_nonneg_right many (ν.mass_nonneg z)]
  · simp

/-! ## One trial -/

/-- Pick an interval `[2 ^ i, 2 ^ (i + 1))` with `i ≤ J` and a number `k` in it, and accept with probability `2 ^ i · ν k / 2`. -/
def trial (J : ℕ) (ν : Law ℕ) : Law (Binary ℕ × Bool) :=
  (unif (Fin (J + 1))).bind fun i => (unif (Str i.val)).bind fun ρ =>
    (coin (2 ^ i.val / 2 * ν.mass (2 ^ i.val + num ρ))).map fun accept => (⟨2 ^ i.val + num ρ⟩, accept)

/-- The probability of accepting is indeed a probability. -/
theorem acceptance_mem (light : ∀ k, k * ν.mass k ≤ 2) (i r : ℕ) : 2 ^ i / 2 * ν.mass (2 ^ i + r) ∈ Set.Icc 0 1 := by
  have := light (2 ^ i + r)
  push_cast at this
  exact ⟨mul_nonneg (by positivity) (ν.mass_nonneg _), by linarith [mul_nonneg r.cast_nonneg (ν.mass_nonneg (2 ^ i + r))]⟩

section
variable (light : ∀ k, k * ν.mass k ≤ 2) (support : ν.support ⊆ Ico 1 (2 ^ (J + 1)))
include light support

/-- **A trial accepts each `k` with probability `ν k / (2 (J + 1))`.** -/
theorem ex_trial (φ : Binary ℕ → ℝ) :
    ((trial J ν).ex fun t => if t.2 = true then φ t.1 else 0) = (ν.map Binary.mk).ex φ / (2 * (J + 1)) := by
  have interval (i : ℕ) : ((unif (Str i)).ex fun ρ => 2 ^ i / 2 * ν.mass (2 ^ i + num ρ) * φ ⟨2 ^ i + num ρ⟩) =
      (∑ k ∈ Ico (2 ^ i) (2 ^ (i + 1)), ν.mass k * φ ⟨k⟩) / 2 := by
    simp only [mul_assoc, Law.ex_const_mul]
    rw [ex_num i fun r => ν.mass (2 ^ i + r) * φ ⟨2 ^ i + r⟩, sum_Ico_eq_sum_range, Nat.two_pow_succ, Nat.add_sub_cancel]
    field_simp
  have cover (f : ℕ → ℝ) (J : ℕ) : ∑ i : Fin J, ∑ k ∈ Ico (2 ^ i.val) (2 ^ (i.val + 1)), f k = ∑ k ∈ Ico 1 (2 ^ J), f k := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Fin.sum_univ_castSucc, ← sum_Ico_consecutive f (Nat.one_le_two_pow (n := J)) (Nat.pow_le_pow_right two_pos J.le_succ), ← ih]
      rfl
  simp only [trial, Law.ex_bind, Law.ex_map, ex_coin (acceptance_mem light _ _).1 (acceptance_mem light _ _).2, ite_true,
    Bool.false_eq_true, ite_false, mul_zero, add_zero, zero_add, interval]
  rw [ex_unif, ← sum_div, cover, ν.ex_eq_sum_of_subset support, div_div]
  simp

theorem pr_trial : (trial J ν).pr (·.2 = true) = 1 / (2 * (J + 1)) := by
  simpa only [Law.pr_eq, Law.ex_const] using ex_trial light support fun _ => 1

/-- An accepted number has the law `ν`. -/
theorem trial_cond : ((trial J ν).cond (·.2 = true)).map Prod.fst = ν.map Binary.mk := Law.ext' fun φ => by
  rw [Law.ex_map, Law.ex_cond (by rw [pr_trial light support]; positivity), ex_trial light support, pr_trial light support]
  field_simp

end

/-! ## The running time -/

variable {α : Type} {e : α → Tree} {ν : α → Law ℕ} {μ J n : α → ℕ}

theorem btime_rank (hμ : BTime e μ) (hn : BTime e n) : BTime e fun a => rank (μ a) (n a) := by polytime

theorem btime_unrank (hμ : BTime e μ) (hn : BTime e n) : BTime e fun a => unrank (μ a) (n a) := by polytime

/-- A law on the ranks can be sampled if its probabilities can be computed. -/
theorem approx_of_light (hJ : PTime e J) (light : ∀ a (k : ℕ), k * (ν a).mass k ≤ 2)
    (support : ∀ a, (ν a).support ⊆ Ico 1 (2 ^ (J a + 1)))
    (mass : Approximable (ext e fun _ => Binary ℕ) fun p => (ν p.1).mass p.2.val) : PApprox e fun a => (ν a).map Binary.mk := by
  let code := ext (ext e fun a => Fin (J a + 1)) fun p => Str p.2.val
  have point : BTime code fun p => 2 ^ p.1.2.val + num p.2 := by unfold num code; polytime
  have accept : PApprox code fun p => coin (2 ^ p.1.2.val / 2 * (ν p.1.1).mass (2 ^ p.1.2.val + num p.2)) :=
    approx_coin ((Approximable.rat_mul (q := fun p => 2 ^ p.1.2.val / 2) (by unfold code; polytime)
      (mass.pull (e' := code) (fun p => ⟨p.1.1, ⟨2 ^ p.1.2.val + num p.2⟩⟩) (PTree.self.fst.fst.node point))).congr
        fun _ => by simp) fun _ => acceptance_mem (light _) _ _
  have one : PApprox e fun a => trial (J a) (ν a) :=
    .bind (.unif (.fin hJ)) (.bind (.unif (.str (by ptime))) (accept.map (PTime.pair (PTime.weaken point) .var)))
  refine ((approx_cond (E := fun t => t.2 = true) (J := fun a => 2 * (J a + 1)) (x₀ := (⟨0⟩, false)) one
    (by ptime) (by ptime) fun a => ?_).map
    (f := fun _ => Prod.fst) PTime.var.fst).congr fun a => (trial_cond (light a) (support a)).symm
  rw [pr_trial (light a) (support a)]
  push_cast
  exact (mul_one_div_cancel (by positivity)).ge

theorem approximable_mass_rank (hμ : BTime e μ) (mass : Approximable (ext e fun _ => Binary ℕ) fun p => (ν p.1).mass p.2.val) :
    Approximable (ext e fun _ => Binary ℕ) fun p => ((ν p.1).map (rank (μ p.1))).mass p.2.val := by
  have var : BTime (ext e fun _ => Binary ℕ) fun p => p.2.val := .val .var
  have back := btime_unrank hμ.weaken var
  have value := mass.pull (fun p : Σ _ : α, Binary ℕ => ⟨p.1, ⟨unrank (μ p.1) p.2.val⟩⟩) (ptree_ext.node back)
  exact (value.ite (.eqBinary (btime_rank hμ.weaken back) var)).congr fun _ => mass_rank ..

/-- **A unimodal law on the numbers up to `2 ^ n` can be sampled if its mode and its probabilities can be computed.** -/
theorem approx_of_unimodal (hn : PTime e n) (hμ : BTime e μ) (unimodal : ∀ a, Unimodal (ν a) (μ a))
    (mode : ∀ a, μ a ≤ 2 ^ n a) (support : ∀ a, ∀ z ∈ (ν a).support, z ≤ 2 ^ n a)
    (mass : Approximable (ext e fun _ => Binary ℕ) fun p => (ν p.1).mass p.2.val) : PApprox e fun a => (ν a).map Binary.mk := by
  have few (a : α) : ((ν a).map (rank (μ a))).support ⊆ Ico 1 (2 ^ (n a + 1 + 1)) := fun k hk => by
    obtain ⟨z, hz, eq⟩ := Law.mem_support_map.1 hk
    exact eq ▸ rank_mem (mode a) (support a z hz)
  have ranks := approx_of_light (ν := fun a => (ν a).map (rank (μ a))) (J := fun a => n a + 1) hn.succ
    (fun a => (unimodal a).rank_mul_mass_le) few (approximable_mass_rank hμ mass)
  have back : BTime (ext e fun _ => Binary ℕ) fun p => unrank (μ p.1) p.2.val := btime_unrank hμ.weaken (.val .var)
  have sample := PApprox.map (X := fun _ => Binary ℕ) (Y := fun _ => Binary ℕ) (f := fun a k => ⟨unrank (μ a) k.val⟩) ranks
    (PTime.binaryMk back)
  simpa only [Law.map_map, unrank_rank] using sample

end PermutablePRP.Sampling
