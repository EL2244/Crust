import Vrf.Math.Numeric.Exp
/-! # Gaussian tails

The terms `g k = exp (-c (u + k)²)` obey `g (k + 1) = g k · r k` and `r (k + 1) = r k · q`, with `r k = exp (-c (2 (u + k) + 1))`
and `q = exp (-2 c)`. The terms from `n` on sum to at most `g n/(1 - r n)`. -/
noncomputable section
namespace Vrf.Numeric
open Real Finset

/-- The tail `∑ exp (-c y²)` over `y = u, u + 1, …`. -/
def tail (c u : ℝ) : ℝ := ∑' k : ℕ, exp (-(c * (u + k) ^ 2))
theorem term_le {c u : ℝ} (hc : 0 ≤ c) (k : ℕ) : exp (-(c * (u + k) ^ 2)) ≤ exp (-(c * u ^ 2)) * exp (-(c * (2 * u + 1))) ^ k := by
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  have : (k : ℝ) ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  nlinarith [mul_le_mul_of_nonneg_left this hc]
theorem summable_tail {c : ℝ} (hc : 0 < c) (u : ℝ) : Summable fun k : ℕ => exp (-(c * (u + k) ^ 2)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-u)
  refine (summable_nat_add_iff n).1 (.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun k => ?_)
    ((summable_geometric_of_lt_one (exp_pos (-(c * (2 * (u + n) + 1)))).le (exp_lt_one_iff.2 ?_)).mul_left (exp (-(c * (u + n) ^ 2)))))
  · convert term_le (u := u + n) hc.le k using 5; push_cast; ring
  · nlinarith
theorem tail_nonneg (c u : ℝ) : 0 ≤ tail c u := tsum_nonneg fun _ => (exp_pos _).le
theorem tail_succ {c : ℝ} (hc : 0 < c) (u : ℝ) : tail c u = exp (-(c * u ^ 2)) + tail c (u + 1) := by
  rw [tail, (summable_tail hc u).tsum_eq_zero_add, tail]
  congr 1
  · simp
  · exact tsum_congr fun k => by push_cast; ring_nf
theorem tail_le {c u : ℝ} (hc : 0 ≤ c) (h : exp (-(c * (2 * u + 1))) < 1) :
    tail c u ≤ exp (-(c * u ^ 2)) / (1 - exp (-(c * (2 * u + 1)))) := by
  have g := (hasSum_geometric_of_lt_one (exp_pos _).le h).mul_left (exp (-(c * u ^ 2)))
  have c0 : 0 < c := hc.lt_of_ne (by rintro rfl; simp at h)
  exact hasSum_le (term_le hc) (summable_tail c0 u).hasSum g
theorem tail_anti {c : ℝ} (hc : 0 < c) (u : ℝ) : Antitone fun n : ℕ => tail c (u + n) :=
  antitone_nat_of_succ_le fun n => by
    rw [tail_succ hc (u + n), Nat.cast_succ, add_assoc]; linarith [exp_pos (-(c * (u + n) ^ 2))]
/-- The sum over all integers `y` of `exp (-c (y - u)²)`. -/
theorem hasSum_int {c : ℝ} (hc : 0 < c) (u : ℝ) : HasSum (fun y : ℤ => exp (-(c * (y - u) ^ 2))) (tail c (-u) + tail c (u + 1)) := by
  refine .of_nat_of_neg_add_one ?_ ?_
  · convert (summable_tail hc (-u)).hasSum using 5 <;> first | rfl | (push_cast; ring)
  · convert (summable_tail hc (u + 1)).hasSum using 4 <;> first | rfl | (push_cast; ring)

namespace I
/-- The first term, the first ratio and the ratio of ratios. -/
def start {α : Type} (p : ℕ) (c u : I) (k : I → I → I → α) : α := now c fun c => now u fun u =>
  now (exp p (neg (mul p c (pow p u 2)))) fun g => now (exp p (neg (mul p c (add (add u u) (int p 1))))) fun r =>
    now (exp p (neg (add c c))) fun q => k g r q
/-- Adds `n` terms to `s`, and then the bound on the rest. -/
def tailAux (p : ℕ) (q : I) (n : ℕ) : I → I → I → Option I := n.rec
  (fun g r s => now (sub (int p 1) r) fun d => cond (ltZ 0 d.lo) (some (add s (hull ⟨0, 0⟩ (div p g d)))) none)
  fun _ ih g r s => now (add s g) fun s => now (mul p g r) fun g => now (mul p r q) fun r => ih g r s
/-- An enclosure of `tail c u` from `n` terms. -/
def tail (p : ℕ) (c u : I) (n : ℕ) : Option I := now c fun c =>
  cond (ltZ 0 c.lo) (start p c u fun g r q => tailAux p q n g r ⟨0, 0⟩) none

variable {p : ℕ} {a b g r q s t : I} {c u x : ℝ}
theorem start_spec {α : Type} (ha : a.Mem p c) (hb : b.Mem p u) (k : I → I → I → α) : ∃ g r q, start p a b k = k g r q ∧
    g.Mem p (rexp (-(c * u ^ 2))) ∧ r.Mem p (rexp (-(c * (2 * u + 1)))) ∧ q.Mem p (rexp (-(2 * c))) :=
  ⟨_, _, _, by simp only [start, now_eq]; rfl, (ha.mul (hb.pow 2)).neg.exp,
    by simpa [two_mul] using (ha.mul ((hb.add hb).add (mem_int p 1))).neg.exp, by simpa only [two_mul] using (ha.add ha).neg.exp⟩
theorem Mem.nextTerm (hg : g.Mem p (rexp (-(c * u ^ 2)))) (hr : r.Mem p (rexp (-(c * (2 * u + 1))))) :
    (I.mul p g r).Mem p (rexp (-(c * (u + 1) ^ 2))) := by
  convert hg.mul hr using 1; rw [← exp_add]; ring_nf
theorem Mem.nextRatio (hr : r.Mem p (rexp (-(c * (2 * u + 1))))) (hq : q.Mem p (rexp (-(2 * c)))) :
    (I.mul p r q).Mem p (rexp (-(c * (2 * (u + 1) + 1)))) := by
  convert hr.mul hq using 1; rw [← exp_add]; ring_nf
theorem mem_zero (p : ℕ) : (⟨0, 0⟩ : I).Mem p 0 := by simp [Mem]
theorem mem_tailAux (hc : 0 < c) (hq : q.Mem p (rexp (-(2 * c)))) : ∀ (n : ℕ) {g r s : I} {u x : ℝ},
    g.Mem p (rexp (-(c * u ^ 2))) → r.Mem p (rexp (-(c * (2 * u + 1)))) → s.Mem p x → tailAux p q n g r s = some t →
      t.Mem p (x + Numeric.tail c u)
  | 0, g, r, s, u, x, hg, hr, hs, e => by
    simp only [tailAux, Nat.rec_zero, now_eq, ltZ_eq, Bool.cond_eq_ite, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨h, rfl⟩ := e
    have d := (mem_int p 1).sub hr
    rw [Int.cast_one] at d
    exact hs.add ((mem_zero p).hull (hg.div d h) (tail_nonneg _ _) (tail_le hc.le (sub_pos.1 (d.pos h))))
  | n + 1, g, r, s, u, x, hg, hr, hs, e => by
    rw [tail_succ hc, ← add_assoc]
    exact mem_tailAux hc hq n (hg.nextTerm hr) (hr.nextRatio hq) (hs.add hg) (by simpa only [tailAux, now_eq] using e)
theorem mem_tail (ha : a.Mem p c) (hb : b.Mem p u) {n : ℕ} (e : tail p a b n = some t) : t.Mem p (Numeric.tail c u) := by
  simp only [tail, now_eq, ltZ_eq, Bool.cond_eq_ite, decide_eq_true_eq, Option.ite_none_right_eq_some] at e
  obtain ⟨g, r, q, e', hg, hr, hq⟩ := start_spec ha hb fun g r q => tailAux p q n g r ⟨0, 0⟩
  simpa using mem_tailAux (ha.pos e.1) hq n hg hr (mem_zero p) (e'.symm.trans e.2)
end I
end Vrf.Numeric
