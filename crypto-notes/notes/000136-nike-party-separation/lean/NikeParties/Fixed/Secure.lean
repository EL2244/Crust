import NikeParties.Fixed.Concentration
import NikeParties.Fixed.Session

/-!
# Security for `k` parties (Section 7.2)

Lemma 7.1 turns inequality (7.1) into a bound for all but a tiny fraction of the oracles. The results here concern one
distinguisher, and the fraction is small enough for a union bound over all distinguishers of its size.
-/

noncomputable section

namespace NikeParties

open Cryptography (QueryAlg Possible given)
open Cryptography.QueryAlg

variable {k n L S : ℕ} {Ω : Type}

/-- How much more often `D` accepts a session of Protocol 5.4 than uniform strings. -/
def sessionGap (k n : ℕ) (T : Table) (D : Session k → Law Bool) : ℝ :=
  ((realSession k n T).bind D).pr (· = true) - ((uniformSession k n).bind D).pr (· = true)

namespace Fixed

/-- The repeated experiment: run `D` on the session with the private keys `x`, whose key party `i` obtains, and then
on the strings `s`. -/
def tryBoth (i : Fin k) (D : Session k → Alg Bool) (x : Fin k → Word) (s : Session k) : Alg (Bool × Bool) :=
  (each fun j => query (.pub (x j))).bind fun y => (query (.key (x i) (Finset.univ.image y))).bind fun z =>
    (D (y, z)).bind fun real => (D s).map (real, ·)

theorem run_tryBoth (i : Fin k) (D : Session k → Alg Bool) (x : Fin k → Word) (s : Session k) (T : Table) :
    (tryBoth i D x s).run T.answer = ((D (T.session x)).run T.answer, (D s).run T.answer) := by
  simp [tryBoth, Table.answer, Table.session]

theorem atMost_tryBoth (i : Fin k) {D : Session k → Alg Bool} (few : ∀ s, (D s).AtMost S) (hS : k < S)
    (x : Fin k → Word) (s : Session k) : (tryBoth i D x s).AtMost (3 * S) :=
  ((atMost_each_const fun _ => atMost_query (n := 0) _).bind fun _ => (atMost_query (n := 0) _).bind fun _ =>
    (few _).bind fun _ => (few s).map _).mono (by omega)

/-- Under a partial oracle no larger than what `4S³` repetitions can reveal, the mean gap is at most `1 / S`. -/
theorem abs_ex_gap_le_of_spares (hk : 1 ≤ k) (hS : 128 * k ≤ S) (hn : S ^ 6 ≤ 2 ^ n) (hL : n ≤ L) {P : View}
    (hP : Possible (randomTable k L) P) (short : P.length ≤ 24 * S ^ 4) {D : Session k → QueryAlg Point Word Bool}
    (spares : SparesSession D) (few : ∀ s, (D s).AtMost (S * 2)) :
    |(given (randomTable k L) P).ex fun T : Table => sessionGap k n T fun s => .pure ((D s).run T)| ≤ 1 / S := by
  have grows (e : ℕ) : S ≤ S ^ (e + 1) := Nat.le_self_pow e.succ_ne_zero S
  have n1 : 1 ≤ n := Nat.pos_of_ne_zero fun zero => by
    have := (grows 5).trans (zero ▸ hn)
    omega
  have small : (k * (k + 2 * (P.length + S) + 1) / 2 ^ n : ℝ) ≤ 1 / S := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (by omega)), one_mul]
    have : k * (k + 2 * (P.length + S) + 1) * S ≤ 2 ^ n :=
      calc _ ≤ k * (128 * S ^ 4) * S := by have : S ≤ S ^ 4 := grows 3; gcongr; omega
        _ = 128 * k * S ^ 5 := by ring
        _ ≤ S * S ^ 5 := by gcongr
        _ ≤ 2 ^ n := (pow_succ' S 5).ge.trans hn
    exact_mod_cast this
  have accept := pr_real_le_pr_uniform_of_spares hk n1 hL hP spares few true
  have reject := pr_real_le_pr_uniform_of_spares hk n1 hL hP spares few false
  simp only [← Bool.not_eq_true, Law.pr_not, Law.ex_sub, Law.ex_const] at accept reject
  simp only [sessionGap, Law.bind_pure_comp, Law.pr_map, Law.ex_sub]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The same for an attacker that queries the oracle. -/
theorem abs_ex_gap_le (hk : 1 ≤ k) (hS : 128 * k ≤ S) (hn : S ^ 6 ≤ 2 ^ n) (hL : n ≤ L) {P : View}
    (hP : Possible (randomTable k L) P) (short : P.length ≤ 24 * S ^ 4) {D : Session k → Alg Bool}
    (few : ∀ s, (D s).AtMost S) :
    |(given (randomTable k L) P).ex fun T : Table => sessionGap k n T fun s => .pure ((D s).run T.answer)| ≤ 1 / S := by
  simpa only [run_byPoints] using
    abs_ex_gap_le_of_spares hk hS hn hL hP short (sparesSession_byPoints D) fun s => atMost_byPoints (few s)

/-- Lemma 7.1, applied to the gap with the sign `σ`. -/
theorem pr_signed_gap_le (hk : 1 ≤ k) (hS : 128 * k ≤ S) (hn : S ^ 6 ≤ 2 ^ n) (hL : n ≤ L) (coins : Law Ω)
    (D : Session k → Ω → Alg Bool) (few : ∀ s ω, (D s ω).AtMost S) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ((randomTable k L).pr fun T =>
      σ * (sessionGap k n T fun s => coins.map fun ω => (D s ω).run T.answer) ≤ -2 * (1 / S)) ≤ 1 / 4 ^ S := by
  have S0 : 0 < S := by omega
  have : NeZero (4 * S ^ 3) := ⟨by positivity⟩
  let all := coins.prod (((randomWord n).iid (Fin k)).prod (uniformSession k n))
  let M (_ : View) (w : Ω × (Fin k → Word) × Session k) := tryBoth ⟨0, hk⟩ (D · w.1) w.2.1 w.2.2
  let value (b : Bool) : ℝ := if b = true then 1 else 0
  let score (b : Bool × Bool) : ℝ := σ * (value b.1 - value b.2)
  have mean (P : View) (T : Table) : meanScore all M score P T =
      coins.ex fun ω => σ * sessionGap k n T fun s => .pure ((D s ω).run T.answer) := by
    simp only [meanScore, all, M, score, run_tryBoth, Law.ex_prod, Law.ex_const_mul, Law.ex_sub, Law.ex_const,
      sessionGap, realSession, Law.pr_eq, Law.ex_bind, Law.ex_map, Law.ex_pure]
    rfl
  have fair (P : View) (hP : Possible (randomTable k L) P) (short : P.length ≤ 4 * S ^ 3 * (3 * S * 2)) :
      -(1 / S) ≤ (given (randomTable k L) P).ex (meanScore all M score P) := by
    rw [funext (mean P), Law.ex_comm]
    refine coins.const_le_ex fun ω => ?_
    have := abs_le.1 (abs_ex_gap_le hk hS hn hL hP (short.trans_eq (by ring)) (few · ω))
    rw [Law.ex_const_mul]
    rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
  have bounded (a b) : score a - score b ≤ 2 := by
    simp only [score, value]
    rcases hσ with rfl | rfl <;> split_ifs <;> norm_num
  have cheap (P w) : (M P w).AtMost (3 * S) := atMost_tryBoth _ (few · w.1) (by omega) _ _
  have rare := concentration (γ := 1 / S) (4 * S ^ 3) cheap bounded two_pos (by positivity) fair
  refine le_trans (Law.pr_mono _ fun T h => ?_) (rare.trans (exp_neg_two_mul_le (le_of_eq ?_)))
  · simp only [mean, Law.ex_const, Law.ex_const_mul]
    refine le_of_eq_of_le (congrArg _ ?_) h
    simp only [sessionGap, Law.ex_sub]
    exact congrArg₂ _ (coins.ex_comm (realSession k n T) _) (coins.ex_comm (uniformSession k n) _)
  · push_cast
    field_simp
    norm_num

end Fixed

/-- **Proposition 7.2,** for one distinguisher with `S ≤ 2 ^ (n / 6)` queries. -/
theorem pr_sessionGap_ge (hk : 1 ≤ k) (hS : 128 * k ≤ S) (hn : S ^ 6 ≤ 2 ^ n) (hL : n ≤ L) (coins : Law Ω)
    (D : Session k → Ω → Alg Bool) (few : ∀ s ω, (D s ω).AtMost S) :
    ((randomTable k L).pr fun T => 2 / S ≤ |sessionGap k n T fun s => coins.map fun ω => (D s ω).run T.answer|) ≤
      2 / 4 ^ S := by
  refine (Law.pr_le_add _ fun T h => ?_).trans <| (add_le_add
    (Fixed.pr_signed_gap_le hk hS hn hL coins D few (.inr rfl))
    (Fixed.pr_signed_gap_le hk hS hn hL coins D few (.inl rfl))).trans_eq (by ring)
  rw [div_eq_mul_one_div] at h
  exact (le_abs.1 h).imp (fun _ => by linarith) fun _ => by linarith

end NikeParties
