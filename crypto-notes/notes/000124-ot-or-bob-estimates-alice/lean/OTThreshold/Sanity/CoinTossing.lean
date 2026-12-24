import Shared.Probability.Concentration.LittlewoodOfford
import Shared.Probability.Triangular
import OTThreshold.CoinTossing.Views

/-! # Tests of the definition of fair coin tossing

With one message the least bias is `1 / 4`, so an adversary can do what it should and no more. With `R` messages, the
majority of about `R / 2` public coins has bias at most `2 / √R` and needs no assumption. So the bias in Theorem 13.2 is of
the right order. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter Coins

namespace Coins

/-- The sender reveals the next bit of its tape. -/
def reveal (w : View Unit) : Message := [w.tape.getD (w.messages.length / 2) 0 = 1]

/-- The bit in the message that follows the first `k`, or `0` if it never came. -/
def heard (w : View Unit) (k : ℕ) : F2 := if w.messages[k]? = some [true] then 1 else 0

theorem isPPT_revealing (n R : ℕ) {outA outB : View Unit → F2} (hA : Efficient fun _ : ℕ => outA)
    (hB : Efficient fun _ : ℕ => outB) : IsPPT fun _ => (⟨n, R, reveal, reveal, outA, outB⟩ : Protocol F2 F2) :=
  have sends : Efficient fun _ : ℕ => reveal := by unfold reveal; efficient
  ⟨by efficient, by efficient, sends, sends, hA, hB, 1, by simp [reveal]⟩

theorem negligible_of_exact {π : Protocol F2 F2} (exact : π.source.outputs = law fun c : F2 => (c, c)) :
    Negligible fun _ : ℕ => statDist π.source.outputs (law fun c : F2 => (c, c)) := by
  simpa only [exact, statDist_self] using Negligible.zero

/-! ## One message -/

/-- Alice announces a coin. If she does not, Bob tosses his own. -/
def oneMessage : Protocol F2 F2 :=
  ⟨1, 1, reveal, reveal, fun w => w.tape.getD 0 0, fun w => if w.messages = [] then w.tape.getD 0 0 else heard w 0⟩

theorem ex_randomTape_one (φ : Tape → ℝ) : (randomTape 1).ex φ = (φ [0] + φ [1]) / 2 :=
  ((ex_unif_equiv (Equiv.funUnique (Fin 1) F2).symm _).symm.trans (ex_unif_F2 _)).trans (by simp)

theorem fairCoinTossExists_one {ε : ℝ} (le : 1 / 4 ≤ ε) : FairCoinTossExists 1 ε := by
  refine ⟨fun _ => oneMessage, isPPT_revealing 1 1 (by efficient) (by unfold heard; efficient), fun _ => rfl,
    negligible_of_exact (Law.ext' fun φ => .trans ?_ (ex_unif_F2 _).symm), fun A => .of_forall fun κ => ?_⟩
  · simp [Source.outputs, ProtocolWithInputs.ex_views, oneMessage, ex_randomTape_one, ProtocolWithInputs.history, reveal,
      heard]
  suffices |(A.outcome κ oneMessage).ex bitSign| ≤ 1 / 2 by linarith [abs_ex_bitSign (A.outcome κ oneMessage)]
  rw [ex_outcome, Law.ex_comm]
  refine Law.abs_ex_le_const _ fun r => ?_
  obtain party | party : A.party = 0 ∨ A.party = 1 := by omega
  all_goals
    cases h₀ : A.quits κ (r, ⟨(), [0], []⟩) <;> cases h₁ : A.quits κ (r, ⟨(), [1], []⟩) <;>
      simp [ProtocolWithInputs.ex_views, oneMessage, ex_randomTape_one, ProtocolWithInputs.history, reveal, heard, backup,
        own, View.upTo, List.findIdx_cons, party, h₀, h₁] <;> norm_num [abs_le]

/-- Alice knows the outcome before she speaks. She may quit if it is `0`, or if it is `1`, and these two choices lead to
probabilities that are a half apart. -/
theorem le_of_fairCoinTossExists_one {ε : ℝ} : FairCoinTossExists 1 ε → 1 / 4 ≤ ε := by
  rintro ⟨π, ppt, rounds, correct, fair⟩
  have toss : IsCoinToss π 1 := ⟨ppt, rounds, correct⟩
  let A (c : F2) : FailStop := ⟨0, fun _ => 0, fun κ w => (π κ).outA (next (π κ) 0 w.2) = c, by efficient,
    by efficient [ppt.outA.call, (toss.efficient_next 0).call]⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨κ, ⟨zero, one⟩, unbiased, differs⟩ := (((fair (A 0)).and (fair (A 1))).and (toss.nearly_correct hη)).exists
  have independent : (((π κ).views () ()).ex fun v => bitSign ((π κ).outA v.1) * bitSign (backup (π κ) 0 0 v)) ≤ η := by
    refine (le_abs_self _).trans ?_
    simp only [ProtocolWithInputs.ex_views, rounds, ProtocolWithInputs.history, backup, View.upTo, List.take_zero,
      Nat.zero_mod, ite_true, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const, abs_mul] at unbiased ⊢
    exact (mul_le_of_le_one_right (abs_nonneg _) (Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le)).trans unbiased
  have apart : ((A 1).outcome κ (π κ)).ex bitSign - ((A 0).outcome κ (π κ)).ex bitSign =
      ((π κ).views () ()).ex fun v => 1 - differ (π κ) v - bitSign ((π κ).outA v.1) * bitSign (backup (π κ) 0 0 v) := by
    rw [ex_outcome, ex_outcome, ← Law.ex_sub]
    refine Law.ex_congr_support _ fun v hv => ?_
    have knows : (π κ).outA (next (π κ) 0 ((own 0 v).upTo 0)) = (π κ).outA v.1 :=
      (congrArg _ (toss.next_upTo hv one_pos)).trans ((toss.backup_last hv 1).trans (ite_eq_right (by decide)))
    rcases F2.eq_zero_or_one ((π κ).outA v.1) with h | h <;> rcases F2.eq_zero_or_one ((π κ).outB v.2) with h' | h' <;>
      simp [A, rounds, List.findIdx_cons, knows, toss.backup_last hv, differ, h, h'] <;> norm_num <;> ring
  rw [Law.ex_sub, Law.ex_sub, Law.ex_const, Law.ex_bitSign _ fun b => b, Law.ex_bitSign _ fun b => b] at apart
  linarith [(abs_le.1 zero).2, (abs_le.1 one).1]

/-! ## Majority -/

variable {n : ℕ}

/-- The majority of the bits. -/
def vote (c : Str n) : F2 := if 0 ≤ ∑ i, bitSign (c i) then 0 else 1

theorem ex_vote (odd : Odd n) : ((unif (Str n)).ex fun c => bitSign (vote c)) = 0 := by
  have flip (c : Str n) : bitSign (vote (1 + c)) = -bitSign (vote c) := by
    have count (b : F2) : bitSign b = 1 - 2 * (b.val : ℝ) := by
      rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num [ZMod.val_one]
    have no_tie : ∑ i, bitSign (c i) ≠ 0 := fun tie => by
      have : (n : ℝ) = 2 * ∑ i, ((c i).val : ℝ) := by
        simpa [count, Finset.sum_sub_distrib, Finset.mul_sum, sub_eq_zero] using tie
      exact Nat.not_even_iff_odd.2 odd (even_iff_two_dvd.2 ⟨∑ i, (c i).val, mod_cast this⟩)
    rcases no_tie.lt_or_gt with h | h <;> simp [vote, bitSign_add, h.le, not_le.2 h]
  have same := ex_unif_equiv (Equiv.addLeft (1 : Str n)) fun c => bitSign (vote c)
  simp only [Equiv.coe_addLeft, flip, Law.ex_neg] at same
  linarith

/-- Changing one vote matters only if the vote is nearly tied. -/
theorem abs_ex_vote_le {Ω : Type} {μ : Law Ω} {c c' : Ω → Str n} (odd : Odd n) (uniform : μ.map c = unif (Str n))
    (one : ∀ ω, ∃ j : ℕ, ∀ i : Fin n, i ≠ j → c' ω i = c ω i) :
    |μ.ex fun ω => bitSign (vote (c' ω))| ≤ 2 * (1 / √(n + 1)) := by
  have near (ω) : |∑ i, bitSign (c' ω i) - ∑ i, bitSign (c ω i)| ≤ 2 := by
    obtain ⟨j, same⟩ := one ω
    rw [← Finset.sum_sub_distrib]
    by_cases lt : j < n
    · rw [Fintype.sum_eq_single ⟨j, lt⟩ fun i ne => by rw [same i (Fin.val_ne_of_ne ne), sub_self]]
      exact (abs_sub _ _).trans (by norm_num)
    · simp [fun i : Fin n => same i (by omega)]
  have window (x : ℝ) : (μ.pr fun ω => x ≤ ∑ i, bitSign (c ω i) ∧ ∑ i, bitSign (c ω i) < x + 2) ≤ 1 / √(n + 1) := by
    let bits : Bool ≃ F2 := ⟨fun b => if b then 1 else 0, (· = 1), by decide, by decide⟩
    have bound := littlewood_offord_sqrt (ι := Fin n) (fun _ b => bitSign (bits b)) (d := 2) (by norm_num [bits]) x
    rw [Fintype.card_fin] at bound
    exact le_of_eq_of_le ((congrArg (·.pr fun c => x ≤ ∑ i, bitSign (c i) ∧ ∑ i, bitSign (c i) < x + 2) uniform).trans
      (ex_unif_equiv (Equiv.piCongrRight fun _ => bits) _).symm) bound
  have fair : (μ.ex fun ω => bitSign (vote (c ω))) = 0 :=
    (congrArg (·.ex fun c => bitSign (vote c)) uniform).trans (ex_vote odd)
  have up := μ.ex_mono fun ω => show bitSign (vote (c' ω)) ≤ bitSign (vote (c ω)) +
      2 * if -2 ≤ ∑ i, bitSign (c ω i) ∧ ∑ i, bitSign (c ω i) < -2 + 2 then 1 else 0 by
    have := abs_le.1 (near ω)
    simp only [vote, apply_ite bitSign, bitSign_zero, bitSign_one]
    grind
  have down := μ.ex_mono fun ω => show bitSign (vote (c ω)) ≤ bitSign (vote (c' ω)) +
      2 * if 0 ≤ ∑ i, bitSign (c ω i) ∧ ∑ i, bitSign (c ω i) < 0 + 2 then 1 else 0 by
    have := abs_le.1 (near ω)
    simp only [vote, apply_ite bitSign, bitSign_zero, bitSign_one]
    grind
  rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq] at up down
  grw [window] at up down
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The parties reveal their `n` bits in turn. Each public coin is the sum of a bit of Alice's and one of Bob's. -/
def majority (n R : ℕ) : Protocol F2 F2 :=
  ⟨n, R, reveal, reveal, fun w => vote fun i : Fin n => w.tape.getD i 0 + heard w (2 * i + 1),
    fun w => vote fun i : Fin n => w.tape.getD i 0 + heard w (2 * i)⟩

/-- The first `k` messages, if `p` has the tape `b` and the other party has `a`. -/
def revealed (p : Fin 2) (b a : Tape) (k : ℕ) : List Message :=
  (List.range k).map fun j => [(if j % 2 = p.val then b else a).getD (j / 2) 0 = 1]

theorem history_majority (R : ℕ) (r s : Tape) (k : ℕ) : (majority n R).history () () r s k = revealed 0 r s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ProtocolWithInputs.history_succ, ih]
    by_cases even : k % 2 = 0 <;> simp [majority, reveal, revealed, List.range_succ, even]

theorem revealed_swap (r s : Tape) (k : ℕ) : revealed 0 r s k = revealed 1 s r k :=
  List.map_congr_left fun j _ => by rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]

theorem heard_revealed (p : Fin 2) (b : Str n) (a t : Tape) (k : ℕ) (i : Fin n) :
    heard ⟨(), t, revealed p (.ofFn b) a k⟩ (2 * i + p) = if 2 * i.val + p.val < k then b i else 0 := by
  have parity : (2 * i + p.val) % 2 = p.val ∧ (2 * i + p.val) / 2 = i := by omega
  by_cases sent : 2 * i + p.val < k
  · simp only [heard, revealed, List.getElem?_map, List.getElem?_range sent, Option.map_some, parity]
    simp [sent, ← F2.eq_ite]
  · simp [heard, revealed, sent]

/-- What `p` sees at each time, and what the other party outputs if `p` quits then. -/
theorem ex_majority (R : ℕ) (p : Fin 2) (φ : (ℕ → View Unit) → (ℕ → F2) → ℝ) :
    (((majority n R).views () ()).ex fun v => φ (own p v).upTo fun k => backup (majority n R) p k v) =
      (unif (Str n)).ex fun b => (unif (Str n)).ex fun a =>
        φ (fun k => ⟨(), .ofFn b, revealed p (.ofFn b) (.ofFn a) (min k R)⟩)
          fun k => vote fun i => a i + if 2 * i.val + p.val < min k R then b i else 0 := by
  have upTo (t q b a) : (⟨(), t, revealed q b a R⟩ : View Unit).upTo = fun k => ⟨(), t, revealed q b a (min k R)⟩ :=
    funext fun k => by simp [View.upTo, revealed, ← List.map_take]
  have hears := heard_revealed (n := n) p
  simp only [ProtocolWithInputs.ex_views, history_majority, randomTape, law, Law.ex_map]
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · simp_all [own, backup, majority]
  · rw [Law.ex_comm]
    simp_all [own, backup, majority, revealed_swap]

theorem outputs_majority {R : ℕ} (odd : Odd n) (le : 2 * n ≤ R) :
    (majority n R).source.outputs = law fun c : F2 => (c, c) := by
  have alice (a b : Str n) : (majority n R).outA ⟨(), .ofFn a, revealed 0 (.ofFn a) (.ofFn b) R⟩ = vote (a + b) :=
    congrArg vote <| funext fun i => by
      simpa [revealed_swap, show 2 * i.val + 1 < R by omega] using heard_revealed 1 b (.ofFn a) (.ofFn a) R i
  have bob (a b : Str n) : (majority n R).outB ⟨(), .ofFn b, revealed 0 (.ofFn a) (.ofFn b) R⟩ = vote (a + b) :=
    congrArg vote <| funext fun i => by
      simpa [add_comm (a i), show 2 * i.val < R by omega] using heard_revealed 0 a (.ofFn b) (.ofFn b) R i
  refine Law.ext' fun φ => ?_
  have affine (c : F2) : φ (c, c) = (φ (0, 0) + φ (1, 1)) / 2 + bitSign c * ((φ (0, 0) - φ (1, 1)) / 2) := by
    rcases F2.eq_zero_or_one c with rfl | rfl <;> simp only [bitSign_zero, bitSign_one] <;> ring
  calc _ = (unif (Str n)).ex fun a => (unif (Str n)).ex fun b => φ (vote (a + b), vote (a + b)) :=
        Law.ex_congr _ fun a => Law.ex_congr _ fun b => congrArg φ <| by
          simp only [history_majority]
          exact congrArg₂ Prod.mk (alice a b) (bob a b)
    _ = (unif (Str n)).ex fun c => φ (vote c, vote c) :=
        (Law.ex_congr _ fun a => ex_unif_equiv (Equiv.addLeft a) fun c => φ (vote c, vote c)).trans (Law.ex_const ..)
    _ = _ := by
        rw [Law.ex_congr _ fun c => affine (vote c), Law.ex_add, Law.ex_mul_const, ex_vote odd, zero_mul, add_zero]
        exact (Law.ex_const ..).trans (ex_unif_F2 fun c => φ (c, c)).symm

/-- A party that quits at time `τ` has seen the coins up to number `τ / 2`, and it changes the last of them at most. The
later ones are fair whether it takes part or not. -/
theorem bias_majority {R : ℕ} (odd : Odd n) (le : 2 * n ≤ R) (A : FailStop) (κ : ℕ) :
    |(A.outcome κ (majority n R)).pr (· = 1) - 1 / 2| ≤ 1 / √(n + 1) := by
  refine le_of_mul_le_mul_left ?_ two_pos
  rw [← abs_ex_bitSign, ex_outcome, Law.ex_comm]
  refine Law.abs_ex_le_const _ fun r => ?_
  let time (w : ℕ → View Unit) := (List.range R).findIdx fun k => k % 2 = A.party.val && A.quits κ (r, w k)
  refine (congrArg _ (ex_majority R A.party fun w out => bitSign (out (time w)))).trans_le
    (Law.abs_ex_le_const _ fun b => ?_)
  let τ (a : Str n) := time fun k => ⟨(), .ofFn b, revealed A.party (.ofFn b) (.ofFn a) (min k R)⟩
  -- Whether it is still there at coin `i` depends only on the earlier coins.
  have stopping (i : Fin n) {a a' : Str n} (same : ∀ j : Fin n, j.val < i → a j = a' j) (late : 2 * i ≤ τ a) :
      2 * i ≤ τ a' :=
    List.le_findIdx_of_not (by simp; omega) fun k lt => by
      have seen : revealed A.party (.ofFn b) (.ofFn a) (min k R) = revealed A.party (.ofFn b) (.ofFn a') (min k R) :=
        List.map_congr_left fun j hj => by
          have early : j / 2 < i := by have := List.mem_range.1 hj; omega
          split_ifs <;> simp [early.trans i.2, same ⟨j / 2, early.trans i.2⟩ early]
      simpa only [List.getElem_range, seen] using List.not_of_lt_findIdx (lt.trans_le late)
  refine abs_ex_vote_le odd (law_triangular_add Fin.val (g := fun a i => if 2 * i ≤ τ a then b i else 0) fun i a a' same =>
    if_congr ⟨stopping i same, stopping i fun j lt => (same j lt).symm⟩ rfl rfl) fun a => ⟨τ a / 2, fun i ne => ?_⟩
  exact congrArg (a i + ·) (if_congr (show 2 * i.val + A.party.val < min (τ a) R ↔ 2 * i ≤ τ a by omega) rfl rfl)

end Coins

/-- An adversary may also stay to the end. -/
def Sanity.neverQuits : FailStop := ⟨0, fun _ => 0, fun _ _ => false, by efficient, by efficient⟩

/-- The other party then outputs what it does in an honest execution. -/
theorem Sanity.outcome_neverQuits (κ : ℕ) (π : Protocol F2 F2) :
    Sanity.neverQuits.outcome κ π = π.source.outputs.map Prod.snd := Law.ext' fun φ => by
  have last : (List.range π.rounds).findIdx (fun _ => false) = π.rounds :=
    (List.findIdx_eq_length.2 fun _ _ => rfl).trans List.length_range
  simp [ex_outcome, Sanity.neverQuits, last, Source.outputs, ProtocolWithInputs.ex_views, backup, View.upTo,
    ProtocolWithInputs.take_history]

/-- With one message, the least bias is exactly `1 / 4`. -/
theorem Sanity.fairCoinTossExists_one_iff (ε : ℝ) : FairCoinTossExists 1 ε ↔ 1 / 4 ≤ ε :=
  ⟨le_of_fairCoinTossExists_one, fairCoinTossExists_one⟩

/-- A bias of `2 / √R` needs no assumption. -/
theorem Sanity.fairCoinTossExists_sqrt {R : ℕ} (pos : 0 < R) : FairCoinTossExists R (2 / √R) := by
  obtain rfl | two := (Nat.one_le_of_lt pos).eq_or_lt
  · exact fairCoinTossExists_one (by norm_num)
  obtain ⟨n, odd, le, large⟩ : ∃ n, Odd n ∧ 2 * n ≤ R ∧ R ≤ 2 ^ 2 * (n + 1) := ⟨_, ⟨(R - 2) / 4, rfl⟩, by omega⟩
  refine ⟨fun _ => majority n R, isPPT_revealing n R ?_ ?_, fun _ => rfl, negligible_of_exact (outputs_majority odd le),
    fun A => .of_forall fun κ => (bias_majority odd le A κ).trans ?_⟩
  iterate 2 (unfold heard; efficient [ptime_table (vote (n := n))])
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)), one_mul, Real.sqrt_le_iff,
    mul_pow, Real.sq_sqrt (by positivity)]
  exact ⟨by positivity, mod_cast large⟩

end OTThreshold
