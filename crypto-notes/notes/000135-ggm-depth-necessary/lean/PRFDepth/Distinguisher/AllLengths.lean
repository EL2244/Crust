import PRFDepth.Distinguisher.Thresholds
import PRFDepth.Background.Compactness
/-!
# One oracle and one distinguisher for all lengths

The paper adds up infinitely many error terms under a product measure and fixes a point where the sum is small. We do the
same for finitely many terms at a time, and pass to a limit by compactness.
-/
noncomputable section
namespace PRFDepth
open Cryptography Filter Finset

variable {m r w l : ℕ → ℕ} {G : Construction m} {ι : Type}

/-- What is asked of the pair `(f, T)`. It has to reject random pairs at the parameters in `long`, and for each `i` to hold
the reduction `R i` at the length `k i` to the advantage `ε i`. The error terms have small sums. -/
structure Budget (V : ∀ n, Scoring G n) (long : ℕ → Prop) (R : ι → Reduction G.prgGame (pseudorandomness m)) (k : ι → ℕ)
    (ε : ι → ℝ) where
  δ : ℕ → ℝ
  S : ι → ℕ
  β : ι → ℝ
  δ_pos : ∀ n, 0 < δ n
  ε_pos : ∀ i, 0 < ε i
  sound : ∀ n, long n → (V n).Sound (δ n)
  blind : ∀ i, Blind V (R i) (k i) (S i) (β i)
  sum_δ : ∀ N : Finset ℕ, (∀ n ∈ N, long n) → ∑ n ∈ N, δ n ≤ 1 / 8
  sum_β : ∀ I : Finset ι, ∑ i ∈ I, (2 * S i + 1) * β i / ε i ^ 2 ≤ 1 / 8

variable {V : ∀ n, Scoring G n} {long : ℕ → Prop} {R : ι → Reduction G.prgGame (pseudorandomness m)} {k : ι → ℕ} {ε : ι → ℝ}

/-- Finitely many of the demands can be met, by averaging. -/
theorem Budget.exists_pair_finite (B : Budget V long R k ε) (N : Finset ℕ) (hN : ∀ n ∈ N, long n) (I : Finset ι) :
    ∃ f T, G.AcceptsOutputs f T ∧ (∀ n ∈ N, acceptance T n ≤ 1 / 2) ∧ ∀ i ∈ I, |(R i).advantage f T (k i)| ≤ ε i := by
  obtain ⟨L, rejects, useless⟩ :=
    (((eventually_all_finset N).2 fun n hn => ex_acceptance_le (B.sound n (hN n hn)) (B.δ_pos n)).and
      ((eventually_all_finset I).2 fun i _ => ex_advantage_sq_le (B.blind i))).exists
  let X (p : Oracle m × G.prgGame.Adversary) := ∑ n ∈ N, acceptance p.2 n
  let Y (p : Oracle m × G.prgGame.Adversary) := ∑ i ∈ I, (R i).advantage p.1 p.2 (k i) ^ 2 / ε i ^ 2
  have meanX : (randomPair V L).ex X ≤ 2 * ∑ n ∈ N, B.δ n := by
    rw [Law.ex_sum, mul_sum]
    exact sum_le_sum rejects
  have meanY : (randomPair V L).ex Y ≤ 4 * ∑ i ∈ I, (2 * B.S i + 1) * B.β i / ε i ^ 2 := by
    rw [Law.ex_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [Law.ex_div_const, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (useless i hi) (sq_nonneg _)
  obtain ⟨p, mem, small⟩ := (randomPair V L).exists_mem_le_ex fun p => 2 * X p + Y p
  rw [Law.ex_add, Law.ex_const_mul] at small
  have total : 2 * X p + Y p ≤ 1 := by linarith [B.sum_δ N hN, B.sum_β I]
  have termX (n : ℕ) (_ : n ∈ N) : 0 ≤ acceptance p.2 n := Law.pr_nonneg ..
  have termY (i : ι) (_ : i ∈ I) : 0 ≤ (R i).advantage p.1 p.2 (k i) ^ 2 / ε i ^ 2 := by positivity
  refine ⟨p.1, p.2, randomPair_acceptsOutputs mem, fun n hn => ?_, fun i hi => ?_⟩
  · linarith [(single_le_sum termX hn : _ ≤ X p), (sum_nonneg termY : 0 ≤ Y p)]
  · refine abs_le_of_sq_le_sq ((div_le_one (pow_pos (B.ε_pos i) 2)).1 ?_) (B.ε_pos i).le
    linarith [(single_le_sum termY hi : _ ≤ Y p), (sum_nonneg termX : 0 ≤ X p)]

/-- **All the demands can be met at once**, since each of them reads only finitely many answers. -/
theorem Budget.exists_pair (B : Budget V long R k ε) (hG : G.Within r w l) :
    ∃ f T, G.AcceptsOutputs f T ∧ (∀ n, long n → acceptance T n ≤ 1 / 2) ∧ ∀ i, |(R i).advantage f T (k i)| ≤ ε i := by
  classical
  choose f T accepts rejects useless using fun D : Finset ℕ × Finset ι =>
    B.exists_pair_finite (D.1.filter long) (fun n hn => (mem_filter.1 hn).2) D.2
  have (q : G.prgGame.Call) : Finite (G.prgGame.Answer q) := by cases q <;> infer_instance
  obtain ⟨O, limit⟩ := exists_limit_point atTop fun D => G.prgGame.answers (f D) (T D)
  obtain ⟨f', T', rfl⟩ : ∃ f' T', G.prgGame.answers f' T' = O :=
    ⟨fun p => O (.oracle p), fun n u => O (.adversary n u), funext fun q => by cases q <;> rfl⟩
  replace limit (L : ℕ) := limit _ (G.prgGame.finite_calls L)
  refine ⟨f', T', fun n seed c => ?_, fun n hn => ?_, fun i => ?_⟩
  · obtain ⟨D, agree⟩ := (limit (n + l n)).exists
    have output : G.eval n (f D) seed c = G.eval n f' seed c :=
      (hG n seed c).dependsOn fun p (hp : p.1 ≤ l n) => agree (.oracle p) (le_add_left hp : p.1 ≤ n + l n)
    rw [← output]
    exact (agree (.adversary n _) (Nat.le_add_right n _)).symm.trans (accepts D n seed c)
  · obtain ⟨D, large, agree⟩ := (limit n).forall_exists_of_atTop ({n}, ∅)
    have same : T D n = T' n := funext fun u => agree (.adversary n u) (le_refl n)
    rw [acceptance, ← same]
    exact rejects D n (mem_filter.2 ⟨large.1 (mem_singleton_self n), hn⟩)
  · obtain ⟨-, L, within⟩ := B.blind i
    obtain ⟨D, large, agree⟩ := (limit (k i + L)).forall_exists_of_atTop (∅, {i})
    rw [← (R i).advantage_congr (fun c y => (within c y).mono le_rfl le_rfl fun q hq => le_add_left hq.1)
      (Nat.le_add_right ..) agree]
    exact useless D i (large.2 (mem_singleton_self i))

end PRFDepth
