import AdviceCollisions.ClassicalBounds.Finding
import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Concentration.Jensen

/-!
# Trading advice for earlier runs (Section 3.1)

This is the standard method. We guess the advice and make `k` runs, so that the guess costs only a factor of two for each. A run
then has no advice, but it may know everything that the earlier runs have seen. The proofs for classical queries can afford that.

The shared library has this method for the worst that the earlier runs could have seen. For two blocks we must also be able to
disregard what they see only with probability `ε ^ k`.
-/

noncomputable section
namespace AdviceCollisions.ClassicalBounds
open Finset Cryptography
variable {X V Ω Z α : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [Nonempty V] {k t : ℕ} {ε : ℝ}
  {P Exceptional : Finset (X × V) → Prop} {coins : Law Ω}

/-- Once the answers `τ` are fixed, an algorithm sees only old answers and new uniform ones. -/
theorem HardToFind.pr_given_le {τ : List (X × V)} (hard : HardToFind t (fun new => P (τ.toFinset ∪ new)) ε)
    (grows : ∀ G G', G ⊆ G' → P G → P G') (possible : Possible (unif (X → V)) τ) {D : QueryAlg X V α} (queries : D.AtMost t) :
    ((given (unif (X → V)) τ).pr fun H => P (seen D H)) ≤ ε := by
  rw [unif_fun] at possible ⊢
  obtain ⟨H₀, occurs, agrees⟩ := possible
  rw [given_pi occurs agrees, Law.pr_map, ← Law.iid, ← unif_fun]
  -- Let every query go to a fresh random function, whose answer is ignored if the query is old.
  have asks := queries.subst (c := 1) fun x => (QueryAlg.atMost_query x).map fun v => if x ∈ τ.map Prod.fst then H₀ x else v
  refine (Law.pr_mono _ fun H => grows _ _ fun e mem => ?_).trans (hard (asks.mono (mul_one t).le))
  obtain ⟨asked, answer⟩ := mem_seen.1 mem
  split_ifs at answer with old
  · obtain ⟨e', listed, same⟩ := List.mem_map.1 old
    obtain rfl : e' = e := Prod.ext same (by rw [← agrees e' listed, same, answer])
    exact mem_union_left _ (List.mem_toFinset.2 listed)
  · refine mem_union_right _ (mem_seen.2 ⟨?_, answer⟩)
    simpa only [QueryAlg.asked_subst, QueryAlg.run_map, QueryAlg.run_query, QueryAlg.asked_map, QueryAlg.asked_query,
      List.flatMap_singleton'] using asked

/-- A run wins with probability at most `ε`, whichever `n` answers are fixed, unless they are exceptional. -/
def HardGiven (n : ℕ) (Exceptional : Finset (X × V) → Prop) (coins : Law Ω) (wins : Ω → (X → V) → Prop) (ε : ℝ) : Prop :=
  ∀ τ, Possible (unif (X → V)) τ → #τ.toFinset ≤ n → ¬Exceptional τ.toFinset →
    (coins.ex fun ω => (given (unif (X → V)) τ).pr (wins ω)) ≤ ε

/-- One more run multiplies the probability of winning them all by `ε`, unless the earlier runs saw something exceptional. -/
theorem one_more_run {wins : Ω → (X → V) → Prop} {δ : ℝ} (queries : ∀ ω, HasQueries (wins ω) t)
    (rare : HardToFind (k * t) Exceptional δ) (hard : HardGiven (k * t) Exceptional coins wins ε) (nonneg : 0 ≤ ε) {i : ℕ}
    (le : i ≤ k) : ((unif (X → V)).ex fun H => coins.pr (wins · H) ^ (i + 1)) ≤
      ((unif (X → V)).ex fun H => coins.pr (wins · H) ^ i) * ε + δ := by
  classical
  have power (H : X → V) : coins.pr (wins · H) ^ i = (coins.iid (Fin i)).ex fun ω => if ∀ j, wins (ω j) H then 1 else 0 := by
    rw [← Law.pr_eq, coins.pr_iid_forall (wins · H), Fintype.card_fin]
  simp only [pow_succ, power, ← Law.ex_mul_const]
  rw [Law.ex_comm, Law.ex_comm (unif _), ← Law.ex_const (coins.iid (Fin i)) δ, ← Law.ex_add]
  refine Law.ex_mono _ fun ω => ?_
  obtain ⟨earlier, cheap, runs⟩ := (HasQueries.pi fun j => queries (ω j)).mono (n := k * t)
    (by simpa using Nat.mul_le_mul_right t le)
  have resample := earlier.ex_given_trace (unif _) fun won _ H => (if ∀ j, won j then 1 else 0) * coins.pr (wins · H)
  simp only [runs] at resample
  refine le_trans ?_ (add_le_add le_rfl (rare cheap))
  rw [resample, Law.pr_eq, ← Law.ex_add]
  refine Law.ex_mono_support _ fun H occurs => ?_
  split_ifs with won exceptional
  · exact Law.ex_le_const _ fun H' => by linarith [coins.pr_le_one (wins · H')]
  · simp only [one_mul, add_zero]
    exact (Law.ex_comm _ _ _).trans_le (hard _ ⟨H, occurs, earlier.agrees_trace H⟩ (card_seen_le cheap H) exceptional)
  all_goals simp

/-- **Advice of `k` bits is worth no more than `k` earlier runs,** up to a factor of four. -/
theorem guess_advice [Fintype Z] {wins : Z → Ω → (X → V) → Prop} (short : Fintype.card Z ≤ 2 ^ k) (hk : k ≠ 0)
    (queries : ∀ z ω, HasQueries (wins z ω) t) (rare : HardToFind (k * t) Exceptional (ε ^ k))
    (hard : ∀ z, HardGiven (k * t) Exceptional coins (wins z) ε) (nonneg : 0 ≤ ε) (advice : (X → V) → Z) :
    ((unif (X → V)).ex fun H => coins.pr (wins (advice H) · H)) ≤ 4 * ε := by
  rcases le_total 1 ε with trivial | le_one
  · exact Law.ex_le_const _ fun H => (coins.pr_le_one _).trans (by linarith)
  have all_win (z : Z) {i : ℕ} (le : i ≤ k) : ((unif (X → V)).ex fun H => coins.pr (wins z · H) ^ i) ≤ (2 * ε) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have exceptions : ε ^ k ≤ (2 * ε) ^ i * ε :=
        (pow_le_pow_of_le_one nonneg le_one le).trans (by rw [pow_succ]; gcongr; linarith)
      rw [pow_succ (2 * ε)]
      linarith [one_more_run (queries z) rare (hard z) nonneg (i.le_succ.trans le),
        mul_le_mul_of_nonneg_right (ih (by omega)) nonneg]
  refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
  calc _ ≤ (unif (X → V)).ex fun H => coins.pr (wins (advice H) · H) ^ k := Law.jensen_pow _ (fun _ _ => Law.pr_nonneg _ _) _
    _ ≤ (unif (X → V)).ex fun H => ∑ z, coins.pr (wins z · H) ^ k := Law.ex_mono _ fun H =>
        single_le_sum (f := fun z => coins.pr (wins z · H) ^ k) (fun _ _ => pow_nonneg (Law.pr_nonneg _ _) _) (mem_univ _)
    _ ≤ ∑ _z : Z, (2 * ε) ^ k := (Law.ex_sum _ _ _).trans_le (sum_le_sum fun z _ => all_win z le_rfl)
    _ ≤ 2 ^ k * (2 * ε) ^ k := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast short) (by positivity)
    _ = _ := by rw [← mul_pow, show 2 * (2 * ε) = 4 * ε by ring]

end AdviceCollisions.ClassicalBounds
