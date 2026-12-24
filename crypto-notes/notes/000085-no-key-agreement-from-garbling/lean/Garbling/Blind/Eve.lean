import Garbling.Blind.Eve.Averaging

/-!
# The real oracle can serve the requests (Appendix A.6)

The attack by requests asks for the output that a circuit would have on Eve's overwritten copy of the table, but the
oracle runs circuits on the true one. So Eve repeats the attack with fresh coins. If the input of a circuit changes from
one iteration to another, then `Reveal` gives her the circuit, and she can run it herself. If it stays the same, then
the run was fixed before the present coins were tossed, and is unlikely to read an overwritten entry.

The paper proves this together with the rest of its simulation. Here it is a statement about any attack by requests, and
uses nothing about the ideal execution.

* `Eve/Algorithm` and `Eve/Serving` define the eavesdropper and bound her cost.
* `Eve/Unguessable` and `Eve/Closure` show that the oracle runs at most `n` circuits for her (Lemma A.25).
* `Eve/Iterations` shows that an iteration in which it runs no new one is served correctly (Lemma A.26).
* `Eve/Coins` and `Eve/Averaging` conclude that a random one of `n²` iterations nearly always is.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical Eve

/-- An eavesdropper breaks the conversation if no test prefers Alice's key to hers. -/
theorem Eve.broken_of_gap {σ : Setting} {ι : Type} {cost : ℕ} {δ : ℝ} (hn : σ.n ≤ σ.L) (hL : cost ≤ σ.L) (coins : Law ι)
    (E : ι → List σ.C.Msg → QueryAlg EveQuery Answer σ.C.Key)
    (cheap : ∀ i tr, (E i tr).CostsAtMost EveQuery.length cost)
    (h : ∀ T, (coins.ex fun i => (executions σ).ex fun ω =>
      σ.gap T (outcomeOf ω) ((E i (outcomeOf ω).1).run (eveOracle σ.F ω.1))) ≤ δ) : σ.C.Broken .blind σ.F cost δ := by
  refine ⟨σ.L, hn, hL, fun tr => .sample coins fun i => .after (E i tr) .ret,
    fun tr i _ => RandAlg.costsAtMost_after (n := 0) (cheap i tr) fun _ => trivial, close_of_pr_le fun T => ?_⟩
  have := h T
  rw [Law.ex_comm] at this
  simp only [Setting.gap, Law.ex_sub, Law.ex_const] at this
  simp only [RandAlg.run, RandAlg.run_after]
  exact sub_le_iff_le_add'.1 this

/-- Bad luck has probability `O(1 / n)`, if the threshold for large shapes is high enough for Eve's cost. -/
theorem Eve.exists_lucky : ∃ c : ℕ, ∀ (σ : Setting) (cost : ℕ), 0 < σ.n → σ.n ≤ cost → σ.n * cost ≤ σ.x ^ 10 →
    ∀ fs, (executions σ).pr (Unlucky cost fs) ≤ c / σ.n := by
  obtain ⟨c, collision⟩ := pr_collision_le
  refine ⟨c + 3, fun σ cost hn big hx fs => ?_⟩
  have := σ.x_pos
  rw [Nat.cast_add, add_div]
  refine (pr_unlucky_le cost fs).trans (add_le_add ((collision _ _ _ σ.x_pos).trans ?_) ?_)
  · gcongr
    exact_mod_cast (Nat.le_mul_of_pos_right _ (hn.trans_le big)).trans hx
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast calc (2 * σ.n + cost) * σ.n ≤ 3 * cost * σ.n := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (σ.n * cost) := by ring
      _ ≤ 3 * σ.x ^ 18 := Nat.mul_le_mul_left _ (hx.trans (Nat.pow_le_pow_right σ.x_pos (by decide)))

/-- **An attack by requests, with a budget of `v` values, gives an attack on the real oracle.** The loss grows by
`O(1 / n)`. The three terms of the cost pay for the small garblings, for the requests of `n²` iterations, and for trying
`Reveal` on every two values. -/
theorem broken_of_requests : ∃ c : ℕ, ∀ (σ : Setting) (v cost : ℕ) (δ : ℝ), 0 < σ.n → 0 < σ.Λ → 0 < v →
    σ.BrokenByRequests (v * σ.Λ) δ → c * (σ.x ^ 7 + σ.n ^ 3 * (v * σ.Λ) + σ.n ^ 5 * v ^ 2) ≤ cost → cost ≤ σ.L →
    σ.n * cost ≤ σ.x ^ 10 → σ.C.Broken .blind σ.F cost (δ + c / σ.n) := by
  obtain ⟨c₁, small⟩ := cost_smallQueries
  obtain ⟨c₂, lucky⟩ := exists_lucky
  refine ⟨c₁ + 2 * c₂ + 2, fun σ v cost δ hn hΛ hv broken enough hL hx => ?_⟩
  replace enough : totalCost σ v ≤ cost := by
    rw [Nat.add_assoc (σ.x ^ 7), Nat.mul_add] at enough
    exact (Nat.add_le_add ((small _).trans (Nat.mul_le_mul_right _ (by omega)))
      (Nat.mul_le_mul_right _ (by omega))).trans enough
  have big : σ.n ≤ cost := by
    have : σ.n ≤ σ.n ^ 3 * (v * σ.Λ) :=
      (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hv hΛ))
    unfold totalCost at enough; omega
  -- Eve draws the strategies of a random number of iterations, and performs them.
  obtain ⟨ν, breaks⟩ := exists_strategies broken
  refine broken_of_gap (big.trans hL) hL (coins hn ν) (attack cost) (fun _ _ => QueryAlg.costsAtMost_cutOff _ _ _ _)
    fun T => (ex_coins_le hΛ enough breaks (lucky σ cost hn big hx) hn T).trans ?_
  exact (le_add_of_nonneg_right (show (0 : ℝ) ≤ c₁ / σ.n by positivity)).trans_eq (by push_cast; ring)

end Garbling.Blind
