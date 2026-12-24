import KeysThatCompose.Walk.FairCoins

/-!
# From a lead to a key

Suppose that one run leaves Alice with a noticeable lead in guessing Bob's bit. The parties make many runs on one public
input and vote. This gives key agreement if Eve has no such lead. It even does so if she merely lacks it on a noticeable
fraction of the public inputs: the parties then XOR the results for many inputs, so that a successful Eve would have to
succeed on almost all of them (Section 4).
-/

noncomputable section
namespace KeysThatCompose.Walk
open Complexity Cryptography Filter

section
variable {W V : Type} {μ : Law W} {run : W → Law (Outcome V)}

/-- Coins do not help Eve. -/
theorem KeepsSecret.random [Bits W] [Bits V] {S : ℕ} {ε : ℝ} (h : KeepsSecret μ run S ε) {T : W × V → Law F2}
    (hT : HasRandomCirc T S) : (μ.ex fun w => edge (run w) fun v => T (w, v)) ≤ ε := by
  obtain ⟨r, -, g, circ, eq⟩ := hT
  have average (w : W) : (edge (run w) fun v => T (w, v)) =
      (unif (Str r)).ex fun ρ => edge (run w) fun v => .pure (g ((w, v), ρ)) := by
    simp only [edge, eq, Law.ex_sub, Law.ex_const]
    rw [Law.ex_comm]
    rfl
  rw [μ.ex_congr average, Law.ex_comm]
  exact Law.ex_le_const _ fun ρ => h (fun p => g (p, ρ)) (circ.comp_proj (by fun_prop))

/-- With a lead of `1 / q`, more than `n q²` runs bring the error down to `e⁻ⁿ`. -/
theorem ex_disagreement_vote_le {n q : ℕ} (pos : 0 < q) :
    (μ.ex fun w => disagreement (vote (run w) (n * q ^ 2 + 1))) ≤
      Real.exp (-n) + μ.pr fun w => 1 / 2 - 1 / q < disagreement (run w) := by
  refine μ.ex_le_add_pr (Real.exp_pos _).le (fun _ => Law.pr_le_one _ _) fun w lead => ?_
  refine (disagreement_vote _ _ (by positivity) (not_lt.1 lead)).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have positive : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  rw [div_pow, one_pow, mul_one_div, le_div_iff₀ positive]
  push_cast
  linarith [mul_nonneg n.cast_nonneg positive.le]

end

variable {L : Level} [Robust L] {W V : ℕ → Type} {run : ∀ n, W n → Law (Outcome (V n))} {μ : ∀ n, Law (W n)}
  {R q : ℕ → ℕ}

theorem vote_is_correct (pos : ∀ n, 0 < q n)
    (lead : L fun n _ ε => ((μ n).pr fun w => 1 / 2 - 1 / q n < disagreement (run n w)) ≤ ε) :
    L fun n _ ε => ((μ n).ex fun w => disagreement (vote (run n w) (n * q n ^ 2 + 1))) ≤ ε :=
  have tail : L fun n _ ε => Real.exp (-n) ≤ ε := Robust.of_le_exp 1 one_pos (.of_forall fun n => by simp)
  Robust.error_le (Robust.error_add tail lead) (.of_forall fun n => ex_disagreement_vote_le (pos n))

variable [∀ n, Bits (W n)] [∀ n, Coded (W n)] [∀ n, Coded (Idx (W n))] [∀ n, Bits (V n)] [∀ n, Coded (V n)]
  [∀ n, Coded (Idx (V n))]

/-- An eavesdropper on the vote gives one circuit that does about `1 / N` as well against a single run, on every public
input. The circuit simulates the other runs. -/
theorem exists_predictor {N : ℕ → ℕ} (hN : PTime enc N) (simulate : PApprox (ext enc W) fun p => run p.1 p.2)
    (hW : PSpace enc W) (hV : PSpace enc V) :
    ∃ gates, PBound enc gates ∧ ∀ n S (E : W n × (Fin (N n + 1) → V n × F2) → F2), HasCirc E S →
      ∃ T : W n × V n → Law F2, HasRandomCirc T (S + gates n) ∧ ∀ w,
        (edge (vote (run n w) (N n + 1)) fun view => .pure (E (w, view))) ≤
          (N n + 1 : ℕ) * ((edge (run n w) fun v => T (w, v)) + 1 / 2 ^ n) := by
  obtain ⟨s, hs, near⟩ := exists_nearCirc (e := enc) (k := fun n => n)
    (f := fun n (p : W n × V n) => ((unif (Fin (N n + 1))).bind fun i => embed (run n p.1) (N n + 1) i p.2).map
      fun r => ((p.1, r.1), r.2)) (by unfold embed flipped announced; ptime) .self (by ptime) (by ptime)
  refine ⟨fun n => s n + 1, hs.add (.const 1), fun n S E hE => ?_⟩
  obtain ⟨T, circ, close⟩ := (near n).bind <|
    hasRandomCirc_pure ((hE.comp_proj IsProj.id.fst).op (· + ·) (IsProj.id.snd.hasCirc (s := 0)))
  refine ⟨T, circ.mono (by dsimp only; omega), fun w => ?_⟩
  rw [edge_vote_eq_mul (run n w) fun view => E (w, view)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have better := (run n w).ex_mono fun r => (close (w, r.1)).symm.pr_le (· = r.2.1)
  rw [Law.ex_add, Law.ex_const] at better
  rw [edge, edge, sub_add_eq_add_sub]
  exact sub_le_sub_right better _

/-- **Key agreement from a lead that Eve does not share.** -/
theorem keyAgreement_of_lead (h : Realization R run) (even : ∀ n, R n % 2 = 0)
    (simulate : PApprox (ext enc W) fun p => run p.1 p.2) (hμ : PApprox enc μ) (hW : PSpace enc W) (hV : PSpace enc V)
    (hq : PTime enc q) (pos : ∀ n, 0 < q n)
    (lead : L fun n _ ε => ((μ n).pr fun w => 1 / 2 - 1 / q n < disagreement (run n w)) ≤ ε)
    (secret : L fun n => KeepsSecret (μ n) (run n)) : KeyAgreementIn (fun n => R n + 1) L := by
  obtain ⟨gates, few, predictor⟩ := exists_predictor (N := fun n => n * q n ^ 2) (by ptime) simulate hW hV
  refine (h.withVote even (by ptime)).keyAgreement (fun _ => Nat.succ_pos _) hμ hW (vote_is_correct pos lead) ?_
  refine reduce_with_loss secret (by monotonic) (by monotonic) few (fun n => (n * q n ^ 2 + 1) * 2)
    (.mul (by ptime) (.const 2))
    (.of_forall fun n S ε tiny _ secret E hE => ?_)
  obtain ⟨T, circ, le⟩ := predictor n S E hE
  refine ((μ n).ex_mono le).trans ?_
  rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, Nat.cast_mul _ 2, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [secret.random circ]) (Nat.cast_nonneg _)

/-- **Key agreement from a lead that Eve lacks on a fraction `1 / k` of the public inputs.** -/
theorem keyAgreement_of_occasional_lead {k : ℕ → ℕ} (h : Realization R run) (even : ∀ n, R n % 2 = 0)
    (simulate : PApprox (ext enc W) fun p => run p.1 p.2) (hμ : PApprox enc μ) (hW : PSpace enc W) (hV : PSpace enc V)
    (hq : PTime enc q) (pos : ∀ n, 0 < q n) (hk : PTime enc k) (large : ∀ᶠ n in atTop, 0 < k n)
    (lead : L fun n _ ε => ((μ n).pr fun w => 1 / 2 - 1 / q n < disagreement (run n w)) ≤ ε)
    (secret : L fun n S ε => ∀ T : W n × V n → Law F2, HasRandomCirc T S →
      1 / k n ≤ (μ n).pr fun w => (edge (run n w) fun v => T (w, v)) ≤ ε) : KeyAgreementIn (fun n => R n + 1) L := by
  obtain ⟨gates, few, predictor⟩ := exists_predictor (N := fun n => n * q n ^ 2) (by ptime) simulate hW hV
  refine (h.withVote even (by ptime)).keyAgreement_of_weak (q := fun n => k n * 4) (fun _ => Nat.succ_pos _) hμ hW
    (by ptime) (large.mono fun _ _ => by omega) (vote_is_correct pos lead) ?_
  refine reduce_with_loss secret
    (fun _ _ _ _ _ h hS hε T hT => (h T (hT.mono hS)).trans (Law.pr_mono _ fun _ le => le.trans hε))
    (fun _ _ _ _ _ h hS _ => h.mono hS le_rfl) few (fun n => (n * q n ^ 2 + 1) * 8) (.mul (by ptime) (.const 8))
    (.of_forall fun n S ε tiny small secret E hE => ?_)
  obtain ⟨T, circ, le⟩ := predictor n S E hE
  rw [Nat.cast_mul _ 8, Nat.cast_ofNat] at small
  -- On an input where the predictor fails, Eve is wrong at least one time in four.
  have bound (w : W n) : (edge (vote (run n w) (n * q n ^ 2 + 1)) fun view => .pure (E (w, view))) ≤
      if (edge (run n w) fun v => T (w, v)) ≤ ε then 1 / 4 else 1 / 2 := by
    split_ifs with fails
    · linarith [le w, mul_le_mul_of_nonneg_left (add_le_add fails tiny) (Nat.cast_nonneg (α := ℝ) (n * q n ^ 2 + 1))]
    · rw [edge_pure _ fun view => E (w, view)]
      exact (sub_le_sub_right (Law.pr_le_one _ _) _).trans (by norm_num)
  refine ((μ n).ex_mono bound).trans ?_
  rw [Law.ex_ite, Nat.cast_mul, Nat.cast_ofNat, ← div_div]
  linarith [secret T circ]

end KeysThatCompose.Walk
