import OneQuantumParty.Separation.Stage
import OneQuantumParty.Separation.Sequences

/-!
# The black-box separation (Corollary 11.2)

We carry out the stages one after another, and pass to the limit. No later stage disturbs what a protocol or the
reduction could see before it. So the adversary succeeds for infinitely many security parameters, and yet the reduction
fails.
-/

noncomputable section
namespace OneQuantumParty
open Filter Finset Shared Cryptography Separation

/-- The stages yield a function and an adversary who breaks the protocol without helping the reduction. -/
theorem Separation.Spacing.exists_counterexample {P : ProtocolFamily} {R : P.Reduction} (S : Spacing R) {c' ε : ℕ → ℝ}
    {loss : ℕ → ℕ} (poly : PolyBounded loss) (small : Negligible ε)
    (stages : ∀ᶠ m in atTop, ∀ f A, ∃ H g, S.IsStage c' loss ε m f A H g) :
    ∃ f A, (∃ᶠ κ in atTop, c' κ ≤ guesses P f κ (A κ)) ∧ Negligible (R.inverts f A) := by
  -- The lengths of the tables.
  obtain ⟨m₀, stages⟩ := eventually_atTop.1 stages
  let m (i : ℕ) : ℕ := Nat.rec m₀ (fun _ => S.next) i
  have m_mono : StrictMono m := strictMono_nat_of_lt_succ fun i => (S.le_κ (m i)).trans_lt (S.κ_lt (m i))
  have κ_mono : StrictMono fun i => S.κ (m (i + 1)) := strictMono_nat_of_lt_succ fun i => (S.κ_lt _).trans_le (S.le_κ _)
  -- The function and the adversary after `i` stages.
  choose H g stage using fun i => stages (m i) (m_mono.monotone i.zero_le)
  let after (i : ℕ) : LengthPreserving × P.Adversary :=
    Nat.rec (fun _ x => x, fun _ _ => 0) (fun i s => (splice s.1 (H i s.1 s.2), Function.update s.2 _ (g i s.1 s.2))) i
  replace stage (i) := stage i (after i).1 (after i).2
  -- Their limits.
  obtain ⟨f, hf⟩ := exists_limit (fun i => (after i).1) (b := fun i => m (i + 1))
    (fun _ _ h => m_mono (Nat.succ_lt_succ h)) fun i _ h => splice_of_lt (after i).1 (H i _ _) h
  obtain ⟨A, hA⟩ := exists_limit (fun i => (after i).2) κ_mono fun i _ h => Function.update_of_ne h.ne ..
  refine ⟨f, A, frequently_atTop.2 fun i => ⟨_, κ_mono.id_le i, ?_⟩, ?_⟩
  · -- The adversary wins for the security parameter of stage `i`.
    have same : A (S.κ (m (i + 1))) = g i (after i).1 (after i).2 :=
      (hA (i + 1) _ (κ_mono i.lt_succ_self)).trans (Function.update_self ..)
    rw [guesses, prob_congr P fun ℓ h => hf (i + 1) ℓ (h.trans_lt (S.protocol_lt _)), same]
    exact (stage i).wins
  · -- The risk on the lengths of one table is small on average when it is chosen, and is settled by the next stage.
    refine negligible_of_blocks (b := fun i => m (i + 1)) (fun _ _ h => m_mono (Nat.succ_lt_succ h)) S.next_poly
      (fun _ => rfl) (small.poly_mul poly) fun i ℓ long short => ?_
    have unseen {k} (h : k ≤ R.size ℓ) : k < S.κ (m (i + 2)) := h.trans_lt (S.reduction_lt _ ℓ short)
    calc |R.inverts f A ℓ| = R.inverts f A ℓ := abs_of_nonneg (inverts_nonneg ..)
      _ = R.inverts (after (i + 2)).1 (after (i + 1)).2 ℓ :=
        inverts_congr R (fun k h => hf (i + 2) k ((unseen h).trans (S.κ_lt _)))
          (hf (i + 2) ℓ (short.trans (m_mono (i + 2).lt_succ_self))) fun k h => hA (i + 1) k (unseen h)
      _ ≤ S.risk (m (i + 1)) (after (i + 2)).1 (after (i + 1)).2 :=
        single_le_sum (f := R.inverts _ _) (fun _ _ => inverts_nonneg ..) (mem_Ico.2 ⟨long, short⟩)
      _ ≤ loss (m (i + 1)) * S.meanRisk (m (i + 1)) (after (i + 1)).1 (after (i + 1)).2 := (stage (i + 1)).settles
      _ ≤ loss (m (i + 1)) * ε (m (i + 1)) := mul_le_mul_of_nonneg_left (stage i).safe (Nat.cast_nonneg _)

/-- **Corollary 11.2.** -/
theorem black_box_separation : BlackBoxSeparation := by
  intro c c' ⟨d, gap⟩ P R classical construction
  obtain ⟨S⟩ := nonempty_spacing R
  obtain ⟨T, N, hT, hN, broken⟩ := eventually_oftenBroken P construction.correct gap classical
  obtain ⟨loss, ε, poly, small, stages⟩ := S.eventually_exists_stage hT hN broken
  obtain ⟨f, A, wins, oneWay⟩ := S.exists_counterexample poly small stages
  exact construction.secure f A wins oneWay

end OneQuantumParty
