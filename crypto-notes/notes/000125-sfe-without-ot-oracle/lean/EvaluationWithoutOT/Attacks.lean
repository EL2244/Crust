import EvaluationWithoutOT.Attacks.KeyAgreement
import EvaluationWithoutOT.Attacks.Transfer
import EvaluationWithoutOT.Attacks.CoinTossing
import EvaluationWithoutOT.Sessions.Attackable
import EvaluationWithoutOT.OneOracle.Efficient
import EvaluationWithoutOT.Statements

/-!
# What records rule out

An insider's record breaks OT, an eavesdropper's final record also breaks key agreement, and a growing record also
biases every coin. Each of these attacks works on average over the oracle. Once it has been carried over to one fixed
oracle, it gives the corresponding impossibility.
-/

namespace EvaluationWithoutOT
open Filter Shared

section
variable {Addr Req Ans : Type} {S : ℕ → Service Addr Req Ans} {allowed : Set (Query Req)}

/-- The last value of a growing record is a final record. -/
theorem Records.final (h : Records S allowed HasGrowingRecord) : Records S allowed HasFinalRecord :=
  h.imp fun _ h => ⟨h.1, fun t μ known source => (h.2 t μ known source).final⟩

/-- Whatever an eavesdropper can do, a party can. -/
theorem Records.insider (h : Records S allowed HasFinalRecord) : Records S allowed HasInsiderRecord :=
  h.imp fun _ h => ⟨h.1, fun t μ known source => (h.2 t μ known source).insider⟩

/-- A protocol of size `t` is a dialogue of `moves t` moves, so a record of polynomial cost gives an attack of
polynomial cost. -/
private theorem Records.attackable {kind} {G : Goal} (h : Records S allowed kind) (gen : ∀ k, .gen k ∈ allowed)
    (attack : ∀ {μ ok ok' all t q} {π : QueryProtocol (Query Req) (Answer Ans) Bool}, kind μ ok (moves t) ok' q →
      π.Within ok t → ok.Nonempty → ok ⊆ all → ok' ⊆ all → G.OnAverage μ π all (attackCost t q)) :
    Attackable S allowed G := by
  obtain ⟨q, hq, records⟩ := h
  refine ⟨fun t => attackCost t (q (moves t)), by unfold attackCost moves; fun_prop, fun t μ known source π hπ => ?_⟩
  have le : t ≤ moves t := by have := le_moves t; omega
  have sub : allowed ∩ cheap S t ⊆ allowed ∩ cheap S (moves t) := fun _ h => ⟨h.1, Nat.le_trans h.2 le⟩
  have cost : q (moves t) ≤ attackCost t (q (moves t)) ∧ moves t ≤ attackCost t (q (moves t)) := by
    unfold attackCost; omega
  exact attack (records (moves t) μ known (source.mono cost.1))
    ⟨hπ.rounds, hπ.length, fun p v => (hπ.say p v).mono sub le_rfl, fun p v => (hπ.output p v).mono sub le_rfl⟩
    ⟨.gen ⟨0, false, 0⟩, gen _, Nat.zero_le _⟩ (fun _ h => Nat.le_trans h.2 cost.2) fun _ h => Nat.le_trans h cost.1

/-! A party that has nothing to ask makes a dummy query to `gen`. -/

theorem Records.attack_transfer (h : Records S allowed HasInsiderRecord) (gen : ∀ k, .gen k ∈ allowed) :
    Attackable S allowed breakTransfer :=
  h.attackable gen HasInsiderRecord.attack

theorem Records.attack_agreement (h : Records S allowed HasFinalRecord) (gen : ∀ k, .gen k ∈ allowed) :
    Attackable S allowed breakAgreement :=
  h.attackable gen HasFinalRecord.attack

theorem Records.attack_coin (h : Records S allowed HasGrowingRecord) (gen : ∀ k, .gen k ∈ allowed) :
    Attackable S allowed biasCoin :=
  h.attackable gen HasGrowingRecord.attack

end

/-! ## Relative to one oracle -/

theorem OftenNegligible.exists_lt {ε : ℕ → ℝ} {δ : ℝ} (h : OftenNegligible ε) (pos : 0 < δ) : ∃ κ, ε κ < δ := by
  obtain ⟨κ, le, lt⟩ := ((h 1).and_eventually (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const pos)).exists
  exact ⟨κ, le.trans_lt (by rwa [pow_one])⟩

variable {O₁ O : Oracle}

theorem Goal.Reached.not_isOT (h : breakTransfer.Reached O₁ O) (m : Model) (P : ℕ → Protocol Bool)
    (hP : Protocol.IsEfficient m O₁ P) : ¬IsOT m O P := fun secure => by
  obtain ⟨A, efficient, met⟩ := h m P hP
  obtain ⟨κ, small⟩ :=
    (secure _ _ (efficient.index 0).adversary (efficient.index 1).adversary).exists_lt (δ := 1 / 12) (by norm_num)
  exact small.not_ge (met κ)

theorem Goal.Reached.noOT (h : breakTransfer.Reached O O) : NoOT O := h.not_isOT

theorem Goal.Reached.noKeyAgreement (h : breakAgreement.Reached O O) : NoKeyAgreement O := fun m P hP secure => by
  obtain ⟨A, efficient, met⟩ := h m P hP
  obtain ⟨κ, small⟩ := (secure _ (efficient.index 0).messages.adversary).exists_lt (δ := 1 / 8) (by norm_num)
  exact small.not_ge (met κ)

theorem Goal.Reached.noFairCoin (h : biasCoin.Reached O O) : NoFairCoin O := fun m P hP tosses => by
  obtain ⟨A, efficient, met⟩ := h m P hP
  refine ⟨fun _ s κ v => A κ (s.toNat, v), fun _ s => efficient.index s.toNat, ?_⟩
  obtain ⟨c, few⟩ := polyBounded_iff_eventually.1 ((PolyBounded.const 4000).mul (Efficient.polyBounded hP.rounds))
  filter_upwards [tosses.rounds_pos, few, (tosses c).eventually_le_const one_pos] with κ pos few close
  refine met κ pos (statDist_le_iff.1 ((le_div_iff₀' (by positivity)).2 (le_trans ?_ close)))
  exact mul_le_mul_of_nonneg_right (mod_cast few) (statDist_nonneg ..)

end EvaluationWithoutOT
