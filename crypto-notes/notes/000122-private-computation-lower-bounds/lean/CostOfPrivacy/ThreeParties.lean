import CostOfPrivacy.Statements
import CostOfPrivacy.ThreeParties.Scarce
import CostOfPrivacy.ThreeParties.FromProtocols
import CostOfPrivacy.ThreeParties.PrefixFree

/-!
# Three parties need 7n bits (Section 9)

Triangles in the graph of transcripts are executions (`Triangles`), so a sampled graph describes entries of `f`
(`Graph`). For a random `f` they must be scarce, which makes Δ at least about `2 n` (`Scarce`). Privacy adds the
input bits that the parties must not learn (`Delta`), and entropy is a lower bound on length (`PrefixFree`).
-/

namespace CostOfPrivacy

open Filter ThreeParties
open Real (logb)

/-- Proposition 9.4, for protocols. -/
theorem ThreeParties.triangles_are_scarce_of_protocol :
    AlmostAll₂ fun n f => ∀ (M : Type) (π : Protocol 3 n Unit M) (h : π.ComputesForCarol f),
      (ofProtocol h).P.pr ((ofProtocol h).Δ · ≤ 2 * n - 18 * logb 2 n) ≤ 7 / n :=
  ((almostAll_nondegenerate.and almostAll_balanced).and triangles_are_scarce).mono
    (.of_forall fun _ _ ⟨⟨hf, hb⟩, scarce⟩ _ _ h => scarce hf hb _ (ofProtocol h))

/-- Alice's and Bob's edges have about `5 n` bits of entropy, and Carol's about `4 n`. -/
theorem ThreeParties.edge_entropies : AlmostAll₂ fun n f => ∀ (V : Type) (S : System f V),
    5 * n - 19 * logb 2 n ≤ S.H (edge 0) ∧ 5 * n - 19 * logb 2 n ≤ S.H (edge 1) ∧
      4 * n - 19 * logb 2 n ≤ S.H (edge 2) := by
  refine ((almostAll_nondegenerate.and almostAll_balanced).and triangles_are_scarce).mono ?_
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, 23 ≤ logb 2 n ∧ 18 * logb 2 n ≤ 2 * n)]
    with n ⟨large, small⟩ f ⟨⟨hf, hb⟩, scarce⟩ V S
  have seldom := (le_div_iff₀ (by linarith)).1 (scarce hf hb V S)
  have mean : 2 * n - 18 * logb 2 n - 17 ≤ S.P.ex S.Δ := by
    refine le_trans ?_ (S.le_ex_Δ (Δ₀ n))
    have := mul_nonneg (S.P.pr_nonneg (S.Δ · ≤ Δ₀ n)) (Real.logb_two_natCast_nonneg n)
    generalize S.P.pr (S.Δ · ≤ Δ₀ n) = p at *
    rw [Δ₀]; linarith
  obtain ⟨alice, bob, carol⟩ := S.ex_Δ_add_le_H hf hb
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem 9.2.** -/
theorem three_party_entropy : ThreePartyEntropy := by
  refine ⟨29, edge_entropies.mono (.of_forall fun n f edges M π h => ?_)⟩
  replace edges := edges _ (ofProtocol h)
  have alice : _ ≤ π.H fun e => (π.channel e 0 2, π.channel e 0 1) := edges.1
  have bob : _ ≤ π.H fun e => (π.channel e 0 1, π.channel e 1 2) := edges.2.1
  have carol : _ ≤ π.H fun e => (π.channel e 1 2, π.channel e 0 2) := edges.2.2
  have swap (X Y : π.Execution → List (M × M)) : π.H (fun e => (X e, Y e)) = π.H fun e => (Y e, X e) :=
    Law.entropy_pair_comm _ X Y
  have split (X Y : π.Execution → List (M × M)) : π.H (fun e => (X e, Y e)) ≤ π.H X + π.H Y :=
    Law.entropy_pair_le _ X Y
  rw [swap] at alice carol
  have := Real.logb_two_natCast_nonneg n
  -- In the sum of the three edges, every channel is counted twice.
  exact ⟨by linarith, by linarith, by linarith,
    by linarith [alice.trans (split _ _), bob.trans (split _ _), carol.trans (split _ _)]⟩

/-- **Corollary 9.6(a).** -/
theorem three_party_bits : ThreePartyBits := by
  obtain ⟨C, entropy⟩ := three_party_entropy
  refine ⟨C, (entropy.and almostAll_balanced).mono (.of_forall fun n f ⟨entropy, hb⟩ π h free x => ?_)⟩
  have anyInput (j) : π.H (transcripts π · j) = ((π.plainRun x).map (transcripts π · j)).entropy :=
    congrArg Law.entropy <|
      ((unif _).bind_congr fun x' => (ofProtocol h).map_channel_eq hb j x' x).trans (Law.bind_const _ _)
  exact (entropy _ π h).2.2.2.trans <|
    (add_le_add (add_le_add (anyInput 2).le (anyInput 1).le) (anyInput 0).le).trans (entropy_le_bitsSent free x)

/-- **Corollary 9.6(c).** -/
theorem tailored_correlation_bound : TailoredCorrelationBound := by
  refine ⟨20, edge_entropies.mono ?_⟩
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, 2 ≤ logb 2 n)] with n large f edges R D ⟨M, π, h⟩
  linarith [(edges _ (ofShares h)).2.2, H_ofShares_le h]

end CostOfPrivacy
