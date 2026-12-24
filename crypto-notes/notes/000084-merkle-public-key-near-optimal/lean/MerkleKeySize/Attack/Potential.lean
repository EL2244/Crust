import MerkleKeySize.Attack.States

/-!
# What the public key says about the oracle (Lemma 4.1)

The potential `Φ` measures how much a person who knows Alice's coins can still learn from the public key about the
unrecorded part of the oracle. It starts at no more than the length of the public key. Of this quantity, one run of an
algorithm notices an amount `Δ`, and uses that amount up.

Both are defined here for fixed coins of Alice and then averaged, which by the chain rule gives the paper's `Φ` and `Δ`.
-/

noncomputable section
namespace MerkleKeySize.KEM
open Cryptography Record Real

variable {PK CT Key α : Type} {E : KEM PK CT Key}

namespace State
variable (σ : E.State) (Z : Law (QueryAlg E.Point E.Value α))

/-- The potential `Φ(σ)`. -/
def potential : ℝ := σ.coins.ex fun r => σ.record.surprise (σ.Yields r)

/-- The amount `Δ(σ, Z)` that a run of `Z` notices. -/
def noticed : ℝ := Z.ex fun A => σ.coins.ex fun r => σ.record.noticed (σ.Yields r) A

theorem potential_nonneg : 0 ≤ σ.potential := Law.ex_nonneg _ _ fun _ => surprise_nonneg ..

theorem noticed_nonneg : 0 ≤ σ.noticed Z :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Record.noticed_nonneg ..

/-- The potential is `KL(P_σ ‖ π_σ × U_σ)`, as in the paper. -/
theorem potential_eq_klDiv : σ.potential = klDiv σ.posterior (σ.coins.prod σ.record.oracles) := by
  have twoStep : σ.posterior = σ.coins.bind fun r => (σ.record.oracles.cond (σ.Yields r)).map (r, ·) :=
    Law.ext' σ.ex_posterior
  rw [twoStep, Law.prod, klDiv_twoStep (Finset.Subset.refl _) fun _ _ => Law.support_cond_subset _ _, klDiv_self, zero_add]
  exact Law.ex_congr_support _ fun r hr => (klDiv_cond_self (σ.pr_yields_pos hr)).symm

/-- **Lemma 4.1, one step:** a run uses up what it notices. -/
theorem noticed_add_ex_next_potential : σ.noticed Z + (σ.next Z).ex potential = σ.potential := by
  have next : (σ.next Z).ex potential =
      Z.ex fun A => σ.coins.ex fun r => (σ.record.view (σ.Yields r) A).ex (·.surprise (σ.Yields r)) :=
    (σ.ex_next_posterior Z fun pk L w => L.surprise fun O => E.publicKey (w.1, O) = pk).trans
      (Z.ex_congr fun A => σ.ex_posterior _)
  rw [next, noticed, ← Z.ex_const σ.potential]
  simp only [← Law.ex_add]
  exact Z.ex_congr fun A => Law.ex_congr_support _ fun r hr => (surprise_eq_noticed_add (σ.pr_yields_pos hr) A).symm

theorem ex_next_potential_le : (σ.next Z).ex potential ≤ σ.potential := by
  linarith [σ.noticed_add_ex_next_potential Z, σ.noticed_nonneg Z]

/-- A run that notices little behaves almost as it would if the oracle were fresh outside the record. -/
theorem close_fresh : Close √(σ.noticed Z / 2) (Z.bind fun A => σ.posterior.map (A.run ·.2))
    (Z.bind fun A => σ.record.oracles.map (A.run ·)) := by
  have close := Close.bind_ex (Z.prod σ.coins) fun p => σ.record.close_run (σ.Yields p.2) p.1
  refine .mono ?_ (ex_sqrt_half_le (Z.prod σ.coins) (fun p => σ.record.noticed_nonneg (σ.Yields p.2) p.1) le_rfl)
  rw [show σ.posterior = σ.coins.bind fun r => (σ.record.oracles.cond (σ.Yields r)).map (r, ·) from Law.ext' σ.ex_posterior]
  simpa only [Law.prod_bind, Law.bind_const, Law.bind_map, Law.map_map] using close

end State

/-- **Lemma 4.1, the start:** the public key carries no more information than its length. -/
theorem ex_start_potential_le [Fintype PK] : E.start.ex State.potential ≤ log (Fintype.card PK) := by
  refine (ex_start_posterior fun pk L w => L.surprise fun O => E.publicKey (w.1, O) = pk).trans_le ?_
  simp only [ex_unif_pair, surprise, oracles_empty]
  exact Law.ex_le_const _ fun r => ex_neg_log_mass_le (law fun O => E.publicKey (r, O))

end MerkleKeySize.KEM
