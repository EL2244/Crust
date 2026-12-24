import MerkleKeySize.Attack.Potential
import MerkleKeySize.Attack.Forgery

/-!
# Decrypting with a forged key

Eve forges a secret key, and decapsulates with it in her imaginary world. In a *rehearsal* she does this to a ciphertext
of her own. This file has Steps 2 and 3 of the proof of Theorem 3.3, for one state: Eve decrypts as often as Alice, but
for the chance that a rehearsal notices the public key and the chance that Bob meets a lie.
-/

noncomputable section
namespace MerkleKeySize.KEM
open Cryptography Record Real
open scoped Classical

variable {PK CT Key α : Type} (E : KEM PK CT Key)

/-- An algorithm that returns a key pair, and the oracle values that explain it. -/
abbrev Forger : Type := QueryAlg E.Point E.Value ((PK × E.SecretKey) × Record E.Point E.Value)

/-- Forge a key, and decapsulate `ct` with it in the imaginary world. -/
def forgeAndDecrypt (F : E.Forger) (ct : CT) : QueryAlg E.Point E.Value (Option Key) :=
  F.bind fun forged => (E.dec forged.1.2 ct).subst fun x => (QueryAlg.query x).map (forged.2 x).getD

/-- The probability `p_x` that Bob queries `x`. -/
def visits (pk : PK) (O : E.Oracle) (x : E.Point) : ℝ := (unif E.BobCoins).pr fun ω => x ∈ (E.enc pk ω).asked O

variable {E}

namespace State
variable (σ : E.State) {W : ℕ}

/-- The paper's `Sim_σ`: draw plausible coins for Alice, and steer her program toward the public key. -/
def forger : Law E.Forger := σ.coins.bind fun r => forge (σ.Yields r) (E.gen r) σ.record

/-- The rehearsal `Z_σ`: encrypt, forge a key, decrypt, and see whether the outputs agree. -/
def rehearsal : Law (QueryAlg E.Point E.Value Prop) := do
  let F ← σ.forger
  let ω ← unif E.BobCoins
  return (E.enc σ.pk ω).bind fun bob => (E.forgeAndDecrypt F bob.1).map (Agree bob.2)

/-- `E Σ p_x²`, over the queries `x` of key generation that Eve has not recorded, and so may lie about. -/
def exposure : ℝ := σ.posterior.ex fun w => ∑ x ∈ σ.record.newQueries (E.gen w.1) w.2, E.visits σ.pk w.2 x ^ 2

/-- The mean weight of Eve's lies on a fresh oracle, if a lie at `x` weighs `p O' x` in the imaginary world `O'`. -/
def lieWeight (p : E.Oracle → E.Point → ℝ) : ℝ := σ.coins.ex fun r => σ.record.oracles.ex fun O =>
  (imagined (σ.Yields r) (E.gen r) σ.record O).ex fun O' => ∑ x ∈ lies O O', p O' x

theorem exposure_nonneg : 0 ≤ σ.exposure := Law.ex_nonneg _ _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gen_decides (r : E.AliceCoins) : Decides (E.gen r) (σ.Yields r) σ.record := ⟨(·.1 = σ.pk), fun _ _ => Iff.rfl⟩

/-- In her imaginary world, Eve is the rightful recipient. -/
theorem run_forgeAndDecrypt {r : E.AliceCoins} {F : E.Forger} (hF : F ∈ (forge (σ.Yields r) (E.gen r) σ.record).support)
    (O : E.Oracle) (ct : CT) : (E.forgeAndDecrypt F ct).run O = E.decapsulate (r, (F.run O).2.overlay O) ct := by
  simp only [forgeAndDecrypt, decapsulate, (forge_spec hF O).2.1, QueryAlg.run_bind, QueryAlg.run_subst]
  rfl

/-- She needs no more queries than Alice. -/
theorem forgeAndDecrypt_queries (hW : E.QueriesAtMost W) {F : E.Forger} (hF : F ∈ σ.forger.support) (ct : CT) (O : E.Oracle) :
    ((E.forgeAndDecrypt F ct).asked O).length ≤ W := by
  obtain ⟨r, -, hF⟩ := Law.mem_support_bind.1 hF
  obtain ⟨-, output, count⟩ := forge_spec hF O
  refine le_trans ?_ (hW.alice ((F.run O).2.overlay O) r ct)
  simp only [forgeAndDecrypt, aliceQueries, output, QueryAlg.asked_bind, List.length_append, QueryAlg.asked_subst,
    QueryAlg.asked_map, QueryAlg.asked_query, List.flatMap_singleton']
  exact Nat.add_le_add count le_rfl

theorem rehearsal_queries (hW : E.QueriesAtMost W) : ∀ A ∈ σ.rehearsal.support, ∀ O, (A.asked O).length ≤ 2 * W := by
  simp only [rehearsal, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton]
  rintro _ ⟨F, hF, ω, -, rfl⟩ O
  rw [QueryAlg.asked_bind, QueryAlg.asked_map, List.length_append, two_mul]
  exact Nat.add_le_add (hW.bob O σ.pk ω) (σ.forgeAndDecrypt_queries hW hF _ O)

/-- Eve can do a rehearsal with Bob's ciphertext instead of her own. -/
theorem rehearsal_le_value [Nonempty Key] (hW : E.QueriesAtMost W) :
    (σ.rehearsal.ex fun A => σ.posterior.pr (A.run ·.2)) ≤ σ.value W := by
  refine σ.forger.ex_le_const_support fun F hF => le_trans ?_ (σ.success_le_value
    (Eve := fun ct => (E.forgeAndDecrypt F ct).map (·.getD (Classical.arbitrary Key)))
    (by simpa using σ.forgeAndDecrypt_queries hW hF))
  refine ((unif E.BobCoins).pr_prod' σ.posterior fun p =>
    ((E.enc σ.pk p.1).bind fun bob => (E.forgeAndDecrypt F bob.1).map (Agree bob.2)).run p.2.2).trans_le ?_
  refine Law.ex_mono _ fun w => Law.pr_mono _ fun ω => ?_
  simp only [QueryAlg.run_bind, QueryAlg.run_map]
  exact Agree.eq_some_getD _

/-- **Lemma 4.2 with Cauchy–Schwarz.** The lies weigh at most `√(2 Φ · E Σ p²)` on average, for any weights `p`. -/
theorem lieWeight_le_sqrt {p : E.Oracle → E.Point → ℝ} (nonneg : ∀ O x, 0 ≤ p O x) :
    σ.lieWeight p ≤ √(2 * σ.potential * σ.posterior.ex fun w => ∑ x ∈ σ.record.newQueries (E.gen w.1) w.2, p w.2 x ^ 2) := by
  refine le_sqrt_of_forall_scale fun c hc => ?_
  have scaled := σ.coins.ex_mono_support fun r hr =>
    ex_lies_le (σ.gen_decides r) (σ.pr_yields_pos hr) fun O x => mul_nonneg hc (nonneg O x)
  rw [σ.ex_posterior, potential, lieWeight]
  simpa only [mul_pow, ← Finset.sum_div, ← Finset.mul_sum, Law.ex_const_mul, Law.ex_div_const, Law.ex_add] using scaled

/-- **Step 3.** On an oracle that is fresh outside the record, a rehearsal succeeds as often as Alice, unless Bob meets
a lie. -/
theorem agreement_le_fresh_rehearsal :
    σ.agreement ≤ (σ.rehearsal.ex fun A => σ.record.oracles.pr (A.run ·)) + σ.lieWeight (E.visits σ.pk) := by
  -- The chance of agreement when Bob uses the oracle `O` and Alice lives in the world `w`.
  let agree (O : E.Oracle) (w : E.World) := (unif E.BobCoins).pr fun ω =>
    Agree ((E.enc σ.pk ω).run O).2 (E.decapsulate w ((E.enc σ.pk ω).run O).1)
  have honest : σ.agreement = σ.coins.ex fun r => σ.record.oracles.ex fun O =>
      (imagined (σ.Yields r) (E.gen r) σ.record O).ex fun O' => agree O' (r, O') := by
    refine (σ.ex_posterior _).trans (Law.ex_congr_support _ fun r hr => ?_)
    rw [← oracles_bind_imagined (σ.gen_decides r) (σ.pr_yields_pos hr)]
    rfl
  have rehearsed : (σ.rehearsal.ex fun A => σ.record.oracles.pr (A.run ·)) = σ.coins.ex fun r => σ.record.oracles.ex fun O =>
      (imagined (σ.Yields r) (E.gen r) σ.record O).ex fun O' => agree O (r, O') := by
    simp only [rehearsal, forger, imagined, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure, Law.ex_map]
    refine Law.ex_congr _ fun r => Eq.trans (Law.ex_congr_support _ fun F hF => ?_) (Law.ex_comm ..)
    simp only [QueryAlg.run_bind, QueryAlg.run_map, σ.run_forgeAndDecrypt hF]
    exact Law.ex_comm ..
  simp only [honest, rehearsed, lieWeight, ← Law.ex_add]
  exact Law.ex_mono _ fun r => Law.ex_mono _ fun O => Law.ex_mono _ fun O' =>
    (close_of_lies σ.encryption O O').pr_le fun bob => Agree bob.2 (E.decapsulate (r, O') bob.1)

/-- **Steps 2 and 3 together.** -/
theorem agreement_le_value [Nonempty Key] (hW : E.QueriesAtMost W) :
    σ.agreement ≤ σ.value W + √(2 * σ.potential * σ.exposure) + √(σ.noticed σ.rehearsal / 2) := by
  have fresh : (σ.rehearsal.ex fun A => σ.record.oracles.pr (A.run ·)) ≤
      (σ.rehearsal.ex fun A => σ.posterior.pr (A.run ·.2)) + _ := (σ.close_fresh σ.rehearsal).symm.pr_le id
  have lies : σ.lieWeight (E.visits σ.pk) ≤ √(2 * σ.potential * σ.exposure) := σ.lieWeight_le_sqrt fun _ _ => Law.pr_nonneg ..
  linarith [σ.agreement_le_fresh_rehearsal, σ.rehearsal_le_value hW]

end State
end MerkleKeySize.KEM
