import OneWayActions.Definitions.KeyAgreement
import OneWayActions.Sanity.Machines
import Shared.Cryptography.Definitions.KeyAgreement

/-!
# The protocols behave as expected, and the notions that are ruled out are not empty

`Models/MachineProtocols` shows that lists of gates can express every protocol between machines. Here are three small ones. And
for an oracle that is itself easy, the usual notions of key agreement and encryption, from the shared library, imply our weak
ones.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter

variable {O : Oracle}

/-- Alice tosses a coin and sends it, and both parties ask the oracle about it. -/
theorem run_of_a_shared_query :
    CircuitProtocol.run [(alice, .coin), (alice, .send 0), (alice, .ask [0]), (bob, .ask [0])] O =
      law fun b => ⟨fun _ => [O [b], b], [b]⟩ :=
  law_congr fun _ => congrArg (Run.mk · _) (funext fun p => by cases p <;> rfl)

/-- If Alice does not send her coin, then Bob cannot copy it. -/
theorem coins_are_private : (CircuitProtocol.run [(alice, .coin), (bob, .gate (fun x _ => x) 0 0)] O).pr
    (fun r => r.key alice = r.key bob) = 1 / 2 :=
  (pr_unif_eq false).trans (by norm_num)

/-- Nor can an eavesdropper, however powerful, guess a coin that Bob keeps to himself. -/
theorem transcript_hides_coins (eve : List Bool → Law Bool) :
    ((CircuitProtocol.run [(bob, .coin)] O).ex fun r => (eve r.transcript).pr (· = r.key bob)) = 1 / 2 := by
  change ((unif Bool).ex fun b => (eve []).pr (· = b)) = 1 / 2
  rw [ex_unif, Law.sum_pr]
  norm_num

theorem eventually_one_div_le : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ 1 ≤ 0.02 := by
  simpa only [pow_one] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (u := 0.02) (by norm_num)

/-- Ordinary key agreement is key agreement relative to any easy oracle, such as the empty one. -/
theorem Oracle.hasKeyAgreement_of_ordinary (easy : PolyTime O) (h : KeyAgreementExists Polynomially) :
    O.HasKeyAgreement := by
  obtain ⟨-, a, b, m, P, efficient, -, good⟩ := h
  have draws {Y : ℕ → Type} [∀ n, Coded (Y n)] {μ : ∀ n, Law (Y n)} := (draws_iff_samplable easy (μ := μ)).2
  have messages := efficient.messages.ptime
  have secret := efficient.secretA.length
  have length : PTime enc m := efficient.sayA.length (x := fun _ => (fun _ => 0, [])) (by ptime)
  refine ⟨a, b, m, P, ⟨efficient.messages, draws efficient.secretA, draws efficient.secretB,
    O.computes_of_polyTime efficient.sayA, O.computes_of_polyTime efficient.sayB, O.computes_of_polyTime efficient.keyA,
    O.computes_of_polyTime efficient.keyB⟩, fun eve heve => Eventually.frequently ?_⟩
  -- To tell the key from a random bit, compare it with Eve's guess.
  have samplable := (draws_iff_samplable easy).1 heve
  have negligible := Indistinguishable.uniformly (good.imp (.of_forall fun _ _ _ h => h.2))
    (hX := by ptime) (short := by ptime) (fun n s => (eve ⟨n, s.1⟩).map fun guess => if guess = s.2 then 1 else 0)
    (ppt_iff.2 (by ptime [samplable.call]))
  filter_upwards [good 1, negligible.abs_le_inv_pow 1, eventually_one_div_le] with n ⟨correct, _⟩ small le
  have half (μ : Law F2) : ((unif F2).ex fun key => μ.pr (· = key)) = 1 / 2 := by
    rw [ex_unif, Law.sum_pr]
    norm_num
  simp only [advantage, abs_abs, Law.pr_bind, Law.pr_map, Law.ex_prod, ite_eq_left_iff, zero_ne_one, imp_false, not_not,
    half, Law.ex_const] at small
  exact ⟨correct.trans (by exact_mod_cast le), by linarith [(abs_le.1 (small.trans le)).2]⟩

/-- The same holds for public-key encryption. -/
theorem Oracle.hasEncryption_of_ordinary (easy : PolyTime O) (h : EncryptionExists Polynomially) : O.HasEncryption := by
  obtain ⟨p, s, c, E, efficient, good⟩ := h
  obtain ⟨keys, hkeys, -⟩ := (samplable_iff.1 efficient.gen).exists_ptime
  have hp : PTime enc p := .of_listed_fin hkeys.fst.listed
  have hc : PTime enc c := (efficient.enc.call .self (hkeys.fst.pair (.const 0))).length
  refine ⟨p, s, c, E, (draws_iff_samplable easy).2 efficient.gen, (draws_iff_samplable easy).2 efficient.enc,
    O.computes_of_polyTime efficient.dec, fun eve heve => Eventually.frequently ?_⟩
  have negligible := Indistinguishable.uniformly (good.imp (.of_forall fun _ _ _ h => h.2 1 0)) (hX := by ptime)
    (short := by ptime) (fun n v => eve ⟨n, v⟩) ((draws_iff_samplable easy).1 heve)
  filter_upwards [good 1, negligible.abs_le_inv_pow 1, eventually_one_div_le] with n ⟨correct, _⟩ small le
  have other (μ : Law F2) : μ.pr (· = 0) = 1 - μ.pr (· = 1) := (μ.pr_congr (by decide)).trans (μ.pr_not _)
  simp only [advantage, abs_abs, Law.pr_bind] at small
  refine ⟨fun bit => (correct bit).trans (by exact_mod_cast le), ?_⟩
  simp only [ex_unif_F2, other, Law.ex_sub, Law.ex_const]
  linarith [(abs_le.1 (small.trans le)).2]

end OneWayActions
