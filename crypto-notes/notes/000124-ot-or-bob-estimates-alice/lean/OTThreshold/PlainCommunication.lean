import OTThreshold.Statements
import OTThreshold.Background.Limits
import OTThreshold.PlainCommunication.Independent
import OTThreshold.PlainCommunication.LessNoisy
import OTThreshold.PlainCommunication.Plain

/-! # The limits of plain communication (equation 2.1 and Lemma 9.4)

Both bounds hold whenever the views are independent given something that both parties know. -/

namespace OTThreshold
open Complexity

/-- Each party can estimate the other's sign by its mean given the common value, and by Cauchy–Schwarz these two estimates
bound the correlation. -/
theorem IsPlain.correlation_le {S : Source F2 F2} (h : IsPlain S.views) :
    S.correlation ≤ √(adv₂ S.forAlice * adv₂ S.forBob) := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  let x (z : Z) : ℝ := (a z).ex fun v => bitSign (S.outA v)
  let y (z : Z) : ℝ := (b z).ex fun v => bitSign (S.outB v)
  have correlation : S.correlation = ζ.ex fun z => y z * x z :=
    (h fun _ u _ v => bitSign (S.outA u) * bitSign (S.outB v)).trans <| ζ.ex_congr fun z => by
      simp only [Law.ex_const_mul, Law.ex_mul_const]
      exact mul_comm _ _
  have alice : (ζ.ex fun z => y z ^ 2) ≤ adv₂ S.forAlice := by
    refine le_of_eq_of_le (.symm ?_) (le_adv₂ S.forAlice fun v => y (zA v))
    refine (h fun z _ _ v => 2 * bitSign (S.outB v) * y z - y z ^ 2).trans (ζ.ex_congr fun z => ?_)
    simp only [Law.ex_const, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, y]
    ring
  have bob : (ζ.ex fun z => x z ^ 2) ≤ adv₂ S.forBob := by
    refine le_of_eq_of_le (.symm ?_) (le_adv₂ S.forBob fun v => x (zB v))
    refine (h fun _ u z _ => 2 * bitSign (S.outA u) * x z - x z ^ 2).trans (ζ.ex_congr fun z => ?_)
    simp only [Law.ex_const, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, x]
    ring
  rw [correlation]
  exact (le_abs_self _).trans <| Real.abs_le_sqrt <| (ζ.ex_mul_sq_le y x).trans <|
    mul_le_mul alice bob (ζ.ex_nonneg _ fun _ => sq_nonneg _) (adv₂_nonneg _)

/-- Each party makes the guess of Lemma 9.4 that belongs to the common value. -/
theorem IsPlain.one_le_defects {S : Source Sent Received} (h : IsPlain S.views) :
    1 ≤ adv S.forSender + adv S.forReceiver + 2 * S.error := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  choose c' m' total using fun z => exists_guesses ((a z).map S.outA) ((b z).map S.outB)
  have sender := le_adv S.forSender (f := fun v => bitSign (c' (zA v))) fun _ => (abs_bitSign _).le
  have receiver := le_adv S.forReceiver (f := fun v => bitSign (m' (zB v.1) (S.outB v.1).1)) fun _ => (abs_bitSign _).le
  have sum := (ζ.const_le_ex total).trans_eq <| .symm <| h fun z u z' v =>
    bitSign (S.outB v).1 * bitSign (c' z) + bitSign (S.outA u (1 - (S.outB v).1)) * bitSign (m' z' (S.outB v).1) +
      2 * if (S.outB v).2 ≠ S.outA u (S.outB v).1 then 1 else 0
  rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, ← Law.pr_eq] at sum
  exact sum.trans (add_le_add (add_le_add sender receiver) le_rfl)

theorem IsPlain.one_le_of_isWeakOT {S : Source Sent Received} (h : IsPlain S.views) {p q ε : ℝ} (weak : S.IsWeakOT p q ε) :
    1 ≤ p + q + 2 * ε := by linarith [h.one_le_defects, weak.sender, weak.receiver, weak.error]

theorem plain_communication : PlainCommunication :=
  ⟨fun π => (isPlain_source π).correlation_le, fun π _ _ _ => (isPlain_source π).one_le_of_isWeakOT⟩

/-! ## Sources that give no OT -/

/-- No protocol makes a good OT from the outputs of a source that reveals more than a plain one. With the plain source one
party would have advantage 0.4, and so mean-square advantage 0.16. -/
theorem Source.RevealsMore.not_isWeakOT {X Y : Type} [Finite X] [Finite Y] {S S' : Source X Y} (more : S.RevealsMore S')
    (plain : IsPlain S'.views) (N : ℕ) (π : ProtocolWithInputs (List X) (List Y) Sent Received) :
    ¬(π.onSamples N S).IsWeakOT 0.1 0.1 0.1 := fun good => by
  have small {x : ℝ} (h : x ^ 2 ≤ 0.1) : x < 0.4 := by norm_num at h ⊢; nlinarith
  have sender := small <| (sq_adv_le_adv₂ _).trans <| (more.sender_le π N).trans <| (adv₂_le_adv _).trans good.sender
  have receiver := small <| (sq_adv_le_adv₂ _).trans <| (more.receiver_le π N).trans <| (adv₂_le_adv _).trans good.receiver
  have error := (more.error_le π N).trans good.error
  norm_num at sender receiver error
  linarith [(plain.onSamples π N).one_le_defects]

theorem Source.RevealsMore.not_givesOT {S S' : Source F2 F2} (more : S.RevealsMore S') (plain : IsPlain S'.views) :
    ¬S.GivesOT := by
  rintro ⟨Amp, ε, negligible, secure⟩
  obtain ⟨κ, -, small⟩ := exists_of_eventually Set.infinite_univ
    ((NegligibleOn.of_negligible negligible _).eventually_le (δ := 0.1) (by norm_num))
  exact more.not_isWeakOT plain _ _ ((secure κ).mono small small small)

end OTThreshold
