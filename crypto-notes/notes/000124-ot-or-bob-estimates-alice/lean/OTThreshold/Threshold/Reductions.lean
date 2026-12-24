import Shared.Probability.Concentration.Hoeffding
import OTThreshold.Threshold.Pairs

/-! # Reducing the error and the two advantages (Lemma 10.5, and the majority of Lemma 10.4)

Each of the three reductions shrinks one quantity exponentially, while the other two at most add up. Once the private coins
are fixed, every bound on an advantage is one of the two halves of Lemma 9.7: the secret is either the XOR of the samples'
secrets, or a fresh bit that is masked by each of them. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity Source

/-! ## Lemma 9.7, for samples of OT -/

theorem ex_xor_le {Ω V : Type} {n : ℕ} (μ : Law Ω) (g : Ω → V × F2) (f : (Fin n → V) → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    ((μ.iid (Fin n)).ex fun s => bitSign (∑ i, (g (s i)).2) * f fun i => (g (s i)).1) ≤ adv (μ.map g) ^ n := by
  have := le_adv (xorOf fun _ : Fin n => μ.map g) hf
  rwa [adv_xorOf, Fin.prod_const, xorOf, Law.pi_map] at this

section
variable {ι : Type} [Fintype ι] (T : ι → Source Sent Received)

/-- Bob's new choice is masked by each of his old ones. -/
theorem ex_masked_choice_le (f : (align T).ViewA → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    ((align T).views.ex fun v => bitSign ((align T).outB v.2).1 * f v.1) ≤ ∑ i, adv (T i).forSender := by
  revert f
  unfold align
  intro f hf
  simp only [Law.ex_map, Law.ex_prod']
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun r => ?_
  simpa only [forSender, Law.pi_map, Law.ex_map] using
    ex_masked_le (fun i => (T i).forSender) (f := fun p => f ((fun i => (p i).1, r), fun i => (p i).2)) fun _ => hf _

/-- The new message that Bob has not chosen is masked by each of the old ones that he has not chosen. -/
theorem ex_masked_message_le (c : (∀ i, (T i).ViewA × (T i).ViewB) → F2) (f : F2 → (∀ i, ((T i).ViewB × F2) × F2) → ℝ)
    (hf : ∀ b v, |f b v| ≤ 1) :
    ((unif Sent).ex fun m => (Law.pi fun i => (T i).views).ex fun s => bitSign (m (1 - c s)) *
      f (m (c s)) fun i => (((s i).2, chosen (T i) (s i)), m (1 - c s) + other (T i) (s i))) ≤
        ∑ i, adv (T i).forReceiver := by
  rw [Law.ex_comm, Law.ex_congr _ fun s => ex_unif_sent (c s) _, Law.ex_comm]
  refine Law.ex_le_const _ fun b => ?_
  rw [Law.ex_comm]
  simpa [forReceiver, Law.pi_map, one_sub_ne_self] using ex_masked_le (fun i => (T i).forReceiver) (hf b)

/-! ## Majority -/

theorem majority_sender : adv (majority T).forSender ≤ ∑ i, adv (T i).forSender := by
  unfold majority
  refine adv_le fun f hf => ?_
  simp only [forSender, Law.ex_map, Law.ex_prod']
  exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun m =>
    ex_masked_choice_le T (fun v => f ((v, m), fun i j => m j + (align T).outA v i j)) fun _ => hf _

theorem majority_receiver : adv (majority T).forReceiver ≤ ∑ i, adv (T i).forReceiver := by
  unfold majority align
  refine adv_le fun f hf => ?_
  simp only [forReceiver, Law.ex_map, Law.ex_prod', Law.ex_const]
  refine Law.ex_le_const _ fun r => ?_
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun c => ?_
  have masked : ∀ (c j d : F2) (m sent : Sent),
      m j + sent (j + (c + d)) = if j = c then m c + sent d else m (1 - c) + sent (1 - d) := by decide
  simp only [masked]
  exact ex_masked_message_le T (fun _ => c) (fun b p =>
    f (((((fun i => (p i).1.1, c), fun i => c + ((T i).outB (p i).1.1).1), r),
      fun i j => if j = c then b + (p i).1.2 else (p i).2), b)) fun _ _ => hf _

/-- A wrong majority means that the votes' signs, multiplied by the right one, do not have a positive sum. -/
theorem sum_nonpos_of_vote_ne {b : ι → F2} {m : F2} (wrong : vote b ≠ m) : ∑ i, bitSign (m + b i) ≤ 0 := by
  have sign (x : F2) : bitSign x = 1 - 2 * if x = 1 then 1 else 0 := by
    rcases F2.eq_zero_or_one x with rfl | rfl <;> norm_num
  have total : ∑ i, bitSign (b i) = Fintype.card ι - 2 * (Finset.univ.filter fun i => b i = 1).card := by
    simp only [sign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  simp only [bitSign_add, ← Finset.mul_sum, total]
  rcases F2.eq_zero_or_one m with rfl | rfl
  · rw [bitSign_zero, one_mul, sub_nonpos]
    exact_mod_cast le_of_lt (by simpa [vote] using wrong)
  · rw [bitSign_one, neg_one_mul, neg_sub, sub_nonpos]
    exact_mod_cast (by simpa [vote] using wrong)

theorem majority_error {t : ℝ} (ht : 0 ≤ t) (reliable : t ≤ ∑ i, reliability (T i)) :
    (majority T).error ≤ Real.exp (-(t ^ 2 / (2 * Fintype.card ι))) := by
  unfold majority align
  simp only [error, outputs, Law.pr_map, Law.pr_prod']
  refine Law.ex_le_const _ fun (m, _) => Law.ex_le_const _ fun (_, c) => ?_
  have tail := Law.hoeffding_lower (μ := fun i => (T i).views) (S := .univ) (l := fun _ => -1) (u := fun _ => 1)
    (X := fun i v => bitSign ((T i).outB v.2).2 * bitSign (chosen (T i) v)) (fun _ _ _ _ => abs_le.1 (by simp [abs_mul])) ht
  refine (Law.pr_mono _ fun s wrong => ?_).trans (tail.trans_eq ?_)
  · have decoded : ∀ (m c d bit : F2) (sent : Sent), m + (m + sent (c + (c + d)) + bit) = bit + sent d := by decide
    have lost := sum_nonpos_of_vote_ne wrong
    simp only [decoded] at lost
    simp only [bitSign_add] at lost
    exact lost.trans (sub_nonneg.2 reliable)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 2
    ring

end

/-! ## R-Reduce and S-Reduce -/

variable (n : ℕ) (T : Source Sent Received)

/-- What is correct when all the samples are has at most `n` times their error. -/
theorem pr_le_of_correct {E : (Fin n → T.ViewA × T.ViewB) → Prop}
    (correct : ∀ s, (∀ i, (T.outB (s i).2).2 = chosen T (s i)) → ¬E s) : (T.views.iid (Fin n)).pr E ≤ n * T.error := by
  have union := (T.views.iid (Fin n)).pr_exists_le_card_mul_const (p := T.error) fun i =>
    (Law.pr_pi_apply (fun _ : Fin n => T.views) i fun v => (T.outB v.2).2 ≠ chosen T v).le
  rw [Fintype.card_fin] at union
  exact (Law.pr_mono _ fun s wrong => not_forall.1 fun all => correct s all wrong).trans union

theorem reduceR_sender : adv (reduceR n T).forSender ≤ n * adv T.forSender :=
  adv_le fun f hf => (ex_masked_choice_le (fun _ : Fin n => T) f hf).trans_eq (by simp)

theorem reduceR_receiver : adv (reduceR n T).forReceiver ≤ adv T.forReceiver ^ n := by
  unfold reduceR align
  refine adv_le fun f hf => ?_
  have cancel : ∀ c d : F2, c + (c + d) = d ∧ 1 - c + (c + d) = 1 - d := by decide
  simp only [forReceiver, Law.ex_map, Law.ex_prod', Law.ex_const, cancel]
  exact Law.ex_le_const _ fun c => ex_xor_le T.views (fun v => ((v.2, chosen T v), other T v))
    (fun v => f (((fun i => (v i).1, c), fun i => c + (T.outB (v i).1).1), ∑ i, (v i).2)) fun _ => hf _

theorem reduceR_error : (reduceR n T).error ≤ n * T.error := by
  unfold reduceR align
  have cancel : ∀ c d : F2, c + (c + d) = d := by decide
  rw [error]
  simp only [outputs, Law.pr_map, Law.pr_prod', cancel, Law.ex_const]
  exact pr_le_of_correct n T fun s correct => by simp [correct]

/-- Alice's first message in S-Reduce, in terms of the chosen bits. So Bob can decode, and the message tells him no more. -/
theorem reduceS_message (m : Sent) (sent : Fin n → Sent) (c : Fin n → F2) :
    m 0 + ∑ i, sent i 0 = m (∑ i, c i) + ∑ i, (sent i (c i) + c i * (m 0 + m 1 + (sent i 0 + sent i 1))) := by
  have term : ∀ (sent : Sent) (c d : F2), sent c + c * (d + (sent 0 + sent 1)) = sent 0 + c * d := by decide
  have total : ∀ (m : Sent) (c s : F2), m c + (s + c * (m 0 + m 1)) = m 0 + s := by decide
  simp only [term]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, total]

theorem reduceS_sender : adv (reduceS n T).forSender ≤ adv T.forSender ^ n := by
  unfold reduceS
  refine adv_le fun f hf => ?_
  simp only [forSender, Law.ex_map, Law.ex_prod', Law.ex_const]
  exact Law.ex_le_const _ fun m => ex_xor_le T.views (fun v => (v.1, choice T v))
    (fun v => f ((v, m), m 0 + ∑ i, T.outA (v i) 0, fun i => m 0 + m 1 + (T.outA (v i) 0 + T.outA (v i) 1))) fun _ => hf _

theorem reduceS_receiver : adv (reduceS n T).forReceiver ≤ n * adv T.forReceiver := by
  unfold reduceS
  refine adv_le fun f hf => ?_
  rw [forReceiver]
  simp only [Law.ex_map, Law.ex_prod']
  refine Law.ex_le_const _ fun r => ?_
  have masked := ex_masked_message_le (fun _ : Fin n => T) (fun s => ∑ i, choice T (s i)) (fun b p =>
    let d i := b + (p i).1.2 + (p i).2
    f (((fun i => (p i).1.1, r), b + ∑ i, ((p i).1.2 + (T.outB (p i).1.1).1 * d i), d), b)) fun _ _ => hf _
  refine le_of_eq_of_le (Law.ex_congr _ fun m => Law.ex_congr _ fun s => ?_) (masked.trans_eq (by simp))
  have difference : ∀ (m sent : Sent) (c d : F2),
      m c + sent d + (m (1 - c) + sent (1 - d)) = m 0 + m 1 + (sent 0 + sent 1) := by decide
  simp only [chosen, other, difference]
  rw [reduceS_message n m (fun i => T.outA (s i).1) fun i => choice T (s i)]

theorem reduceS_error : (reduceS n T).error ≤ n * T.error := by
  unfold reduceS
  rw [error]
  simp only [outputs, Law.pr_map, Law.pr_prod']
  refine Law.ex_le_const _ fun (m, _) => pr_le_of_correct n T fun s correct => ?_
  have cancel : ∀ a b : F2, a + b + b = a := by decide
  simp only [correct, reduceS_message n m (fun i => T.outA (s i).1) fun i => choice T (s i), cancel, not_not]

end OTThreshold.Amp
