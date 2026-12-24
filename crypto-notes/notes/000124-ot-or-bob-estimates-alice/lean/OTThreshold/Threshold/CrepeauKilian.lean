import OTThreshold.Threshold.Distillation

/-! # From small leakage to weak OT (Lemma 10.4)

In a pair that is not erased, Bob has good evidence for Alice's first bit. In an erased pair exactly one sample is wrong,
and he cannot tell which. Alice cannot tell which pair is erased. Each of the two secrets thus changes under a permutation
of the four noises, which a party with small leakage does not notice.

The paper takes the majority of many such blocks in the same lemma. Here that is a step of its own. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity Source

/-! ## Which pair is erased -/

/-- The pair that is not erased, if there is exactly one, as a function of the four noises. -/
def good (w : F2 × F2 → Attempt) : Option F2 := unerased (parities w)

theorem goodPair_eq (x y : F2 × F2 → Attempt) : goodPair y (parities x) = good fun k => plus (x k) (y k) :=
  have regroup : ∀ a b c d, plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by decide
  congrArg unerased (funext fun _ => regroup ..)

theorem good_of_failure : ∀ (w : F2 × F2 → Attempt) (k), w k = none → good w = none := by decide +kernel

/-- Exchanging the two pairs changes Bob's choice. -/
theorem good_swap_pairs : ∀ w : F2 × F2 → Attempt, good (fun k => w (1 - k.1, k.2)) = (good w).map (1 + ·) := by
  decide +kernel

/-- Exchanging the noises within each pair changes only the erased one. -/
theorem good_swap_within : ∀ w : F2 × F2 → Attempt, good (fun k => w (k.1, 1 - k.2)) = good w ∧
    ∀ c, good w = some c → w (c, 1) = w (c, 0) ∧ (w (1 - c, 1)).getD 0 = 1 + (w (1 - c, 0)).getD 0 := by decide +kernel

/-! ## Security and error -/

variable {S : Source Attempt Attempt} {ℓ : ℝ}

/-- When the parties fall back on random bits, nothing is correlated with the secret. -/
theorem ex_unif_sent_sign (c : F2) (φ : F2 → ℝ) : ((unif Sent).ex fun m => bitSign (m (1 - c)) * φ (m c)) = 0 := by
  simp [ex_unif_sent c, one_sub_ne_self, ex_unif_F2]

/-- Alice does not notice when the noises of the two pairs are exchanged. -/
theorem crepeauKilian_sender (leak : LeakageLE S.views (noise S) Prod.fst ℓ) : adv (crepeauKilian S).forSender ≤ 8 * ℓ := by
  unfold crepeauKilian
  refine adv_le fun f hf => ?_
  simp only [forSender, Law.ex_map, Law.ex_prod, goodPair_eq]
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun r => ?_
  have small := leak.ex_le_of_odd (σ := fun k : F2 × F2 => (1 - k.1, k.2))
    (fun w v => (good w).elim 0 fun c => bitSign c * f (((v, r), parities fun k => S.outA (v k)), true))
    (fun w v => by cases good w <;> simp [abs_mul, hf]) (fun w v k failed => by simp [good_of_failure w k failed])
    (by decide) fun w v => by rw [good_swap_pairs]; cases good w <;> simp [bitSign_add]
  refine le_of_eq_of_le (Law.ex_congr _ fun s => ?_) (small.trans_eq (by norm_num))
  unfold noise
  cases good _
  · exact ex_unif_sent_sign 1 fun _ => f _
  · simp

/-- Bob does not notice when the two noises within each pair are exchanged. -/
theorem crepeauKilian_receiver (leak : LeakageLE S.views (noise S) Prod.snd ℓ) :
    adv (crepeauKilian S).forReceiver ≤ 8 * ℓ := by
  unfold crepeauKilian
  refine adv_le fun f hf => ?_
  simp only [forReceiver, Law.ex_map, Law.ex_prod', goodPair_eq]
  refine Law.ex_le_const _ fun r => ?_
  rw [Law.ex_comm]
  -- Alice's bits `x` are Bob's bits plus the noises.
  have small := leak.ex_le_of_odd (σ := fun k : F2 × F2 => (k.1, 1 - k.2))
    (fun w v => (good w).elim 0 fun c =>
      let x k := (w k).getD 0 + (S.outB (v k)).getD 0
      bitSign (x (1 - c, 0)) * f ((((v, r), fun j => some (x (j, 0) + x (j, 1))), true), x (c, 0)))
    (fun w v => by cases good w <;> simp [abs_mul, hf]) (fun w v k failed => by simp [good_of_failure w k failed])
    (by decide) fun w v => by
      rw [(good_swap_within w).1]
      rcases usable : good w with _ | c
      · simp
      have parity (j y y' : F2) :
          (w (j, 1)).getD 0 + y + ((w (j, 0)).getD 0 + y') = (w (j, 0)).getD 0 + y + ((w (j, 1)).getD 0 + y') := by ring
      simp [parity, (good_swap_within w).2 c usable, bitSign_add]
  refine le_of_eq_of_le (Law.ex_congr _ fun s => ?_) (small.trans_eq (by norm_num))
  unfold noise
  rcases usable : good _ with _ | c
  · exact ex_unif_sent_sign (r 0) fun m => f (_, m)
  have recover : ∀ x y : Attempt, plus x y ≠ none → x = some ((plus x y).getD 0 + y.getD 0) := by decide
  have bits (k : F2 × F2) := recover (S.outA (s k).1) (S.outB (s k).2) fun failed => by
    simp [good_of_failure (fun k => plus (S.outA (s k).1) (S.outB (s k).2)) k failed] at usable
  exact (Law.ex_const ..).trans <| congrArg (fun x : F2 × F2 → Attempt => bitSign ((x (1 - c, 0)).getD 0) *
    f ((((fun k => (s k).2, r), parities x), true), (x (c, 0)).getD 0)) (funext bits)

/-- One pair is erased with probability `2 p₀ p₁`, and the other is right with probability `p₀²` and wrong with `p₁²`. -/
theorem crepeauKilian_reliability {V : Type} {view : S.ViewA × S.ViewB → V} {p : F2 → ℝ} {c : ℝ}
    (h : Clue S.views (noise S) view p c) : reliability (crepeauKilian S) = 4 * p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) :=
  calc _ = ((S.views.map (noise S)).iid (F2 × F2)).ex fun w => (good w).elim 0 fun c => bitSign ((w (c, 0)).getD 0) := by
        unfold crepeauKilian
        simp only [reliability, chosen, choice, Law.iid, Law.pi_map, Law.ex_map, Law.ex_prod, goodPair_eq, noise]
        refine Law.ex_congr _ fun s => ?_
        rcases usable : good _ with _ | c
        · exact ((unif Sent).ex_congr fun m => ex_unif_sent_sign 0 fun c => bitSign (m c)).trans (Law.ex_const ..)
        have bits : ∀ x y : Attempt, plus x y ≠ none → (plus x y).getD 0 = y.getD 0 + x.getD 0 := by decide
        simp only [Option.elim, Option.isSome, Bool.cond_true, Law.ex_const]
        rw [bits _ _ fun failed => ?_, bitSign_add]
        simp [good_of_failure (fun k => plus (S.outA (s k).1) (S.outB (s k).2)) _ failed] at usable
    _ = _ := by
        have law := h.ex_noise
        generalize S.views.map (noise S) = ν at law
        simp only [iid_pairs, iid_bit, Law.ex_map, Law.ex_prod, law]
        simp [good, unerased, parities, ofPair, plus, CharTwo.add_self_eq_zero]
        ring

/-! ## The weak OT at each depth (Lemmas 10.3 and 10.4 together) -/

variable {S : Source F2 F2} {η : ℝ}

theorem weakOT_sender (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (hη : 0 ≤ η) (ratio : adv₂ S.forAlice ≤ η ^ 2 * S.correlation)
    (L : ℕ) : adv (weakOT L S).forSender ≤ 8 * η :=
  crepeauKilian_sender ((clues_after hρ L).1.leakage_after hρ hη ratio)

theorem weakOT_receiver (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (hη : 0 ≤ η) (ratio : adv₂ S.forBob ≤ η ^ 2 * S.correlation)
    (L : ℕ) : adv (weakOT L S).forReceiver ≤ 8 * η :=
  crepeauKilian_receiver ((clues_after hρ L).2.leakage_after hρ hη ratio)

theorem weakOT_reliability (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (L : ℕ) : reliability (weakOT L S) =
    4 * noiseAfter S.correlation L 0 ^ 4 * odds S.correlation L * (1 - odds S.correlation L ^ 2) := by
  rw [weakOT, crepeauKilian_reliability (clues_after hρ L).1, noiseAfter_one hρ.1]
  ring

/-- At no depth is Bob's bit worse than a guess. -/
theorem weakOT_harmless (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (L : ℕ) : 0 ≤ reliability (weakOT L S) := by
  have := hρ.1
  have nonneg : 0 ≤ odds S.correlation L := pow_nonneg (div_nonneg (by linarith [hρ.2]) (by positivity)) _
  have le_one : odds S.correlation L ≤ 1 :=
    (odds_le hρ L).trans (div_le_self zero_le_one (le_add_of_nonneg_right (by positivity)))
  rw [weakOT_reliability hρ]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ nonneg le_one))

/-- At the right depth it is better by a constant. -/
theorem exists_weakOT_reliable (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) {depth : ℕ} (deep : 1 ≤ 2 ^ depth * S.correlation) :
    ∃ L : Fin (depth + 1), 1 / 108 ≤ reliability (weakOT L S) := by
  obtain ⟨L, low, high⟩ := exists_right_depth hρ deep
  obtain ⟨h₀, -, half, -⟩ := noiseAfter_bounds hρ L
  rw [noiseAfter_one hρ.1] at half
  have third : 1 / 3 ≤ noiseAfter S.correlation L 0 := by linarith [mul_le_mul_of_nonneg_right high h₀]
  refine ⟨L, ?_⟩
  calc (1 / 108 : ℝ) = 4 * (1 / 3) ^ 4 * (1 / 4) * (1 - (1 / 2) ^ 2) := by norm_num
    _ ≤ _ := by rw [weakOT_reliability hρ]; gcongr

end OTThreshold.Amp
