import PlantedClique.Signs.Tails

/-!
# The mean of a message (Lemma 13.4)

The signs of Msg(u) are independent. Each has the mean u / ν, unless its noisy copy is clipped, which almost never
happens if |u| ≤ ν / 2. The paper states this estimate for a fixed vector. We state it for a vector plus noise, which is
how it is used.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {I : Type} [Fintype I] {K K' : ℕ} {ν : ℝ} {u : I → ℝ}

/-- The paper's g: the mean of the sign that a message has for the entry `x`. -/
def messageMean (K : ℕ) (ν x : ℝ) : ℝ := (noisyNumber K x).ex fun y => clip (y / ν)

/-- **Lemma 13.4.** A message consists of independent signs with these means. -/
theorem message_eq_signs (u : I → ℝ) : message K ν u = signs fun i => messageMean K ν (u i) := by
  simpa only [message, messageMean, noisyCopy_eq_pi, signs, randomSign_clip] using
    pi_bind_signs (fun i => noisyNumber K (u i)) fun _ y _ => abs_clip_le (y / ν)

/-- **Lemma 13.4.** The function g is odd. -/
theorem messageMean_neg (x : ℝ) : messageMean K ν (-x) = -messageMean K ν x := by
  simp only [messageMean, noisyNumber_neg, Law.ex_map, neg_div, clip_neg, Law.ex_neg]

/-- The signs stay independent if noise is added to `u` first. -/
theorem noise_bind_message_add (u : I → ℝ) : ((noise K I).bind fun g => message K' ν (u + g))
    = signs fun i => (noisyNumber K 0).ex fun g => messageMean K' ν (u i + g) := by
  simp only [message_eq_signs, ← noisyCopy_zero, noisyCopy_eq_pi]
  exact pi_bind_signs _ (m := fun i g => messageMean K' ν (u i + g)) fun _ _ _ =>
    Law.abs_ex_le_const _ fun _ => abs_clip_le _

/-- **Lemma 13.4.** The message for pure noise is uniform, since noise is symmetric. -/
theorem noise_bind_message : (noise K I).bind (message K' ν) = unif _ := by
  have symmetric := congrArg (·.ex fun g => messageMean K' ν g) (noisyNumber_neg K 0)
  simp only [neg_zero, Law.ex_map, messageMean_neg, Law.ex_neg] at symmetric
  have centered : ((noisyNumber K 0).ex fun g => messageMean K' ν g) = 0 := by linarith
  simpa only [Pi.zero_apply, zero_add, centered, signs_zero] using
    noise_bind_message_add (K := K) (K' := K') (ν := ν) (0 : I → ℝ)

/-- **Lemma 13.4.** The message for `u` plus noise has nearly the mean u / ν. -/
theorem Around.abs_ex_message_sub_le {μ : Law (I → ℝ)} (h : Around μ 0 1)
    (bounded : ∀ g ∈ μ.support, ∀ i, |u i + g i| ≤ √K) (hν : 2 ≤ ν) {i : I} (small : |u i| ≤ ν / 2) :
    |((μ.bind fun g => message K ν (u + g)).ex fun Z => sgn (Z i)) - u i / ν| ≤ 2 * Real.exp (-(ν ^ 2 / 16)) := by
  have pos : 0 < ν := by linarith
  have narrow : 2 * ν⁻¹ ^ 2 = 1 / (ν ^ 2 / 2) := by field_simp
  have centered : |ν⁻¹ * u i| ≤ 1 / 2 := by rw [abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos]; linarith
  have clipping := (h.noisyCopy_add bounded).abs_ex_clip_sub_le (by nlinarith only [hν]) narrow.le centered
  rw [show ν ^ 2 / 2 / 8 = ν ^ 2 / 16 by ring] at clipping
  simpa only [message, Law.ex_bind, Law.ex_map, ex_signs_sgn, inv_mul_eq_div] using clipping

/-- If the noise has independent entries, the message is close to independent signs with these means. -/
theorem close_message (hν : 2 ≤ ν) (small : ∀ i, |u i| ≤ ν / 2) (room : ∀ i, |u i| + √K ≤ √K') :
    Close (Fintype.card I * Real.exp (-(ν ^ 2 / 16))) ((noise K I).bind fun g => message K' ν (u + g))
      (signs fun i => u i / ν) := by
  have bounded (g) (drawn : g ∈ (noise K I).support) (i : I) : |u i + g i| ≤ √K' := by
    linarith [abs_add_le (u i) (g i), room i, abs_le_of_mem_noise drawn i]
  have mean (i : I) := around_noise.abs_ex_message_sub_le bounded hν (small i)
  simp only [noise_bind_message_add, ex_signs_sgn] at mean ⊢
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine Close.pi fun i => ?_
  rw [← randomSign_clip]
  exact (close_randomSign _ _).mono (by linarith [mean i])

end PlantedClique
