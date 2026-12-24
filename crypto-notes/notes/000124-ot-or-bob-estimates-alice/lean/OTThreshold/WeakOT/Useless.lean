import OTThreshold.PlainCommunication
import OTThreshold.WeakOT.Mixture

/-! # A weak OT whose outputs are useless (Theorem 14.1 (ii))

The outputs could have come from plain communication, in which the sender announces noisy copies of both her bits. A curious
receiver is not shown the noisy copy of the other bit. He gets that bit exactly with probability `ρ²`, and otherwise nothing.
This lowers his advantage from `ρ` to `ρ²`, yet in mean square it tells him at least as much about anything that is made from
the outputs. (The paper also shows him the true chosen bit, which this proof does not need.) -/

noncomputable section
namespace OTThreshold.Useless
open Complexity

variable {ρ : ℝ}

/-- A bit whose sign has mean `ρ`. -/
abbrev noise (ρ : ℝ) : Law F2 := bernoulliBit ((1 - ρ) / 2)

/-- The bit `m` with probability `ρ²`, and otherwise nothing. -/
abbrev erasure (ρ : ℝ) (m : F2) : Law (Option F2) := (coin (ρ ^ 2)).map fun shown => bif shown then some m else none

/-- **Lemma 14.2.** The erasure channel is less noisy than the binary symmetric channel. An estimate `mean + slope * sign`
from the noisy copy is matched, in conditional mean and variance, by `mean + slope / ρ * sign` from a bit that is not
erased. -/
theorem erasure_lessNoisy (nonneg : 0 ≤ ρ) (le_one : ρ ≤ 1) :
    LessNoisy ((unif F2).bind fun z => (noise ρ).bind fun e => (erasure ρ (z + e)).map (·, z + e))
      ((unif F2).bind fun z => (noise ρ).map fun e => (z, z + e)) := fun f => by
  refine ⟨fun seen => (f 0 + f 1) / 2 + seen.elim 0 fun m => (f 0 - f 1) / 2 / ρ * bitSign m, fun Q hQ => ?_⟩
  choose a b c concave hQ using hQ
  simp only [Law.ex_bind, Law.ex_map, ex_unif_F2, ex_bernoulliBit (p := (1 - ρ) / 2) (by linarith) (by linarith),
    ex_coin (sq_nonneg ρ) (pow_le_one₀ nonneg le_one), Bool.cond_true, Bool.cond_false, Option.elim, zero_add, add_zero,
    CharTwo.add_self_eq_zero, bitSign_zero, bitSign_one, hQ]
  rcases nonneg.eq_or_lt with rfl | pos
  · rw [div_zero]
    linarith [mul_nonneg (concave 0) (sq_nonneg (f 0 - f 1)), mul_nonneg (concave 1) (sq_nonneg (f 0 - f 1))]
  · obtain ⟨slope, h⟩ : ∃ slope, f 0 = f 1 + 2 * ρ * slope := ⟨(f 0 - f 1) / 2 / ρ, by field_simp; ring⟩
    rw [show (f 0 - f 1) / 2 / ρ = slope by rw [h]; field_simp; ring, h]
    exact le_of_eq (by ring)

/-! ## Three weak OTs -/

/-- The pair of bits that has `chosen` in the place `c` and `other` in the other place. -/
def pair (c chosen other : F2) : Sent := fun j => if j = c then chosen else other

@[simp] theorem pair_self (c chosen other : F2) : pair c chosen other c = chosen := ite_eq_left rfl

@[simp] theorem pair_other (c chosen other : F2) : pair c chosen other (1 - c) = other := ite_eq_right (by decide +revert)

theorem pair_one (chosen other : F2) : pair 1 chosen other = pair 0 other chosen := by decide +revert

/-- The receiver announces his choice and is sent that bit. -/
def announced : Source Sent Received where
  ViewA := Received × F2
  ViewB := Received × Unit
  views := (unif Received).bind fun z => (unif F2).bind fun other => (Law.pure ()).map fun y => ((z, other), (z, y))
  outA v := pair v.1.1 v.1.2 v.2
  outB v := v.1

/-- The sender announces a noisy copy `z` of her bits, and the receiver picks one of its bits in private. -/
def published (ρ : ℝ) : Source Sent Received where
  ViewA := Sent × Sent
  ViewB := Sent × F2
  views := (((unif F2).prod (unif F2)).map fun z => pair 0 z.1 z.2).bind fun z =>
    (((noise ρ).prod (noise ρ)).map fun e => pair 0 (z 0 + e.1) (z 1 + e.2)).bind fun m =>
      (unif F2).map fun c => ((z, m), (z, c))
  outA v := v.2
  outB v := (v.2, v.1 v.2)

/-- The same, except that the receiver sees the other bit through the erasure channel. -/
def erased (ρ : ℝ) : Source Sent Received where
  ViewA := Sent × Sent
  ViewB := Received × Option F2
  views := (unif F2).bind fun c => (unif F2).bind fun z => (noise ρ).bind fun e =>
    (unif F2).bind fun z' => (noise ρ).bind fun e' => (erasure ρ (z' + e')).map fun seen =>
      ((pair c z z', pair c (z + e) (z' + e')), ((c, z), seen))
  outA v := v.2
  outB v := v.1

/-- A sample of `published` may be drawn in the order of `erased`, with the choice first. -/
theorem ex_published (φ : (Sent × Sent) × Sent × F2 → ℝ) : (published ρ).views.ex φ =
    (unif F2).ex fun c => (unif F2).ex fun z => (noise ρ).ex fun e => (unif F2).ex fun z' => (noise ρ).ex fun e' =>
      φ ((pair c z z', pair c (z + e) (z' + e')), (pair c z z', c)) := by
  change ((unif F2).ex fun z => (unif F2).ex fun z' => (noise ρ).ex fun e => (noise ρ).ex fun e' => (unif F2).ex fun c =>
    φ ((pair 0 z z', pair 0 (z + e) (z' + e')), (pair 0 z z', c))) = _
  simp only [ex_unif_F2, Law.ex_eq_sum_mass (noise ρ), F2.sum_univ, pair_one]
  ring

/-- Nothing changes for the sender. -/
theorem ex_erased_sender (φ : Sent × Sent → Received → ℝ) :
    ((erased ρ).views.ex fun v => φ v.1 v.2.1) = (published ρ).views.ex fun v => φ v.1 (v.2.2, v.2.1 v.2.2) := by
  refine .trans ?_ (ex_published _).symm
  simp only [erased, Law.ex_bind, Law.ex_map, Law.ex_const, pair_self]

theorem announced_isWeakOT : announced.IsWeakOT 1 0 0 where
  sender := adv_le_one _
  receiver := adv_le fun f _ => by
    change ((unif Received).ex fun z => (unif F2).ex fun other =>
      bitSign (pair z.1 z.2 other (1 - z.1)) * f ((z, ()), pair z.1 z.2 other z.1)) ≤ 0
    simp [Law.ex_mul_const]
  error := by simp [Source.error, Source.outputs, announced, Law.pr_pure]

theorem erased_isWeakOT (nonneg : 0 ≤ ρ) (le_one : ρ ≤ 1) : (erased ρ).IsWeakOT 0 (ρ ^ 2) ((1 - ρ) / 2) := by
  have ex_noise := ex_bernoulliBit (p := (1 - ρ) / 2) (by linarith) (by linarith)
  refine ⟨adv_le fun f _ => ?_, adv_le fun f hf => ?_, ?_⟩
  · refine (ex_erased_sender fun v r => bitSign r.1 * f v).trans_le ?_
    simp [published, Law.ex_mul_const]
  · refine (unif F2).ex_le_const fun c => (unif F2).ex_le_const fun z => (noise ρ).ex_le_const fun e => ?_
    change ((unif F2).ex fun z' => (noise ρ).ex fun e' => (erasure ρ (z' + e')).ex fun seen =>
      bitSign (pair c (z + e) (z' + e') (1 - c)) * f (((c, z), seen), pair c (z + e) (z' + e') c)) ≤ _
    simp only [pair_self, pair_other, Law.ex_map, ex_unif_F2, ex_noise, ex_coin (sq_nonneg ρ) (pow_le_one₀ nonneg le_one),
      Bool.cond_true, Bool.cond_false, zero_add, add_zero, CharTwo.add_self_eq_zero, bitSign_zero, bitSign_one]
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 (hf (((c, z), some 0), z + e))).2 (sq_nonneg ρ),
      mul_le_mul_of_nonneg_left (abs_le.1 (hf (((c, z), some 1), z + e))).1 (sq_nonneg ρ)]
  · rw [Source.error, Law.pr_eq]
    simp [Source.outputs, erased, ex_noise]

theorem erased_revealsMore (nonneg : 0 ≤ ρ) (le_one : ρ ≤ 1) : (erased ρ).RevealsMore (published ρ) where
  alice f := ⟨f, fun Q _ => (ex_erased_sender fun v r => Q (v.2, r) (f v)).ge⟩
  bob f := by
    choose g hg using fun c z => erasure_lessNoisy nonneg le_one fun z' => f (pair c z z', c)
    refine ⟨fun v => g v.1.1 v.1.2 v.2, fun Q hQ => ?_⟩
    refine (ex_published fun v => Q (v.1.2, v.2.2, v.2.1 v.2.2) (f v.2)).trans_le ?_
    simp only [pair_self]
    exact (unif F2).ex_mono fun c => (unif F2).ex_mono fun z => (noise ρ).ex_mono fun e =>
      hg c z (fun other => Q (pair c (z + e) other, c, z)) fun _ => hQ _

end Useless

open Useless in
theorem useless_outputs : UselessOutputs := fun p q ε hp hq sum bound => by
  have rest : 0 < 1 - p := by linarith
  have le_one : p ≤ 1 := by linarith
  obtain ⟨ρ, nonneg, rfl⟩ : ∃ ρ, 0 ≤ ρ ∧ q = (1 - p) * ρ ^ 2 :=
    ⟨√(q / (1 - p)), Real.sqrt_nonneg _, by rw [Real.sq_sqrt (div_nonneg hq rest.le)]; field_simp⟩
  have ρ_le : ρ ≤ 1 := by
    by_contra! large
    nlinarith [mul_pos rest (show 0 < ρ ^ 2 - 1 by nlinarith)]
  rw [show (1 - p) * ρ ^ 2 * (1 - p) = ((1 - p) * ρ) ^ 2 by ring, Real.sqrt_sq (mul_nonneg rest.le nonneg)] at bound
  have weak := announced_isWeakOT.mix hp le_one (erased_isWeakOT nonneg ρ_le)
  have more := (Source.RevealsMore.refl announced).mix hp le_one (erased_revealsMore nonneg ρ_le)
  have plain : IsPlain (announced.mix p (published ρ)).views :=
    IsPlain.mix hp le_one (isPlain_public ..) (isPlain_public ..)
  exact ⟨_, weak.mono (by linarith) (by linarith) (by linarith), more.bothWays.not_isWeakOT plain.bothWays⟩

end OTThreshold
