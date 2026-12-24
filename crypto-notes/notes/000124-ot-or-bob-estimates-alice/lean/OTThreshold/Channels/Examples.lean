import OTThreshold.PlainCommunication.Plain

/-! # The parameters of a few sources (Table 2 and Section 10.4) -/

noncomputable section
namespace OTThreshold
open Complexity

variable {V : Type} {s t γ : ℝ}

/-! ## A bit that is known up to an error -/

/-- Given any view `v`, the bit differs from `guess v` with probability `γ`. -/
def KnownUpTo (μ : Law (V × F2)) (γ : ℝ) : Prop := ∃ guess : V → F2, IsCondMean μ fun v => (1 - 2 * γ) * bitSign (guess v)

theorem KnownUpTo.adv₂_eq {μ : Law (V × F2)} (h : KnownUpTo μ γ) : adv₂ μ = (1 - 2 * γ) ^ 2 := by
  obtain ⟨_, h⟩ := h
  simp [h.adv₂_eq, mul_pow]

theorem KnownUpTo.confidence_eq {Ω : Type} {μ : Law Ω} {view : Ω → V} {bit : Ω → F2}
    (h : KnownUpTo (μ.map fun ω => (view ω, bit ω)) γ) (le : γ ≤ 1 / 2) {ω : Ω} (hω : ω ∈ μ.support) :
    confidence (μ.map fun ω => (view ω, bit ω)) (view ω) = 1 - γ := by
  obtain ⟨_, h⟩ := h
  rw [confidence, h.condMean_eq (p := (view ω, bit ω)) (Law.mem_support_map.2 ⟨ω, hω, rfl⟩), abs_mul, abs_bitSign,
    abs_of_nonneg (by linarith)]
  ring

/-! ## Two noisy copies of a public coin -/

theorem isPlain_noisyCopies (s t : ℝ) : IsPlain (noisyCopies s t).views :=
  isPlain_public (unif F2) (fun z => (bernoulliBit s).map (z + ·)) fun z => (bernoulliBit t).map (z + ·)

theorem noisyCopies_forAlice (s : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : KnownUpTo (noisyCopies s t).forAlice t :=
  ⟨Prod.fst, fun f => (unif F2).ex_congr fun z => (bernoulliBit s).ex_congr fun e => by
    change ((bernoulliBit t).ex fun e' => bitSign (z + e') * f (z, z + e)) =
      (bernoulliBit t).ex fun _ => (1 - 2 * t) * bitSign z * f (z, z + e)
    simp only [ex_bernoulliBit h0 h1, bitSign_add, bitSign_zero, bitSign_one]
    ring⟩

theorem noisyCopies_forBob (t : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : KnownUpTo (noisyCopies s t).forBob s := by
  have symm : (noisyCopies s t).forBob = (noisyCopies t s).forAlice := Law.ext' fun φ =>
    (unif F2).ex_congr fun z => (bernoulliBit s).ex_comm (bernoulliBit t) fun e e' => φ ((z, z + e'), z + e)
  exact symm ▸ noisyCopies_forAlice t h0 h1

theorem correlation_noisyCopies (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (noisyCopies s t).correlation = (1 - 2 * s) * (1 - 2 * t) := by
  change ((unif F2).ex fun z => (bernoulliBit s).ex fun e => (bernoulliBit t).ex fun e' =>
    bitSign (z + e) * bitSign (z + e')) = _
  simp only [ex_unif_F2, ex_bernoulliBit s0 s1, ex_bernoulliBit t0 t1, bitSign_add, bitSign_zero, bitSign_one]
  ring

/-! ## Rabin's channel -/

/-- Rabin's channel has `α = a = 1/2` and `b = 1/4`. Alice's estimate is `±1` or `0`, and Bob's is `±1/2`. -/
theorem rabinChannel_parameters :
    rabinChannel.correlation = 1 / 2 ∧ adv₂ rabinChannel.forAlice = 1 / 2 ∧ adv₂ rabinChannel.forBob = 1 / 4 := by
  have alice : IsCondMean rabinChannel.forAlice fun v : Bool × F2 => if v.1 then bitSign v.2 else 0 := fun f => by
    simp [Source.forAlice, rabinChannel, ex_unif_F2, ex_unif_bool]
    ring
  have bob : IsCondMean rabinChannel.forBob fun y : F2 => bitSign y / 2 := fun f => by
    simp [Source.forBob, rabinChannel, ex_unif_F2, ex_unif_bool]
    ring
  rw [alice.adv₂_eq, bob.adv₂_eq]
  unfold rabinChannel
  norm_num [Source.correlation, Source.forAlice, Source.forBob, ex_unif_F2, ex_unif_bool]

end OTThreshold
