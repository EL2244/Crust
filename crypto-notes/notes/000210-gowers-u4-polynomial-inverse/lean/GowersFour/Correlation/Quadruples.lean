import GowersFour.Correlation.Norms
import GowersFour.FreimanRuzsa.Exact
/-!
# A faint trace of additivity (Step 1 of Proposition 8.3)

Suppose that many derivatives `Δ a f` correlate with phases `ω ^ Q a`. Two applications of Cauchy–Schwarz remove `f`,
and show that for many additive quadruples the alternating sum of the `Q a`, suitably shifted, is biased. This does not
depend on the degree of the `Q a`, so it serves for both `U³` and `U⁴`.
-/

noncomputable section

open BigOperators Finset Law ComplexConjugate

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G W : Type} [AddCommGroup G] [Fintype G] [AddCommGroup W] {f : G → ℂ}

/-- Two applications of Cauchy–Schwarz remove `f`, and leave the product of `g` over an additive quadruple. -/
theorem remove_function (hf : OneBounded f) (g : G → G → ℂ) :
    ‖𝔼 a, 𝔼 x, Δ a f x * g a x‖ ^ 4 ≤ 𝔼 a, 𝔼 s, 𝔼 t, ‖𝔼 y, Δ s (fun a => Δ t (g · (y - a)) a) a‖ :=
  calc _ = ‖𝔼 a, 𝔼 x, conj (f x) * (f (x + a) * g a x)‖ ^ 4 := by simp only [Δ, mul_assoc, mul_left_comm]
    _ ≤ 𝔼 t, ‖𝔼 a, 𝔼 x, Δ t (fun a => f (x + a) * g a x) a‖ ^ 2 := van_der_corput hf.conj _ 2
    _ = 𝔼 t, ‖𝔼 a, 𝔼 y, Δ t f y * Δ t (g · (y - a)) a‖ ^ 2 :=
      expect_congr rfl fun t _ => congrArg (‖·‖ ^ 2) <| expect_congr rfl fun a _ => by
        rw [← mean_add_right a fun y => Δ t f y * Δ t (g · (y - a)) a]
        simp only [Δ_mul, add_sub_cancel_right]
        simp only [Δ, add_assoc]
    _ ≤ 𝔼 t, 𝔼 s, 𝔼 a, ‖𝔼 y, Δ s (fun a => Δ t (g · (y - a)) a) a‖ :=
      expect_le_expect fun t _ => (van_der_corput (hf.deriv t) (fun y a => Δ t (g · (y - a)) a) 1).trans <|
        expect_le_expect fun s _ => (pow_one _).trans_le (RCLike.norm_expect_le (K := ℂ))
    _ = 𝔼 t, 𝔼 a, 𝔼 s, ‖𝔼 y, Δ s (fun a => Δ t (g · (y - a)) a) a‖ := expect_congr rfl fun _ _ => expect_comm _ _ _
    _ = _ := (expect_comm _ _ _).trans (expect_congr rfl fun _ _ => expect_comm _ _ _)

/-- Let `φ a` be the leading part of `Q a`, in the sense that a biased alternating sum of the `Q a` forces the
alternating sum of the `φ a` to be `Small`. Then `φ` respects many quadruples up to a `Small` error. -/
theorem many_quadruples (hf : OneBounded f) {A : Set G} {Q : G → G → ZMod p} {r : ℝ} (dense : Large p r Pr[a, a ∈ A])
    (correlates : ∀ a ∈ A, Large p r (correlation (Δ a f) fun x => ω (Q a x))) (φ : G → W) (Small : W → Prop)
    (leading : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A, ∀ u v,
      Large p (8 * r + 1) ‖𝔼 y, ω (Q a₁ (u + y) + Q a₂ (v + y) - Q a₃ (u + y) - Q a₄ (v + y))‖ →
        Small (φ a₁ + φ a₂ - φ a₃ - φ a₄)) :
    Large p (8 * r + 1) (quadrupleRate A φ Small) := by
  classical
  -- The factor `θ a` rotates each correlation to the positive axis, and vanishes outside `A`.
  let c (a : G) := 𝔼 x, Δ a f x * conj (ω (Q a x))
  let θ (a : G) : ℂ := if a ∈ A then ‖c a‖ / c a else 0
  have size (a) : ‖θ a‖ = if a ∈ A then 1 else 0 := by
    by_cases ha : a ∈ A
    · simpa [θ, ha] using norm_pos_iff.1 (correlates a ha).pos
    · simp [θ, ha]
  have rotate (a) : 𝔼 x, Δ a f x * (conj (ω (Q a x)) * θ a) = (if a ∈ A then ‖c a‖ else 0 : ℝ) := by
    simp only [← mul_assoc, ← expect_mul, θ]
    split_ifs with ha
    exacts [mul_div_cancel₀ _ (norm_pos_iff.1 (correlates a ha).pos), mul_zero _]
  have large := dense.mean (X := fun a => if a ∈ A then ‖c a‖ else 0) (fun a ha => (correlates a ha).trans (ite_eq_left ha).ge)
    fun a => by split_ifs <;> simp
  rw [← Complex.norm_of_nonneg large.pos.le, Complex.ofReal_expect, ← expect_congr rfl fun a _ => rotate a] at large
  let bias (a s t : G) :=
    ‖𝔼 y, ω (Q (a + s) (-(a + s) + y) + Q (a + t) (-a + y) - Q (a + s + t) (-(a + s) + y) - Q a (-a + y))‖
  let inside (a s t : G) := a + s ∈ A ∧ a + t ∈ A ∧ a + s + t ∈ A ∧ a ∈ A
  have expand (a s t : G) : ‖𝔼 y, Δ s (fun a => Δ t (fun b => conj (ω (Q b (y - a))) * θ b) a) a‖ =
      if inside a s t then bias a s t else 0 :=
    calc _ = ‖conj (θ (a + s)) * conj (θ (a + t)) * θ (a + s + t) * θ a‖ * bias a s t := by
          rw [← norm_mul, mul_expect]
          refine congrArg _ (expect_congr rfl fun y _ => ?_)
          simp only [Δ, neg_add_eq_sub, AddChar.map_sub_eq_mul_conj, AddChar.map_add_eq_mul, map_mul, Complex.conj_conj]
          ring
      _ = _ := by
          simp only [norm_mul, Complex.norm_conj, size, inside, ite_and, ite_mul, one_mul, zero_mul]
  have mean := ((large.pow 4).mono (s := 8 * r) (by push_cast; linarith)).trans (remove_function hf _)
  simp only [expand] at mean
  have popular := Large.popular (p := p) (r := 8 * r) (α := G × G × G)
    (X := fun q => if inside q.1 q.2.1 q.2.2 then bias q.1 q.2.1 q.2.2 else 0) (by simpa only [mean_prod] using mean)
    fun q => by split_ifs; exacts [(oneBounded_phase _).norm_mean_le, zero_le_one]
  refine popular.trans (pr_mono _ fun ⟨a, s, t⟩ h => ?_)
  split_ifs at h with mem
  exacts [⟨mem, leading _ mem.1 _ mem.2.1 _ mem.2.2.1 _ mem.2.2.2 _ _ h⟩, (lt_irrefl _ h.pos).elim]

end GowersFour
