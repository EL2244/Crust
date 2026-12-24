import HypercubeSlicing.Slicing.Experiment
import HypercubeSlicing.Background.Pairing

/-!
# When the spread is small (Lemma 3.2)

A vector `k` with a small spread takes as its partner `k - e_g`, where `P_k / ℓ_g` is its largest quotient. The `i`th
coordinate has a large influence on this quotient (Step 1), and no partner is shared, because `‖P_k‖` is log-convex in `k`
(Step 2).

In Step 1 a square is completed on each edge, where the paper uses the Cauchy–Schwarz inequality. This avoids square roots.
-/

namespace HypercubeSlicing

open Finset Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {ℓ : Fin m → Hyperplane ι} {ν : Law (Fin m → ℕ)}
  {k l : Fin m → ℕ} {g h : Fin m} {i : ι}

/-! ## Step 1: a large influence -/

/-- If `Q` has its weight in a slab around `ℓ` that is thinner than one step, then a step changes `Q` a lot. -/
theorem le_Inf_of_thin_slab (ℓ : Hyperplane ι) {Q : Vertex ι → ℝ} (hℓ : ∀ x, ℓ.eval x ≠ 0) (hQ : ∀ x, Q x ≠ 0)
    (thin : 8 * normSq (fun x => ℓ.eval x * Q x) ≤ ℓ.w i ^ 2 * normSq Q) : 4 / 7 ≤ Inf i Q := by
  have step_pos : 0 < ℓ.w i ^ 2 :=
    pos_of_mul_pos_left (by linarith [normSq_pos fun x => mul_ne_zero (hℓ x) (hQ x)]) (normSq_nonneg Q)
  -- The two ends of an edge cannot both be close to the hyperplane.
  have edges : ∑ x, (4 / 3 * ℓ.w i ^ 2 * Q x ^ 2 - 6 * (ℓ.eval x * Q x) ^ 2) ≤
      ∑ x, ℓ.w i ^ 2 * (Q x - Q (flipAt i x)) ^ 2 := by
    refine sum_le_sum_of_edges i fun x => ?_
    rw [flipAt_flipAt, ← ℓ.step_sq x i]
    generalize flipAt i x = y
    linarith [sq_nonneg ((ℓ.eval x - ℓ.eval y) * Q y - 3 * ℓ.eval x * Q x),
      sq_nonneg ((ℓ.eval y - ℓ.eval x) * Q x - 3 * ℓ.eval y * Q y)]
  simp only [sum_sub_distrib, ← mul_sum] at edges
  rw [Inf, le_div_iff₀ (normSq_pos hQ)]
  refine le_of_mul_le_mul_left ?_ step_pos
  have := mul_pos step_pos (normSq_pos hQ)
  simp only [normSq] at *
  linarith

theorem le_Inf_quotient (hℓ : MissesVertices ℓ) (hk : AllPositive k)
    (small : 8 * normSq (P ℓ k) ≤ quotientSize ℓ i k g) : 4 / 7 ≤ Inf i (P ℓ (k - e g)) :=
  le_Inf_of_thin_slab (ℓ g) (hℓ g) (hℓ.P_ne_zero _) (by rwa [funext (P_eq_mul_quotient ℓ hk g)] at small)

/-! ## Step 2: no partner is shared -/

/-- `g` is the least index at which the quotient of `P_k` is largest. -/
structure Prefers (ℓ : Fin m → Hyperplane ι) (i : ι) (k : Fin m → ℕ) (g : Fin m) : Prop where
  largest : ∀ h, quotientSize ℓ i k h ≤ quotientSize ℓ i k g
  first : ∀ h < g, quotientSize ℓ i k h < quotientSize ℓ i k g

theorem exists_prefers [Nonempty (Fin m)] (ℓ : Fin m → Hyperplane ι) (i : ι) (k : Fin m → ℕ) : ∃ g, Prefers ℓ i k g := by
  obtain ⟨g, largest, least⟩ := Set.exists_min_image {g | ∀ h, quotientSize ℓ i k h ≤ quotientSize ℓ i k g} id
    (Set.toFinite _) (Finite.exists_max _)
  exact ⟨g, largest, fun h earlier => lt_of_not_ge fun tie => (least h fun f => (largest f).trans tie).not_gt earlier⟩

/-- By the Cauchy–Schwarz inequality, the norm of `P_k` cannot peak at the midpoint of two vectors. -/
theorem normSq_midpoint (ℓ : Fin m → Hyperplane ι) {a b c : Fin m → ℕ} (mid : c + c = a + b) :
    normSq (P ℓ c) ^ 2 ≤ normSq (P ℓ a) * normSq (P ℓ b) := by
  have product (x : Vertex ι) : P ℓ c x ^ 2 = P ℓ a x * P ℓ b x := by rw [sq, ← P_add, mid, P_add]
  simp only [normSq, product]
  exact sum_mul_sq_le_sq_mul_sq ..

/-- The collision of Figure 3 cannot happen: the shared partner would lie midway between `k - e_h` and `l - e_g`, and
would have been preferred to both. -/
theorem no_collision (hℓ : MissesVertices ℓ) (hk : AllPositive k) (hl : AllPositive l) (hg : Prefers ℓ i k g)
    (hh : Prefers ℓ i l h) (earlier : g < h) : k - e g ≠ l - e h := by
  intro shared
  have mid : (k - e g) + (k - e g) = (k - e h) + (l - e g) := by
    funext f
    have := congrFun shared f
    have := hk f
    have := hl f
    grind [Pi.add_apply, sub_e_apply]
  have nonneg : 0 ≤ quotientSize ℓ i l g := mul_nonneg (sq_nonneg _) (normSq_nonneg _)
  have step_pos : 0 < (ℓ h).w i ^ 2 := pos_of_mul_pos_left (nonneg.trans_lt (hh.first g earlier)) (normSq_nonneg _)
  have pos : 0 < quotientSize ℓ i k h := mul_pos step_pos (normSq_pos (hℓ.P_ne_zero _))
  have peak : quotientSize ℓ i k h * quotientSize ℓ i l g < quotientSize ℓ i k g * quotientSize ℓ i l h :=
    mul_lt_mul' (hg.largest h) (hh.first g earlier) nonneg (pos.trans_le (hg.largest h))
  simp only [quotientSize, ← shared] at peak
  linarith [mul_le_mul_of_nonneg_left (normSq_midpoint ℓ mid) (sq_nonneg ((ℓ g).w i * (ℓ h).w i))]

theorem eq_of_same_partner (hℓ : MissesVertices ℓ) (hk : AllPositive k) (hl : AllPositive l) (hg : Prefers ℓ i k g)
    (hh : Prefers ℓ i l h) (shared : k - e g = l - e h) : k = l := by
  obtain earlier | rfl | later := lt_trichotomy g h
  · exact absurd shared (no_collision hℓ hk hl hg hh earlier)
  · exact eq_of_sub_e_eq hk hl shared
  · exact absurd shared.symm (no_collision hℓ hl hk hh hg later)

/-! ## The lemma -/

/-- **Lemma 3.2.** A small spread is at most twice as likely as a large influence, to which Markov's inequality applies. -/
theorem pr_smallSpread_le (hℓ : MissesVertices ℓ) (hν : Admissible ν) (i : ι) :
    ν.pr (fun k => AllPositive k ∧ SmallSpread ℓ i k) ≤ 7 / 2 * ν.ex fun k => Inf i (P ℓ k) := by
  have pairing : ν.pr (fun k => AllPositive k ∧ SmallSpread ℓ i k) ≤ 2 * ν.pr fun k => 4 / 7 ≤ Inf i (P ℓ k) := by
    refine pr_le_of_partners ν zero_le_two (fun k b => ∃ g, Prefers ℓ i k g ∧ b = k - e g) ?_ ?_
    · rintro k ⟨hk, h, small⟩
      have : Nonempty (Fin m) := ⟨h⟩
      obtain ⟨g, hg⟩ := exists_prefers ℓ i k
      exact ⟨_, ⟨g, hg, rfl⟩, le_Inf_quotient hℓ hk (small.trans (hg.largest h)), hν.mass_le k hk g⟩
    · rintro k l _ ⟨hk, -⟩ ⟨hl, -⟩ ⟨g, hg, rfl⟩ ⟨h, hh, shared⟩
      exact eq_of_same_partner hℓ hk hl hg hh shared
  have markov := ν.pr_ge_le (fun k => Inf_nonneg i (P ℓ k)) (c := 4 / 7) (by norm_num)
  linarith

end HypercubeSlicing
