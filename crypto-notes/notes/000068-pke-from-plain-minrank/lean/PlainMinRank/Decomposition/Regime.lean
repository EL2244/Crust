import PlainMinRank.Decomposition.NarrowPads
import PlainMinRank.Decomposition.Independent

/-!
# Proposition 10.1 with constant parameters

When all exponents are constants, Step 1 leaves a constant number of terms, and the proposition takes a simple form. The other
files do not use this form. It is the one that the reduction from MinRank to learning parity with noise cites.
-/

noncomputable section
namespace PlainMinRank.HasPadsOfAllShapes
open Filter

variable {l : Filter Scale} [Regime l] {ρ lam g₀ : ℕ}

/-- **Step 1.** The length of the secret depends on the gain `a` and the ratio `F`, but not on the side of the matrices. -/
theorem narrow_pad (pads : HasPadsOfAllShapes l ρ lam g₀) (F a : ℕ) :
    ∃ K : ℕ, ∀ᶠ ν : ℕ in atTop, ∀ᶠ s in l, ∀ N n, s.q = 2 ^ N → n ≤ N * (F * ν) →
      s.tests.Pad (V := Fin (2 ^ n) → Mat (s.q ^ ν) (s.q ^ ν)) s.ε (s.q ^ K) (narrow Fin.val n (s.q ^ (ν - a))) := by
  obtain ⟨g, hg⟩ : ∃ g, g = g₀ + a + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = F * (2 * (3 * lam + 2)) := ⟨_, rfl⟩
  refine ⟨1 + (ρ * g + 2) * (k + 1), (eventually_ge_atTop ((3 * lam + 2) * (ρ * g + g))).mono fun ν wide => ?_⟩
  obtain ⟨h, h_le, h_gt⟩ : ∃ h, (3 * lam + 2) * h ≤ ν ∧ ν < (3 * lam + 2) * (h + 1) :=
    ⟨_, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by omega)⟩
  have site : ρ * g + g < h + 1 := Nat.lt_of_mul_lt_mul_left (wide.trans_lt h_gt)
  have digits : F * ν ≤ h * k := by
    have : ν ≤ (3 * lam + 2) * (2 * h) := h_gt.le.trans (Nat.mul_le_mul_left _ (by omega))
    rw [hk]
    linarith [Nat.mul_le_mul_left F this]
  have side : 2 * g ≤ ν := by linarith [Nat.zero_le (lam * h), Nat.zero_le (ρ * g)]
  have squares := (Set.finite_le_nat (ν + k * h)).eventually_all.2 fun e _ =>
    eventually_imp_distrib_left.2 (pads e (3 * h) g (by omega) (by omega))
  refine Regime.absorb (1 + (1 + (ρ * g + 2) * (k + 1))) ?_
  filter_upwards [squares, Regime.pos l, Regime.large (l := l) ((2 * k + 3) ^ (k * (ν + k * h) + 1)),
    Regime.large (l := l) (ν + k * h + 2)] with s squares ε_pos nodes bonds N n unit middle
  have q_pos : 0 < s.q := by omega
  have pos := Nat.pow_pos (n := ρ * g) q_pos
  refine (PlainMinRank.narrow_pad (g := g) (h := h) (k := k) (rounds := k * (ν + k * h) + 1) unit (by omega) side pos
    (middle.trans (Nat.mul_le_mul_left N digits)) (Nat.le_mul_of_pos_right _ (by omega)) ?_ ?_ fun e low high =>
      squares e high (by linarith [Nat.zero_le (ρ * g)])).mono ?_ le_rfl subset_rfl
  · rw [pow_add s.q 1, pow_one, pow_mul s.q _ (k + 1)]
    refine Nat.mul_le_mul nodes (Nat.pow_le_pow_left ?_ _)
    calc _ ≤ s.q * (s.q ^ (ρ * g) * s.q) :=
          Nat.mul_le_mul (by omega) (le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ s.q by omega)))
      _ = _ := by ring
  · exact (Nat.mul_le_mul_right _ nodes).trans ((pow_succ' s.q _).ge.trans (Nat.pow_le_pow_right q_pos (by omega)))
  · rw [pow_add s.q 1 (1 + _), pow_one, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ s.q)) (by positivity)

/-- **Step 2.** The same holds with independent public tensors, secret and noise. -/
theorem narrow_productPad (pads : HasPadsOfAllShapes l ρ lam g₀) (hints : ∀ k, ∃ g, HasHints l g k) (F a : ℕ) :
    ∃ K : ℕ, ∀ᶠ ν : ℕ in atTop, ∀ᶠ s in l, ∀ N n, s.q = 2 ^ N → n ≤ N * (F * ν) → ∃ K' ≤ s.q ^ K,
      s.tests.ProductPad (V := Fin (2 ^ n) → Mat (s.q ^ ν) (s.q ^ ν)) s.ε K' (narrow Fin.val n (s.q ^ (ν - a))) := by
  obtain ⟨k, input⟩ := pads.narrow_pad F (a + 2)
  obtain ⟨g, hint⟩ := hints k
  obtain ⟨G, hG⟩ : ∃ G, G = g + k + 2 := ⟨_, rfl⟩
  obtain ⟨k', gate⟩ := pads.narrow_pad F (a + G + 1)
  refine ⟨G + k' + 1, ?_⟩
  filter_upwards [input, gate, eventually_ge_atTop (a + G + 1)] with ν input gate wide
  refine Regime.absorb (G + 1) ?_
  filter_upwards [input, gate, hint, Regime.pos l, Regime.large (l := l) 5]
    with s input gate ⟨M, inputs, gates, few, hint⟩ ε_pos five N n unit middle
  have le {a b : ℕ} (h : a ≤ b) : s.q ^ a ≤ s.q ^ b := Nat.pow_le_pow_right (by omega) h
  have spare {a b : ℕ} (h : a < b) : s.q ^ a * 5 ≤ s.q ^ b := (Nat.mul_le_mul_left _ five).trans (le h)
  have times {a : ℕ} : M * s.q ^ a ≤ s.q ^ (a + 1) := (Nat.mul_le_mul_right _ inputs).trans (pow_succ' s.q a).ge
  have wires : M ≤ s.q ^ G := inputs.trans (Nat.le_self_pow (by omega) _)
  refine hint.narrow_productPad (G := s.q ^ G) ?gates (input N n unit middle) (gate N n unit middle) ?length ?rank ?loss
  case gates =>
    linarith [@times k, spare (show g < G by omega), spare (show k + 1 < G by omega), Nat.zero_le (s.q ^ G)]
  case length =>
    rw [← pow_add]
    linarith [le (Nat.le_add_right G k'), spare (Nat.lt_add_one (G + k')), Nat.zero_le (s.q ^ G)]
  case rank =>
    rw [← pow_add]
    linarith [@times (ν - (a + 2)), spare (show ν - (a + 2) + 1 < ν - a by omega),
      spare (show G + (ν - (a + G + 1)) < ν - a by omega), Nat.zero_le (s.q ^ (ν - a))]
  case loss =>
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ε_pos.le
    linarith [spare (Nat.lt_add_one G), Nat.one_le_pow G s.q (by omega)]

/-- **Proposition 10.1.** However long the middle is beside the two ends, the rank at every cut can be made smaller than the
side of the matrices by any power of `q`. -/
theorem decomposition (pads : HasPadsOfAllShapes l ρ lam g₀) (hints : ∀ k, ∃ g, HasHints l g k) (F a : ℕ) :
    ∀ᶠ ν : ℕ in atTop, ∀ R : ℕ, ∀ᶠ s in l, ∀ N n, s.q = 2 ^ N → n ≤ N * (F * ν) →
      s.tests.Decomposition s.ε n (s.q ^ (R + ν)) (s.q ^ (3 * ν)) (s.q ^ (R + ν - a)) := by
  obtain ⟨K, pad⟩ := pads.narrow_productPad hints F (a + 1)
  filter_upwards [pad, eventually_ge_atTop (K + a + 1)] with ν pad wide R
  refine Regime.absorb (R + R) ?_
  filter_upwards [pad, Regime.hasTiling l R, Regime.large (l := l) 1] with s pad tiling q_pos N n unit middle
  obtain ⟨K', few, pad⟩ := pad N n unit middle
  rw [pow_add s.q R ν, pow_add s.q R R]
  refine (pad.decomposition tiling).mono le_rfl ((Nat.mul_le_mul_right _ few).trans ?_) ?_ <;> simp only [← pow_add] <;>
    exact Nat.pow_le_pow_right q_pos (by omega)

end PlainMinRank.HasPadsOfAllShapes
