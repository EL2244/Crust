import Froberg.GrowthOfQuotients.Defect
/-!
# The defect of one block

A power of a matrix of degree g in t reaches c powers of t from c + gj powers, j degrees lower. So the defect of a
block at the growth factor 1 is at most c times the defect of the module at 1 + gj/c. The paper proves this with the
action of SL₂. Here a count of leading coefficients takes its place, and works in every characteristic.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {σ : Type}

/-- If each of `c` consecutive values of `w` is at most the Γ + 1 values of `k` at and below it, then their average
is at most the average of the c + Γ values of `k`. -/
theorem average_le_average (w k : ℕ → ℝ) (o Γ c : ℕ) (h : ∀ a a', a' ≤ a → a ≤ a' + Γ → w a ≤ k a') :
    ((c : ℝ) + Γ) * ∑ t ∈ Finset.range c, w (o + Γ + t) ≤ c * ∑ t ∈ Finset.range (c + Γ), k (o + t) := by
  -- Repeat the p-th value of w another Γ times, and match the two lists in order. Then sum over p.
  have matching : ∀ p ∈ Finset.range c, ∑ t ∈ Finset.range c, w (o + Γ + t) + Γ * w (o + Γ + p) ≤
      ∑ t ∈ Finset.range (c + Γ), k (o + t) := by
    intro p hp
    rw [Finset.mem_range] at hp
    obtain ⟨q, rfl⟩ : ∃ q, c = p + q := ⟨c - p, by omega⟩
    rw [show p + q + Γ = p + Γ + q by omega, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_add]
    have before : ∑ t ∈ Finset.range p, w (o + Γ + t) ≤ ∑ t ∈ Finset.range p, k (o + t) :=
      Finset.sum_le_sum fun t _ => h _ _ (by omega) (by omega)
    have middle : ∑ t ∈ Finset.range Γ, w (o + Γ + p) ≤ ∑ t ∈ Finset.range Γ, k (o + (p + t)) :=
      Finset.sum_le_sum fun t ht => h _ _ (by have := Finset.mem_range.1 ht; omega) (by omega)
    have after : ∑ t ∈ Finset.range q, w (o + Γ + (p + t)) ≤
        ∑ t ∈ Finset.range q, k (o + (p + Γ + t)) :=
      Finset.sum_le_sum fun t _ => h _ _ (by omega) (by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at middle
    linarith
  have total := Finset.sum_le_sum matching
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at total
  linarith

/-- The variables v_q ⊗ t^b with b ≤ g. -/
def withPowers (g : ℕ) (v : σ → End F M) (p : Fin (g + 1) × σ) : End F (ℕ → M) :=
  .pi fun a => v p.2 ∘ₗ .proj (a + p.1.1)

theorem withPowers_apply (g : ℕ) (v : σ → End F M) (p : Fin (g + 1) × σ) (φ : ℕ → M) (a : ℕ) :
    withPowers g v p φ a = v p.2 (φ (a + p.1.1)) := rfl

theorem commute_withPowers (g : ℕ) {v : σ → End F M} (hv : ∀ i j, Commute (v i) (v j))
    (p q : Fin (g + 1) × σ) : Commute (withPowers g v p) (withPowers g v q) :=
  LinearMap.ext fun φ => funext fun a => by
    simp only [End.mul_apply, withPowers_apply]
    rw [(hv p.2 q.2).apply_comm, Nat.add_right_comm]

/-- A product of `j` of these variables can move a leading coefficient down by any distance up to gj. -/
theorem lowerBy_leading_le (g : ℕ) (v : σ → End F M) (P : Submodule F (ℕ → M)) (j a a' : ℕ) (h : a' ≤ a)
    (h' : a ≤ a' + g * j) : lowerBy v j (leading P a) ≤ leading (lowerBy (withPowers g v) j P) a' := by
  induction j generalizing a' with
  | zero =>
    obtain rfl : a' = a := by omega
    exact le_rfl
  | succ j ih =>
    rw [Nat.mul_succ] at h'
    obtain ⟨b, hb, h1, h2⟩ : ∃ b, b < g + 1 ∧ a' + b ≤ a ∧ a ≤ a' + b + g * j :=
      ⟨a - a' - g * j, by omega, by omega, by omega⟩
    rw [lowerBy_succ, lowerBy_succ]
    refine lowerOnce_le fun q m hm => ?_
    obtain ⟨φ, hφ, hz, rfl⟩ := mem_leading.1 (ih _ h1 h2 hm)
    refine mem_leading.2 ⟨_, mem_lowerOnce (withPowers g v) (⟨b, hb⟩, q) hφ, fun t ht => ?_, rfl⟩
    show v q (φ (t + b)) = 0
    rw [hz _ (Nat.add_lt_add_right ht b), map_zero]

/-- The defect of `c` consecutive powers of t. -/
theorem defectLE_block [Finite σ] {v : σ → End F M} {T : Submodule F M} [FiniteDimensional F T] {g j c o : ℕ}
    (hc : 1 ≤ c) (ho : g * j ≤ o) {b : ℝ} (h : DefectLE v T j (1 + g * j / c) b) :
    DefectLE (withPowers g v) (supportedOn (Finset.Ico o (o + c)) T) j 1 (c * b) := by
  intro P hP
  obtain ⟨o, rfl⟩ : ∃ o', o = o' + g * j := ⟨o - g * j, by omega⟩
  have := Submodule.finiteDimensional_of_le hP
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have upper := (dim_le_sum_leading P _ fun φ hφ => (hP hφ).2).trans
    (Finset.sum_le_sum fun a _ => h (leading P a) (leading_le fun φ hφ => (hP hφ).1 a))
  have lower := sum_leading_le_dim (lowerBy (withPowers g v) j P) (Finset.Ico o (o + (c + g * j)))
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at upper lower
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at upper
  have average := (average_le_average (fun a => dim (lowerBy v j (leading P a)))
    (fun a => dim (leading (lowerBy (withPowers g v) j P) a)) o (g * j) c
    fun a a' h h' => dim_mono (lowerBy_leading_le g v P j a a' h h')).trans
    (mul_le_mul_of_nonneg_left lower hc'.le)
  have e : (c : ℝ) + (g * j : ℕ) = c * (1 + g * j / c) := by
    rw [Nat.cast_mul, mul_add, mul_one, mul_div_cancel₀ _ hc'.ne']
  rw [e, mul_assoc] at average
  rw [one_mul]
  exact upper.trans (add_le_add (le_of_mul_le_mul_left average hc') le_rfl)

end Froberg.Dual
