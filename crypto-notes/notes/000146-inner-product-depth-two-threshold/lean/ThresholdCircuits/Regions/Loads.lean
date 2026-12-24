import ThresholdCircuits.Regions.TokenNet
import ThresholdCircuits.Explicit.System
import ThresholdCircuits.Geometry.Statements

/-!
# Finitely many loads are enough

The geometry reroutes each load on a cluster, but by a scheme of its own, and we can afford only finitely many schemes.
So we round: every load is at most a multiple of one of finitely many *rerouting loads*, with a constant loss in `ℓ₂`.
When a scheme fails, we lay its wires along paths.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {Γ G : Type} [Fintype Γ] [Fintype G] {step : G → Γ → Γ}

/-- A graph with a Poincaré inequality is connected. -/
theorem Poincare.connected {C₀ : ℕ} (h : Poincare step C₀) {α : Sort*} (f : Γ → α) (hf : ∀ g a, f (step g a) = f a)
    (a b : Γ) : f b = f a := by
  classical
  let indicator (b : Γ) : ℝ := if f b = f a then 1 else 0
  have : (indicator a - indicator b) ^ 2 ≤ 0 :=
    calc _ ≤ ∑ b, (indicator a - indicator b) ^ 2 :=
          single_le_sum (f := fun b => (indicator a - indicator b) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
      _ ≤ ∑ a, ∑ b, (indicator a - indicator b) ^ 2 :=
          single_le_sum (f := fun a => ∑ b, (indicator a - indicator b) ^ 2) (fun _ _ => by positivity) (mem_univ a)
      _ ≤ 0 := (h indicator).trans_eq (by simp [indicator, hf])
  by_contra ne
  norm_num [indicator, ne] at this

/-- Any load can be laid along paths. -/
theorem exists_paths (poincare : Poincare step 1) (invol : ∀ g a, step g (step g a) = a) (y : Load Γ) :
    Achieves y {o | ∃ n, o.1 = loadOn (edgeEnds step) n} := by
  classical
  let OnEdges (y : Load Γ) : Prop := Achieves y {o | ∃ n, o.1 = loadOn (edgeEnds step) n}
  have add {y y' : Load Γ} (h : OnEdges y) (h' : OnEdges y') : OnEdges (y + y') := by
    have first : Achieves (y + y') {o | ∃ n, o.1 = y' + loadOn (edgeEnds step) n} :=
      Achieves.add h y' fun o ⟨n, e⟩ => ⟨n, by rw [e]⟩
    refine first.trans fun o ⟨n, e⟩ => e ▸ Achieves.add h' _ fun o ⟨n', e⟩ => ⟨n + n', ?_⟩
    simp only [e, loadOn, Pi.add_apply, add_nsmul, sum_add_distrib]
  have edge (g a) : OnEdges {(a, step g a)} := by
    refine Achieves.refl ⟨fun e => if e = (g, a) then 1 else 0, ?_⟩
    rw [loadOn, Fintype.sum_eq_single (g, a) fun _ ne => by simp [ne]]
    simp [edgeEnds]
  have loop (a) : OnEdges {(a, a)} := (Achieves.loop a).mono (by rintro _ rfl; exact ⟨0, by simp [loadOn]⟩)
  have next (g a b) (h : OnEdges {(a, b)}) : OnEdges {(step g a, b)} :=
    (Achieves.subdivide _ _ a).trans (by rintro _ rfl; exact add (edge g a) h)
  have wire (a b) : OnEdges {(a, b)} := (poincare.connected (fun a => OnEdges {(a, b)})
    (fun g a => propext ⟨fun h => invol g a ▸ next g _ b h, next g a b⟩) b a).mpr (loop b)
  induction y using Multiset.induction_on with
  | empty => exact .refl ⟨0, by simp [loadOn]⟩
  | cons e y ih => exact add (wire e.1 e.2) ih

/-- The loads `x a` cover all loads. Rerouting `x a` gives a traffic of `traffic a`, and in all we lose the factor
`C₀`. -/
def Covers {α : Type} (x : α → Γ × Γ → ℕ) (traffic : α → ℕ) (C₀ C : ℕ) : Prop :=
  ∀ y : Γ × Γ → ℕ, ∃ a t, 1 ≤ t ∧ t ≤ ∑ e, y e + C ∧ (∀ e, y e ≤ t * x a e) ∧
    t ^ 2 * traffic a ≤ C₀ * Fintype.card Γ * ∑ e, y e ^ 2 + C

/-- Divide a load by its root mean square `s`, and round up. -/
theorem exists_profile [Nonempty Γ] (y : Γ × Γ → ℕ) :
    ∃ (s : ℕ) (σ : Γ × Γ → Fin (Fintype.card Γ + 1)), s ≤ ∑ e, y e ∧ (∀ e, y e ≤ (s + 1) * ((σ e).1 + 1)) ∧
      (s + 1) ^ 2 * ∑ e, ((σ e).1 + 1) ^ 2 ≤ 6 * ∑ e, y e ^ 2 + 4 * Fintype.card Γ ^ 2 := by
  have pos := pow_pos (Fintype.card_pos (α := Γ)) 2
  obtain ⟨s, low, high⟩ :
      ∃ s, Fintype.card Γ ^ 2 * s ^ 2 ≤ ∑ e, y e ^ 2 ∧ ∑ e, y e ^ 2 < Fintype.card Γ ^ 2 * (s + 1) ^ 2 :=
    ⟨_, (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans (Nat.mul_div_le ..),
      (Nat.lt_mul_div_succ _ pos).trans_le (Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' _))⟩
  have small (e) : y e ≤ (s + 1) * Fintype.card Γ := (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
    (single_le_sum (f := (y · ^ 2)) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans (high.le.trans_eq (by ring))
  refine ⟨s, fun e => ⟨y e / (s + 1), Nat.lt_succ_of_le (Nat.div_le_of_le_mul (small e))⟩, ?_,
    fun e => (Nat.lt_mul_div_succ _ s.succ_pos).le, ?_⟩
  · exact (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
      ((Nat.le_mul_of_pos_left _ pos).trans low).trans (sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _)
  · have each (e) : (s + 1) ^ 2 * (y e / (s + 1) + 1) ^ 2 ≤ 2 * y e ^ 2 + (4 * s ^ 2 + 4) := by
      linarith only [Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_div_le (y e) (s + 1)) (s + 1)) 2,
        two_mul_le_add_sq (y e) (s + 1), two_mul_le_add_sq s 1]
    have sum := sum_le_sum (s := univ) fun e _ => each e
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, smul_eq_mul] at sum
    exact sum.trans (by linarith only [low])

/-- The multiples `r σ` of the profiles `σ` cover all loads, however large the numbers `r σ` are. -/
theorem covers_profiles [Nonempty Γ] (K : ℕ) {r : (Γ × Γ → Fin (Fintype.card Γ + 1)) → ℕ} (pos : ∀ σ, 0 < r σ) :
    ∃ C, Covers (fun σ e => r σ * ((σ e).1 + 1)) (fun σ => r σ ^ 2 * (K * Fintype.card Γ * ∑ e, ((σ e).1 + 1) ^ 2))
      (12 * K) C := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => r σ ^ 2 * (K * Fintype.card Γ * ∑ e, ((σ e).1 + 1) ^ 2)
  refine ⟨8 * K * Fintype.card Γ ^ 3 + 2 * M + 2, fun y => ?_⟩
  obtain ⟨s, σ, mean, room, squares⟩ := exists_profile y
  refine ⟨σ, (s + 1) / r σ + 1, le_add_self, ?_, fun e => (room e).trans ?_, ?_⟩
  · have := Nat.div_le_self (s + 1) (r σ)
    omega
  · exact (Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ (s + 1) (pos σ)).le).trans_eq (by ring)
  · have copies : (r σ * ((s + 1) / r σ) + r σ) ^ 2 ≤ 2 * (s + 1) ^ 2 + 2 * r σ ^ 2 := by
      linarith only [Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_div_le (s + 1) (r σ)) (r σ)) 2,
        two_mul_le_add_sq (s + 1) (r σ)]
    replace hM := hM σ
    dsimp only
    generalize ∑ e, ((σ e).1 + 1) ^ 2 = X at *
    linarith only [hM, Nat.mul_le_mul_right (K * Fintype.card Γ * X) copies,
      Nat.mul_le_mul_left (K * Fintype.card Γ) squares]

/-- **The rerouting loads.** Each has schemes whose terms lie on the edges, and have a small traffic unless they fail.
The loss `C₀` is the same for all graphs with the Poincaré inequality. -/
theorem System.Reroutes.exists_loads {identity : CrossingIdentity} (h : (explicit identity).Reroutes) :
    ∃ C₀, ∀ {Γ G : Type} [Fintype Γ] [Nonempty Γ] [Fintype G] {step : G → Γ → Γ}, Poincare step 1 →
      (∀ g a, step g (step g a) = a) → ∃ (α : Type) (_ : Fintype α) (x : α → Γ × Γ → ℕ) (traffic : α → ℕ),
        (∃ C, Covers x traffic C₀ C) ∧ ∀ a, Achieves (loadOn id (x a))
          {o | ∃ n, o.1 = loadOn (edgeEnds step) n ∧ (o.2 = 0 → ∑ e, n e ^ 2 < traffic a)} := by
  classical
  obtain ⟨C, h⟩ := h
  refine ⟨12 * (C + 2), fun {Γ G _ _ _ step} poincare invol => ?_⟩
  choose r pos reduces using fun σ : Γ × Γ → Fin (Fintype.card Γ + 1) => h Γ G step 1 poincare fun a b => σ (a, b) + 1
  refine ⟨_, inferInstance, _, _, covers_profiles (C + 2) pos, fun σ => ?_⟩
  have load : loadOn id (fun e => r σ * ((σ e).1 + 1)) = r σ • ∑ a, ∑ b, ((σ (a, b)).1 + 1) • {(a, b)} := by
    simp only [loadOn, Fintype.sum_prod_type, smul_sum, smul_smul, id]
  refine load ▸ Achieves.trans (reduces σ) fun o ho => ?_
  by_cases good : o.2 = 0
  · obtain ⟨n, e, le⟩ := ho good
    refine .refl ⟨fun e => n e.1 e.2, e.trans (Fintype.sum_prod_type' _).symm, fun _ => ?_⟩
    refine ((Fintype.sum_prod_type _).trans_le le).trans_lt (Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (pos σ) 2))
    rw [← Fintype.sum_prod_type fun e => ((σ e).1 + 1) ^ 2]
    have nonzero := sum_pos (fun e _ => pow_pos (σ e).1.succ_pos 2) univ_nonempty
    linarith only [Nat.mul_pos (Fintype.card_pos (α := Γ)) nonzero]
  · exact (exists_paths poincare invol _).mono fun _ ⟨n, e⟩ =>
      ⟨n, e, fun h => absurd (Nat.eq_zero_of_add_eq_zero_right h) good⟩

end ThresholdCircuits
