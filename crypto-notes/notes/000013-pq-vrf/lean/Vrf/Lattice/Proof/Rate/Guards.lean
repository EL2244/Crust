import Vrf.Lattice.Proof.Rate.Guards.Layers
import Vrf.Lattice.Proof.Rate.Inside
/-! # The guard passes on most ends that have few odd coefficients -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Vrf.Leftover Finset Guards
open scoped ENNReal

theorem ofReal_div (a b : ℕ) (hb : 0 < b) : (a : ℝ≥0∞) / b = .ofReal (a / b) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb)]; simp
theorem guards_of (tr : Transfer) : Guards := by
  intro P _ e H hP hS S good hgood
  have sz := hP.sized
  have hΔ : 0 < P.Δ := by unfold Params.Δ; positivity
  have hq := sz.prime.1
  have r6 : P.r6 * 64 ∣ 256 := by rcases sz.tests.2.2 with h | h <;> simp [h]
  let g (u : Drawn P) := good u.1.A1 u.1.A2
  let K (u : Drawn P) := Head.make u.1 S
  have c3 := fan_check (good := g) (others := fun u => ({u.1 with A3 := 0}, u.2)) (τ := 1) hq hΔ (by norm_num) (fun u => (K u).K3)
    (fun u y _ => y.stretch (K u)) (fun _ => rfl) fun j hj a i k => by
      obtain rfl : j = 0 := by omega
      exact tr P _ _ _ e _ _ (fun c u y => (fanPhase P.q 1 (K u).K3 (low c) (fun _ => y.stretch (K u)) 0 a i k : ZMod P.q)) hP.half
        fun c => (hS S c).2.2.1 a i k
  have c4 := fan_check (good := g) (others := fun u => ({u.1 with A4 := 0}, u.2)) (τ := 4) hq hΔ (by norm_num) (fun u => (K u).K4)
    (fun u y => fan3 (K u) (low y.1) (y.stretch (K u))) (fun _ => rfl) fun j hj a i k => tr P _ _ _ e _ _
      (fun c u y => (fanPhase P.q 4 (K u).K4 (low c) (fan3 (K u) (low c) (y.stretch (K u))) j a i k : ZMod P.q)) hP.half
      fun c => (hS S c).2.2.2.1 j hj a i k
  have c5 := fan_check (good := g) (others := fun u => ({u.1 with A5 := 0}, u.2)) (τ := 16) hq hΔ (by norm_num) (fun u => (K u).K5)
    (fun u y => fan4 (K u) (low y.1) (y.stretch (K u))) (fun _ => rfl) fun j hj a i k => tr P _ _ _ e _ _
      (fun c u y => (fanPhase P.q 16 (K u).K5 (low c) (fan4 (K u) (low c) (y.stretch (K u))) j a i k : ZMod P.q)) hP.half
      fun c => (hS S c).2.2.2.2.1 j hj a i k
  have c6 := fan_check (good := g) (others := fun u => ({u.1 with A6 := 0}, u.2)) (τ := 64) hq hΔ r6 (fun u => (K u).K6)
    (fun u y => fan5 (K u) (low y.1) (y.stretch (K u))) (fun _ => rfl) fun j hj a i k => tr P _ _ _ e _ _
      (fun c u y => (fanPhase P.q 64 (K u).K6 (low c) (fan5 (K u) (low c) (y.stretch (K u))) j a i k : ZMod P.q)) hP.half
      fun c => (hS S c).2.2.2.2.2.1 j hj a i k
  have c7 := bind_check (good := g) (others := fun u => (u.1, 0, u.2.2)) sz (fun u => .make u.2.1 S) (fun u y => y.expand (K u))
    (fun _ => rfl) fun j i k => tr P _ _ _ e _ _ (fun c u y => (bindPhase (.make u.2.1 S) (c j) (y.expand (K u) j) i k : ZMod P.q)) hP.half
      fun c => (hS S c).2.2.2.2.2.2.1 j i k
  have c8 := value_check (good := g) (others := fun u => (u.1, u.2.1, 0)) sz (fun u y => y.expand (K u))
    (fun _ => rfl) fun j i => tr P _ _ _ e _ _ (fun _ u y => (dot P u.2.2 (y.expand (K u) j) i : ZMod P.Q)) hP.half
      fun c => (hS S c).2.2.2.2.2.2.2 j i
  obtain ⟨E, a, b⟩ := (c3.or (c4.or (c5.or (c6.or (c7.or c8))))).mono (δ' := checks P * (2 * 2⁻¹ ^ e))
    (F' := fun u claim y => ¬ Guard y (K u) (.make u.2.1 S) u.2.2 claim) (w' := fun c => .ofReal (oddCount c * per P + base P : ℚ))
    (le_of_eq (by simp only [checks]; push_cast; ring))
    (fun u claim y f => by simpa only [Guard, forall_and, not_and_or, not_forall (α := Fin P.T), State.expand] using f)
    fun c => le_of_eq (by
      have q0 := Nat.pos_of_neZero P.q
      have G0 : 0 < P.G := by unfold Params.G; positivity
      simp only [ofReal_div _ _ q0, ofReal_div _ _ G0]
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; simp only [per, base]; push_cast; ring)
  refine ⟨E, a, fun u claim k => ?_⟩
  rw [← mean_ind, ← mean_ind, ← mean_mul]
  simp only [ind_and]
  refine (b u claim k).trans (add_le_add_left (mean_mono _ fun y _ => ?_) _)
  by_cases h : g u y
  · rw [mul_comm]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 (add_le_add_left (mul_le_mul_of_nonneg_right ?_ ?_) _))) _
    · exact_mod_cast hgood _ _ _ h
    · unfold per; positivity
  · simp [ind_neg h]
theorem guards : Guards := guards_of transfer
end Vrf.Lattice.Rate
