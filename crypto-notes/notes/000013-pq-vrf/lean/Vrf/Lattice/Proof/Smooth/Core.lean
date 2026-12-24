import Vrf.Lattice.Statement.Smooth
import Vrf.Lattice.Proof.Unpred.Plan
import Vrf.Math.Leftover.Main
/-! # Lemma 8 for any part of a draw that is nearly uniform and independent of the rest -/
noncomputable section
namespace Vrf.Lattice.Smoothing
open Classical Common Vrf.Leftover Vrf.Lattice.Unpred Vrf.Streams
open scoped ENNReal
variable {U A M Y W G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G)

theorem lumps_le (p : PMF Y) {r : Y → ℝ≥0∞} (hr : ∀ y, r y ≤ 1) (s : Y → W) (f : Y → G) : lumps H p r s f ≤ 2 := by
  have a := Proof.law_test p r (fun y => (s y, f y)) fun _ => 1
  have b := Proof.blur_test H p r s f fun _ => 1
  simp only [mul_one, mean_const] at a b
  have c : mean p r ≤ 1 := mean_le_one _ hr
  calc _ ≤ ∑' x, (law p r (fun y => (s y, f y)) x + blur H (law p r fun y => (s y, f y)) x) :=
        ENNReal.tsum_le_tsum fun _ => add_le_add tsub_le_self tsub_le_self
    _ ≤ 2 := by rw [ENNReal.tsum_add, a, b, ← one_add_one_eq_two]; exact add_le_add c c
theorem flat [AddCommGroup M] [Fintype M] (L : M → G) (add : ∀ a b, L (a + b) = L a + L b) (h : ∀ k ∈ H, ∃ a, L a = k) :
    Flat H ((unif M).map L) := (characters G H _).2 fun k hk => by
  obtain ⟨a, rfl⟩ := h k hk
  refine ext_mean fun g => ?_
  simp only [mean_map, ← add]
  exact mean_unif_equiv (Equiv.addRight a) fun x => g (L x)
/-- A side value that may be drawn anew without changing the relation. -/
theorem side_le {p : PMF Y} {ω : PMF W} {put : Y → W → Y} (h : Anew p ω put) {s : Y → W} (hs : ∀ y w, s (put y w) = w)
    {B : Y → Y → Prop} (hB : ∀ y w y' w', B (put y w) (put y' w') ↔ B y y') {r : Y → ℝ≥0∞} (hr : ∀ y, r y ≤ 1) :
    ∑' z, clash p r (fun y y' => s y = z ∧ s y' = z ∧ B y y') / ω z ≤ clash p 1 B := by
  have e (z) : clash p 1 (fun y y' => s y = z ∧ s y' = z ∧ B y y') = ω z * (ω z * clash p 1 B) := by
    simp only [clash, Pi.one_apply, one_mul]
    rw [h]
    conv_lhs => enter [2, y, 2, w]; rw [h]
    simp only [hs, hB, ind_and, mean_mul, mean_mul_const, mean_ind_eq]
  calc _ ≤ ∑' z, ω z * clash p 1 B := ENNReal.tsum_le_tsum fun z => by
        refine (ENNReal.div_le_div_right ((Proof.clash_le p hr fun _ _ => id).trans_eq (e z)) _).trans ?_
        exact ENNReal.div_le_of_le_mul (mul_comm ..).le
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem core [AddCommGroup M] [Fintype M] {κ : PMF U} {μ : PMF A} {put : U → A → U} (anew : Anew κ μ put) (lift : M → A) {η ε : ℝ≥0∞}
    (near : excess μ ((unif M).map lift) ≤ η) {others : U → U} (ho : ∀ u a, others (put u a) = others u)
    {p : PMF Y} {ω : PMF W} {put' : Y → W → Y} (anew' : Anew p ω put') {s : Y → W} (hs : ∀ y w, s (put' y w) = w)
    (B : U → Y → Y → Prop) (hB : ∀ u y w y' w', B u (put' y w) (put' y' w') ↔ B u y y') (bad : mean κ (fun u => clash p 1 (B u)) ≤ ε)
    (f : U → Y → G) (hf : ∀ u y y', ¬ B u y y' → ∃ L : M → G, (∀ a b, L (a + b) = L a + L b) ∧ (∀ k ∈ H, ∃ a, L a = k) ∧
      ∀ a, f (put u (lift a)) y - f (put u (lift a)) y' = L a)
    {e : ℕ} (he : Fintype.card G * ε + 4 * η ≤ 2⁻¹ ^ (2 * e)) (r : U → Y → ℝ≥0∞) (hr : ∀ u y, r u y ≤ 1) :
    mean κ (fun u => lumps H p (r (others u)) s (f u)) ≤ 2⁻¹ ^ e := by
  refine (forms U κ _ _ ?_).2.2 e he
  rw [anew]
  calc _ ≤ mean κ fun u => Fintype.card G * clash p 1 (B u) + 4 * η := mean_mono _ fun u _ => by
        simp only [ho]
        refine (mean_le_add_excess_mul μ ((unif M).map lift) (c := 4) fun a => ?_).trans (add_le_add ?_ (by rw [mul_comm]; gcongr))
        · exact (pow_le_pow_left' (lumps_le H p (hr _) s _) 2).trans_eq (by norm_num)
        · rw [mean_map]
          refine (general M Y W G H (unif M) (fun a => f (put u (lift a))) p _ s ω (B u) (hr _) fun y _ y' _ h => ?_).trans
            (by gcongr; exact side_le anew' hs (hB u) (hr _))
          obtain ⟨L, add, onto, e⟩ := hf u y y' h
          simpa only [e] using flat H L add onto
    _ ≤ _ := by rw [mean_add_const, mean_mul]; gcongr
end Vrf.Lattice.Smoothing
