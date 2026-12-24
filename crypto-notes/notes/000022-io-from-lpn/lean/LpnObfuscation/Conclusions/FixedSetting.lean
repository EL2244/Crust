import LpnObfuscation.Conclusions.Asymptotics

/-! # The conclusions in a fixed setting (Proposition 8.7)

The scale is a multiple of the logarithm of the security parameter, so all tables have polynomial length. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter
open Generic (Setting U)

variable {V : Attackers} {G : GateSet} {κ c₀ loss W j : ℕ}

theorem affordable_of_fixed_setting {α : Type} [Coded α] {size : α → ℕ} (hsize : PTime enc size)
    (short : ∀ a, size a ≤ codeLength a) (k : ℕ) : Affordable κ (fun _ => 1) fun a => ⟨W, j, k * ((size a).log2 + 1)⟩ :=
  .of_le (fun _ => 0) size (U κ j ^ 2 * k) (by ptime) (by ptime) short fun a => by
    simp [Parameters.coordinates, mul_assoc]

/-- Demands that are met at all large scales are met at the two scales `m` and `U m`. -/
theorem meets_of_fixed_setting (setting : Setting c₀ W j) {level : ℕ → ℕ} (monotone : Monotone level)
    (low : ∀ᶠ z in atTop, level z ≤ 2 ^ z) (met : ∀ᶠ z in atTop, ∀ L ≤ level z, Quoted.Hypothesis G κ W j z L) :
    ∀ᶠ m in atTop, Parameters.Valid ⟨W, j, m⟩ c₀ ∧ ∀ L ≤ level m, Parameters.Meets ⟨W, j, m⟩ G κ L := by
  obtain ⟨N, met⟩ := eventually_atTop.1 met
  filter_upwards [low, eventually_ge_atTop N, eventually_ge_atTop c₀] with m low hN hc₀
  have larger : m ≤ U κ j * m := Nat.le_mul_of_pos_left m (by rw [U]; positivity)
  exact ⟨⟨setting, hc₀⟩, fun L hL => ⟨hL.trans low, met m hN L hL, met _ (hN.trans larger) L (hL.trans (monotone larger))⟩⟩

/-- **Proposition 8.7 (a).** -/
theorem Construction.polynomial (K : Construction V G κ c₀ loss) (setting : Setting c₀ W j)
    (met : ∀ i, ∀ᶠ z in atTop, ∀ L ≤ i * z, Quoted.Hypothesis G κ W j z L) : V.PolynomialConclusions := by
  let P (n : ℕ) : Parameters := ⟨W, j, 1 * (n.log2 + 1)⟩
  have logarithmic (i : ℕ) : ∀ᶠ n in atTop, (P n).Valid c₀ ∧
      ∀ β ≤ (n.log2 + 1) * i, (P n).Meets G κ (loss * (β + (P n).coordinates κ)) := by
    have low (i : ℕ) : ∀ᶠ z : ℕ in atTop, i * z ≤ 2 ^ z := by growth
    refine ((tendsto_scale one_pos).eventually (meets_of_fixed_setting setting (fun _ _ => Nat.mul_le_mul_left _) (low _)
      (met (loss * (i + U κ j ^ 2))))).mono fun n h => ⟨h.1, fun β hβ => h.2 _ ?_⟩
    calc _ ≤ loss * ((n.log2 + 1) * i + U κ j ^ 2 * (1 * (n.log2 + 1))) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hβ _)
      _ = _ := by ring
  have power (n c : ℕ) : n ^ c ≤ 2 ^ ((n.log2 + 1) * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_log2_self.le c
  constructor
  · obtain ⟨p, s, c, E, efficient, secure⟩ :=
      K.exists_encryption (P := P) (affordable_of_fixed_setting (by ptime) le_codeLength 1)
    exact ⟨p, s, c, E, efficient, fun i => secure _ (fun n => (n.log2 + 1) * i)
      ((eventually_gt_atTop 0).mono fun n pos => ⟨Nat.pow_pos pos, power n i⟩)
      ((logarithmic i).mono fun n h => ⟨h.1, h.2 _ le_rfl⟩)⟩
  · have short (a : ℕ × ℕ) : a.2 ≤ codeLength a := (le_codeLength a.2).trans <| by
      rw [codeLength_eq, codeLength_eq]; exact (Nat.le_add_left ..).trans (Nat.le_succ _)
    obtain ⟨O, runs, good⟩ := K.withSetup (P := fun a : ℕ × ℕ => P a.2) (l := (·.1)) (t := (·.2))
      (affordable_of_fixed_setting (by ptime) short 1) (PTime.polyTime (by ptime)) (PTime.polyTime (by ptime))
    refine ⟨O, runs, fun k hk i => ?_⟩
    filter_upwards [logarithmic (i + k), show ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < n.log2 by growth] with n ⟨valid, meets⟩ pos
    have meets := meets ((n.log2 + 1) * i + k * n.log2) (by nlinarith)
    have := meets.le_two_pow K.loss_pos
    exact V.goodSetup_of_level (good (k * n.log2, n) valid (Nat.mul_pos hk pos.2) (by dsimp only; omega)
      (by simpa [P] using Nat.lt_log2_self.le)) meets (Nat.pow_pos pos.1) (power n i) (by dsimp only; omega)

/-- **Proposition 8.7 (b).** -/
theorem Construction.subexponential (K : Construction V G κ c₀ loss) (setting : Setting c₀ W j) {r : ℕ} (hr : 1 ≤ r)
    (met : ∀ᶠ z in atTop, ∀ L ≤ 2 ^ (z / r), Quoted.Hypothesis G κ W j z L) : V.SubexponentialConclusions := by
  let P (n : ℕ) : Parameters := ⟨W, j, 2 * r * (n.log2 + 1)⟩
  have affordable : Affordable κ (fun _ => 1) P := affordable_of_fixed_setting (by ptime) le_codeLength (2 * r)
  have scales := meets_of_fixed_setting setting (fun _ _ h => two_pow_le (Nat.div_le_div_right h))
    (.of_forall fun z => two_pow_le (Nat.div_le_self z r)) met
  have room (u : ℕ) : ∀ᶠ n : ℕ in atTop, loss * (n + n + u * (2 * r * (n.log2 + 1))) ≤ n ^ 2 := by growth
  have linear : ∀ᶠ n in atTop, (P n).Valid c₀ ∧ ∀ β ≤ n + n, (P n).Meets G κ (loss * (β + (P n).coordinates κ)) := by
    filter_upwards [(tendsto_scale (k := 2 * r) (by omega)).eventually scales, room (U κ j ^ 2)] with n h room
    exact ⟨h.1, fun β hβ => h.2 _ ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hβ _)).trans (room.trans (sq_le_level hr n)))⟩
  exact ⟨K.encryption_at_level (β := id) affordable (linear.mono fun n h => ⟨h.1, h.2 n (by omega)⟩),
    K.obfuscation affordable (linear.mono fun n h => ⟨h.1, h.2 _ le_rfl⟩)⟩

end LpnObfuscation
