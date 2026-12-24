import ThreeXors.Background.Arithmetic.SubexponentialSize
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.GeneralTheorem.Parameters.WeakeningDepthAndSecurity
import ThreeXors.IndependentFactors.RunningTime.ShiftValidityTests
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PointwiseEvaluation

/-! # The three objects from LPN at a constant noise rate

For large x, hardness of LPN in dimension 2^x, with quasi-polynomially many samples and noise of bias at least x^(-1/2),
gives the hypothesis of the general theorem at one scale (`constant_rate_gives_hypothesis`). It consists of pads, a weak
pseudorandom function and hardness of the hint problem.

The main theorem does not need this file. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- In every setting, ω = 2^j is large enough for the tree, as `Generic.Room` requires. -/
theorem setting_has_room_for_tree {κ c₀ W j : ℕ} (h : Generic.Large κ c₀) (s : Generic.Setting c₀ W j) :
    Generic.segments κ * (Generic.segments κ + Generic.E κ * j + 2) ≤ 2 ^ j := by
  obtain ⟨-, a, b, c⟩ := h
  refine le_trans ?_ s.2.2.1
  have := Nat.mul_le_mul_right j c
  rw [sq, mul_assoc]
  exact Nat.mul_le_mul b (by rw [mul_add]; omega)

/-- LPN in dimension 2^x, with 2^(x^(p + 1)) samples and bias at least x^(-1/2), gives the hypothesis of the general
theorem. This holds in every setting (x, j) with ω ≥ x³, and at every scale z ≥ x for which U z and ω z are at most x^p.
Security loses a factor 2^(x^(p + 1)). -/
theorem constant_rate_gives_hypothesis (I : LpnTranslatesAndWeakens) (Li : LowRankPlusSparseGivesPads)
    (Wa : AnyRateGivesLowRankPlusSparse) (Vo : MajorityErrorBounds) (Pa : LpnGivesShallowWeakPrf)
    (Hi : LpnGivesHardHint) (p : ℕ) :
    ∃ x₀, ∀ x ≥ x₀, ∀ κ c₀ j z a b L L', Generic.Large κ c₀ → Generic.Setting c₀ x j →
      x ^ 3 ≤ 2 ^ j → x ≤ z → Generic.U κ j * z ≤ x ^ p → 2 ^ j * z ≤ x ^ p →
      2 * a ≤ b → (b + 1) ^ 2 ≤ x * (b + 1 - 2 * a) ^ 2 → L ≤ 2 ^ (2 * x) → L + x ^ (p + 1) ≤ L' →
      LpnHardAt (2 ^ x) (2 ^ x ^ (p + 1)) a b L' → HypI κ x j z L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨cw, Wa⟩ := Wa
  obtain ⟨cv, Vo⟩ := Vo
  obtain ⟨cp, Pa⟩ := Pa
  obtain ⟨ch, Hi⟩ := Hi
  -- Take x so large that x³ exceeds the exponent of the rank, 2^x the number of steps, and x the depth of the function.
  obtain ⟨R, hR⟩ : ∃ R, ∀ τ ω, R * τ ≤ ω → 2 ^ (256 * (Nat.log2 2 + 2) ^ 3) * τ ≤ ω := ⟨_, fun _ _ h => h⟩
  have e₁ : ∀ᶠ x : ℕ in atTop, R * (cw * x * (x + 1) + 1 + 1) + 2 * (cw * x * (x + 1)) + 2 * x + 7000 ≤ x ^ 3 := by
    growth
  have e₂ : ∀ᶠ x : ℕ in atTop, cw * (2 * x ^ p + 2) * x + 5 * x ^ p + 2 * cv * x + 2 ≤ 2 ^ x := by growth
  have e₃ : ∀ᶠ x : ℕ in atTop, (3 * cp + 1) * ((p + 2) * (Nat.log 2 x + 1) + 1) ≤ x := by growth
  obtain ⟨x₀, ev⟩ := eventually_atTop.1 (e₁.and (e₂.and e₃))
  refine ⟨x₀ + 9 * cv + 5 * ch + cw + cp + 9,
    fun x hx κ c₀ j z a b L L' large set cube xz hn hu half bias hL level hard => ?_⟩
  obtain ⟨e₁, e₂, e₃⟩ := ev x (by omega)
  clear ev
  -- O(T x) votes give the error 2^-T.
  have vote {J T : ℕ} (h : cv * T * x ≤ J) : MajorityRarelyErrs a b J T :=
    (Vo a b J T).1 half ((Nat.mul_le_mul_left _ bias).trans ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ h)))
  have wu : 2 ^ j ≤ 2 ^ j * z := Nat.le_mul_of_pos_right _ (by omega)
  have yu : (x + 1) * z ≤ 2 ^ j * z := Nat.mul_le_mul_right _ (by omega)
  have top : x ^ (p + 2) < 2 ^ ((p + 2) * (Nat.log 2 x + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two x) (by omega)
  rw [pow_succ, pow_succ] at top
  rw [pow_succ x p] at level hard
  have room := setting_has_room_for_tree large set
  unfold HypI
  generalize hM : x ^ p = M at *
  -- Each of the three objects needs at most 2^(9 x^p) samples, and loses at most that factor.
  have nine : M * 9 ≤ M * x := Nat.mul_le_mul_left _ (by omega)
  have use {Q K : ℕ} (hQ : Q ≤ M * 9) (hK : K ≤ L + M * 9) : LpnHardAt (2 ^ x) (2 ^ Q) a b K :=
    I.2 _ _ _ _ _ _ _ (pow (by omega)) (by omega) hard
  have p₁ := pow (show x ≤ 2 * x by omega)
  have p₂ : 2 ^ (2 * x + 1) = 2 ^ (2 * x) * 2 := pow_succ ..
  refine ⟨Li κ j z _ (cw * x * (x + 1)) (2 * x + 1) 0 L
    ⟨large.1, room, by omega, le_rfl, two_pos, hR _ _ (by omega), by omega⟩
    (Nat.zero_le _) (by omega) fun f _ hf => ?_, ?_, ?_⟩
  -- Pads. For subcubes of dimension f, a walk of O((f + 1) x) steps lowers the rate to 2^-(f + 1).
  · obtain ⟨Ω, i₁, i₂, J, i₃, e, v, N, card, rest⟩ :=
      Wa (Generic.U κ j * z) x (f + 1) (cw * (f + 1 + 1) * x) x _ a b (L + 2 ^ j * z + 1) _ le_rfl
      (by omega) half ((Nat.mul_le_mul_left _ bias).trans (mul_assoc ..).ge)
      (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show _ ≤ 2 * M + 2 by omega))) (by omega)) (by omega)
      (use (by omega) le_rfl)
    refine ⟨Ω, i₁, i₂, J, i₃, e, v, N, card.trans (pow ?_), rest⟩
    have : cw * (f + 1 + 1) * x * (x + 1) = cw * x * (x + 1) * f + 2 * (cw * x * (x + 1)) := by ring
    omega
  -- The weak pseudorandom function. The number of votes is polynomial in x, so the depth is O(log x).
  · generalize (p + 2) * (Nat.log 2 x + 1) = ρ at *
    have e : (3 * cp + 1) * (ρ + 1) = 3 * (cp * (ρ + 1)) + (ρ + 1) := by ring
    have few : cv * (4 * (Generic.U κ j * z) + 5) * x ≤ M * x * x :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (show _ ≤ 9 * M by omega)).trans
        ((show _ = M * (9 * cv) by ring).trans_le (Nat.mul_le_mul_left _ (by omega))))
    refine ((Pa _ _ a b (2 ^ ρ - 1) ρ (2 * x + 1) L (by omega) (vote (by omega)) (by omega) (by omega) (by omega)
      (use (by omega) (by omega))).wide ?_).deep (by omega)
    refine le_trans ?_ (Nat.mul_le_mul_right z (show 3 * (cp * (ρ + 1)) ≤ x by omega))
    rw [mul_comm 3, mul_assoc _ 3]
    exact Nat.mul_le_mul_left _ (by omega)
  -- The hint problem, with about 2^(3x + 1) votes.
  · have pos := Nat.two_pow_pos (2 * x)
    have few : cv * (L + 2 * ((x + 1) * z) + 2) * x + 2 ^ (2 * x) ≤ 2 ^ (3 * x) :=
      calc _ ≤ cv * (2 * 2 ^ (2 * x)) * x + 2 ^ (2 * x) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _
        _ = (2 * cv * x + 1) * 2 ^ (2 * x) := by generalize 2 ^ (2 * x) = y; ring
        _ ≤ 2 ^ x * 2 ^ (2 * x) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [← pow_add]; congr 1; omega
    refine Hi _ x _ a b (2 ^ (3 * x) - 1) (3 * x) L (by omega) (vote (by omega)) le_rfl ?_ (use (by omega) (by omega))
    refine le_trans ?_ (Nat.mul_le_mul_right z (show ch * 5 ≤ x + 1 by omega))
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end Pke.GeneralProof
