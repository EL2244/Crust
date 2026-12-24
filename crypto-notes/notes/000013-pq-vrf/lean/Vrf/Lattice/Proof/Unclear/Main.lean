import Vrf.Lattice.Statement.Complete
import Vrf.Lattice.Proof.Smooth.Rows
import Vrf.Lattice.Proof.Claims
/-! # Inputs without a clear claim (Theorem 3) -/
noncomputable section
namespace Vrf.Lattice.Unclear
open Classical Common Vrf.Core Vrf.Lattice.Streams Vrf.Math.Negacyclic Vrf.Lattice.Smoothing
open scoped ENNReal
variable {P : Params}

/-- What the proof uses of the parameters, for the bound 2^(-t/2). -/
def Room (P : Params) (t : ℕ) : Prop := (P.m ∣ 8 ∧ 1 ≤ P.longest ∧ P.places P.longest ≤ P.logQ) ∧ 36 ≤ P.n6 ∧
  256 * P.n6 ≤ room P.stream 0 (2 ^ P.logQ) ∧ (P.m * Claims.one P P.longest + 1 / 2 ^ 5000) ^ 2 ≤ 1 / 2 ^ t
theorem rooms : Room cat1 265 ∧ Room cat3 389 ∧ Room cat5 517 ∧ Room tight 313 := by unfold Room; decide +kernel

theorem each_key (h : Claims.Fits P) (hs : 256 * P.n6 ≤ room P.stream 0 (2 ^ P.logQ)) {k : Vec P.n6} (hk : ¬ Deep P.m k) :
    mass (inputLaw P) {b | claimOf P (Lattice.dot P b k) = none} ≤ (P.m * Claims.one P P.longest : ℚ) := by
  have hm : P.m ≤ 256 := (Nat.le_of_dvd (by norm_num) h.1).trans (by norm_num)
  have law : inputLaw P = (unif (Fin P.n6 → Digest.Poly 256 (ZMod (2 ^ P.logQ)))).map liftVec :=
    statDist_eq_zero.1 (by rw [statDist_eq_excess]; exact (congrArg _ (nonpos_iff_eq_zero.1 (near_vec _ _ _ hs))).trans ENNReal.toReal_zero)
  refine le_trans (le_of_eq ?_) (Claims.unclear P h).2
  rw [law, mass, mass, ← mean_ind, ← mean_ind, mean_map]
  have := congrArg (mean · fun w => ind (claimOf P (Claims.lift P w) = none)) (Main.dot 256 P.logQ P.m hm _ k hk)
  beta_reduce at this
  replace this := (mean_map _ _ _).symm.trans this
  refine congrArg _ (Eq.trans (mean_congr _ fun b _ => ?_) this)
  congr 3; funext i
  have e := cast_row b k 0 (i.castLE hm)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Digest.Poly.zero_apply, Int.cast_zero, sub_zero] at e
  simp only [Lattice.dot, at', i.2.trans_le hm, dif_pos, Claims.lift]
  exact ((congrArg (fun x : ZMod (2 ^ P.logQ) => (x.val : ℤ)) e).symm.trans (ZMod.val_intCast _)).symm
theorem deep_keys (hm : P.m ∣ 8) (hn : 36 ≤ P.n6) : mean (idealSecrets P) (fun S => ind (Deep P.m S.k)) ≤ 2⁻¹ ^ 5000 := by
  refine le_trans (le_of_eq ?_) (Main.ternary.2.2.2.2 _ hn _ (Nat.le_of_dvd (by norm_num) hm)).le
  simp only [idealSecrets, mean_bind', mean_pure', mean_const]
  rw [deep, ← mean_ind, Math.Negacyclic.indep, vecLaw]
  simp only [← Subgaussian.pi_eq_each]
  exact congrArg (mean · _) (Subgaussian.pi_eq_each _).symm
theorem root {x : ℝ} {t : ℕ} (h : x ^ 2 ≤ 1 / 2 ^ t) : x ≤ 2⁻¹ ^ (t / 2 : ℝ) :=
  (Real.le_sqrt_of_sq_le h).trans_eq (by rw [Real.sqrt_eq_rpow, one_div, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div])
theorem of_room {t : ℕ} (h : Room P t) : UnclearAt P (t / 2) ∧ Lattice.Unclear P (t / 2) := by
  obtain ⟨f, n, s, e⟩ := h
  have d := deep_keys f.1 n
  have p : (0 : ℝ) ≤ (P.m * Claims.one P P.longest : ℚ) := by exact_mod_cast mul_nonneg (by positivity) (Claims.one_nonneg _)
  have e' : ((P.m * Claims.one P P.longest : ℚ) : ℝ) + 2⁻¹ ^ 5000 ≤ 2⁻¹ ^ (t / 2 : ℝ) := root (by
    have := (Rat.cast_le (K := ℝ)).2 e
    simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div, inv_pow, Rat.cast_inv] using this)
  have t2 : (2⁻¹ ^ 5000 : ℝ≥0∞).toReal = 2⁻¹ ^ 5000 := by rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have tn : (2⁻¹ ^ 5000 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  refine ⟨⟨fun k hk => (each_key f s hk).trans ((le_add_of_nonneg_right (by positivity)).trans e'), ?_⟩, le_trans ?_ e'⟩
  · rw [mass, ← mean_ind, ← t2]; exact ENNReal.toReal_mono tn d
  · rw [mass, ← mean_ind, add_comm, ← t2]
    refine toReal_le_add_ofReal tn p ?_
    simp only [mean_bind', mean_pure']
    refine le_trans (mean_mono _ fun S _ => ?_) ((mean_add_const ..).trans_le (add_le_add d le_rfl))
    by_cases k : Deep P.m S.k
    · rw [ind_pos k]; exact (mean_ind_le_one ..).trans le_self_add
    · rw [ind_neg k, zero_add, mean_ind]
      exact (ENNReal.le_ofReal_iff_toReal_le (event_ne_top _ _) p).2 (each_key f s k)

/-- For each key outside a share 2^-5000. -/
theorem unclearAt : UnclearAt cat1 132.5 ∧ UnclearAt cat3 194.5 ∧ UnclearAt cat5 258.5 ∧ UnclearAt tight 156.5 := by
  obtain ⟨a, b, c, d⟩ := rooms
  refine ⟨?_, ?_, ?_, ?_⟩
  exacts [by convert (of_room a).1 using 1; norm_num, by convert (of_room b).1 using 1; norm_num,
    by convert (of_room c).1 using 1; norm_num, by convert (of_room d).1 using 1; norm_num]
/-- Over the key and the input. -/
theorem unclear : Lattice.Unclear cat1 132.5 ∧ Lattice.Unclear cat3 194.5 ∧ Lattice.Unclear cat5 258.5 ∧ Lattice.Unclear tight 156.5 := by
  obtain ⟨a, b, c, d⟩ := rooms
  refine ⟨?_, ?_, ?_, ?_⟩
  exacts [by convert (of_room a).2 using 1; norm_num, by convert (of_room b).2 using 1; norm_num,
    by convert (of_room c).2 using 1; norm_num, by convert (of_room d).2 using 1; norm_num]
end Vrf.Lattice.Unclear
