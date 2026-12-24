import LearningDnf.Identity.ExactReferees
import LearningDnf.Identity.Parameters
import LearningDnf.Identity.TiledReferees

/-! # The identity (Section 10.1)

The identity writes a product of K lookups as single lookups at short linear digests of the pointers, plus a short sum
of cylinder intersections. It is built in three steps from the referees of *Three XORs*.

1. `merge_of_referees`: a tree of referees merges all pointers into one digest, which serves any single lookup.
2. `identity_of_merge`: with log K such digests, each of which halves the degree, the referee can do a product of K lookups.
3. `identities_of_referees`: the shape of the tree is chosen.

The two theorems below differ only in the referees. The first is this paper's, and the second is the form that the proof
for juntas takes from the paper on circuit minimization (note 000075). We give both the same shape by letting the main part be a short
sum of single lookups, where the paper has just one in the first case. The coefficients of the second case become
further bits of the digests. -/

noncomputable section
namespace LearningDnf
open Pke Filter Identity

/-- The overhead 2^(7 t) is enough for lengths up to 2^(q t). -/
private theorem identities_of_exact_referees {q : ℕ} (q_pos : 0 < q) :
    ∀ᶠ t : ℕ in atTop, ∀ z n τ, 0 < z → z ≤ n → n ≤ 2 ^ (q * t) → 2 ^ (7 * t) ≤ τ → Identities z z n τ := by
  obtain ⟨c, referees⟩ := exact_referees
  obtain ⟨x₀, identities⟩ := eventually_atTop.1 (identities_of_referees q_pos)
  have longest : Tendsto (fun t => (q + 6) * t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t (by omega)) tendsto_id
  filter_upwards [longest.eventually referees, longest.eventually (eventually_mul_log_pow_le ((q + 6) * (c + 2) ^ 4) 0 20),
    longest.eventually (tendsto_log2.eventually_ge_atTop (x₀ + c * (q + 6) + 1)), eventually_ge_atTop 1]
    with t ⟨k, U, R, k_pos, U_pos, _, kU, R_le, referees⟩ polylog big t_pos z n τ z_pos z_le n_le τ_ge
  have below := Nat.lt_log2_self (n := (q + 6) * t)
  rw [add_zero, ← Nat.log2_eq_log_two, mul_assoc] at polylog
  generalize ((q + 6) * t).log2 = s at *
  have fifth : s ≤ s ^ 5 := Nat.le_self_pow (by omega) s
  have ratio : c * ((q + 6) * t / s) ≤ t := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q + 6 by omega)
    rw [← mul_assoc, mul_comm (q + 6) c]
    exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le _ s)
  refine identities ((c + 2) * s ^ 5) (by rw [add_mul]; omega) (a := 0)
    (le_trans (le_of_eq (by ring)) (Nat.le_of_mul_le_mul_left polylog (by omega)))
    (((Nat.le_mul_of_pos_left t (by omega)).trans below.le).trans (two_pow_le (by rw [add_mul]; omega))) k_pos U_pos
    (kU.trans (two_pow_le (by rw [add_mul]; omega))) (z_le.trans n_le) le_rfl (by simp) z_pos z_le τ_ge
    fun f l z_le_f f_le lo hi => referees f l (by omega) ((Nat.mul_le_mul_right f (R_le.trans (two_pow_le ratio))).trans lo) ?_
  refine (hi.trans (Nat.mul_le_mul_left _ (f_le.trans (Nat.mul_le_mul_left 2 n_le)))).trans ?_
  rw [← pow_succ', ← pow_add]
  exact two_pow_le (by rw [add_mul]; omega)

/-- **Lemma 10.1.** With as many lookups as a pointer has bits, the overhead is n^o(1). -/
theorem identities_for_many_lookups {η : ℝ} (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ z, 0 < z → z ≤ n → Identities z z n ⌊(n : ℝ) ^ η⌋₊ := by
  obtain ⟨d, d_gt⟩ := exists_nat_gt (1 / η)
  have d_pos : 0 < d := Nat.cast_pos.1 (lt_trans (by positivity) d_gt)
  have root : ∀ᶠ n : ℕ in atTop, n ≤ ⌊(n : ℝ) ^ η⌋₊ ^ d :=
    UpExp.id.eventually_le ((lowExp_floor_rpow pos.le).pow d) ((div_lt_iff₀ pos).1 d_gt)
  have scale : Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ η⌋₊.log2 / 7) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by omega)).comp (tendsto_log2.comp ((lowExp_floor_rpow pos.le).tendsto pos))
  filter_upwards [root, scale.eventually (identities_of_exact_referees (show 0 < 14 * d by omega)),
    scale.eventually_ge_atTop 1]
    with n root identities large z z_pos z_le
  generalize ⌊(n : ℝ) ^ η⌋₊ = τ at *
  refine identities z n τ z_pos z_le (root.trans ?_) ((Nat.le_log2 fun zero => by simp [zero] at large).1 (by omega))
  rw [mul_right_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_log2_self.le.trans (two_pow_le (by omega))) d

/-- With far fewer lookups, the overhead is any small power of their number, however long the pointers are. -/
theorem identities_for_few_lookups (q : ℕ) : ∃ c, ∀ᶠ j : ℕ in atTop, ∀ K z n,
    K ≤ 2 ^ (q * j) → 2 ^ (c * j) ≤ z → z ≤ n → n ≤ 2 ^ (q * j) * z → Identities K z n (2 ^ j) := by
  obtain ⟨C, C_eq⟩ : ∃ C, C = 2 ^ 23 * (q + 3) := ⟨_, rfl⟩
  obtain ⟨x₀, identities⟩ := eventually_atTop.1 (identities_of_referees (show 0 < (q + 1) * 14 by omega))
  have fast : ∀ᶠ w : ℕ in atTop, C * 14 * (23 * (w + 1)) ≤ 2 ^ w := by growth
  obtain ⟨w₀, tiles⟩ := eventually_atTop.1 (tiled_referees.and (fast.and (eventually_ge_atTop x₀)))
  refine ⟨11 * C, (eventually_ge_atTop (2 ^ (23 * w₀) + 7)).mono fun j large K z n K_le z_ge z_le n_le => ?_⟩
  have seven : 7 ≤ j := (Nat.le_add_left ..).trans large
  -- Choose the tiles so that 2^(23 w) is a constant multiple of j.
  obtain ⟨w, above, below⟩ := exists_le_pow_le_mul (b := 2 ^ 23) (x := (q + 3) * j) (by decide)
    (Nat.mul_pos (by omega) (by omega))
  rw [← pow_mul, ← mul_assoc, ← C_eq] at below
  rw [← pow_mul, add_mul] at above
  obtain ⟨⟨k, U, k_pos, U_pos, kU, referees⟩, fast, x₀_le⟩ := tiles w
    (Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right one_lt_two).1 (show 2 ^ (23 * w₀) ≤
      2 ^ (23 * w) by omega)) (by omega))
  have j_le : j ≤ 14 * (j / 7) := by omega
  have C_pos : 0 < C * 14 := by omega
  have room : 23 * (w + 1) * 2 ^ (22 * w) ≤ j / 7 := by
    refine Nat.le_of_mul_le_mul_left ?_ C_pos
    rw [← mul_assoc, mul_assoc C 14 (j / 7)]
    exact (Nat.mul_le_mul_right _ fast).trans (((pow_add ..).ge.trans (two_pow_le (by omega))).trans
      (below.trans (Nat.mul_le_mul_left _ j_le)))
  have ratio : 22 * w * 2 ^ (22 * w) + 2 ^ (22 * w) ≤ j / 7 :=
    le_trans ((Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega))) room
  have x_ge : 23 * (w + 1) ≤ 2 ^ (4 * w) := ((Nat.le_mul_of_pos_left _ C_pos).trans fast).trans (two_pow_le (by omega))
  have long : 2 ^ (11 * 2 ^ (23 * w)) ≤ z := (two_pow_le (by rw [mul_assoc]; omega)).trans z_ge
  refine identities (2 ^ (4 * w)) (by omega) (t := j / 7) (a := z / 2 ^ (q * j))
    ((pow_mul ..).ge.trans ((two_pow_le (show _ ≤ 22 * w by omega)).trans (by omega)))
    (le_trans (by omega) (two_pow_le (show 23 * w ≤ _ by omega))) k_pos U_pos kU
    (K_le.trans (two_pow_le (mul_assoc (q + 1) 14 _ ▸ Nat.mul_le_mul q.le_succ j_le)))
    (K_le.trans ((two_pow_le (by omega)).trans long)) ((Nat.mul_le_mul_right _ K_le).trans (Nat.mul_div_le ..))
    ((Nat.two_pow_pos _).trans_le long) z_le (two_pow_le (by omega)) fun f l z_le_f f_le lo hi => ?_
  have monomials : l / 2 ^ (2 * 2 ^ (23 * w)) ≤ z / 2 ^ (q * j) := by
    have l_le : l ≤ 2 ^ (5 * (j / 7) + (q * j + 1)) * z := by
      rw [pow_add, pow_succ', mul_assoc, mul_assoc]
      exact hi.trans (Nat.mul_le_mul_left _ (by omega))
    rw [← Nat.mul_div_mul_left z _ (Nat.two_pow_pos (5 * (j / 7) + (q * j + 1))), ← pow_add]
    exact (Nat.div_le_div_right l_le).trans (Nat.div_le_div_left (two_pow_le (by omega)) (Nat.two_pow_pos _))
  obtain ⟨l', short, B, B', ρ, referee, few, few'⟩ :=
    referees f l ((long.trans z_le_f).trans ((Nat.le_mul_of_pos_left f (Nat.two_pow_pos _)).trans lo)) (by
      refine le_trans ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right f ((le_trans ?_ (pow_add ..).ge).trans (two_pow_le ratio)))) lo
      exact Nat.mul_le_mul_left _ (((Nat.le_mul_of_pos_right k U_pos).trans kU).trans (two_pow_le (two_pow_le (by omega)))))
  exact ⟨l', short, B, B', ρ, referee, few.trans (two_pow_le monomials), few'.trans (two_pow_le monomials)⟩

end LearningDnf
