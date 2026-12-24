import NashFromLpn.Statements
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Local
import Shared.Cryptography.Noise.Sanity
import Shared.Cryptography.Sampling
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Limits
import Shared.Probability.Birthday

/-!
# Tests of the assumptions

The assumptions cannot be proved. But the one about LPN is the usual one, and the two search problems are not solved by guessing.
Gaussian elimination refutes each of the three where it should.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Filter Matrix Noise

variable {L : Level} [L.IsStandard] {n m k : ℕ}

/-! ## LPN -/

/-- The library's LPN assumption, in which the attacker has as many samples as gates, implies ours. -/
theorem lpnIsHard_of_decisionLPN {δ : ℝ} (hard : DecisionLPN L fun n => n ^ (-δ)) : LpnIsHard L δ :=
  fun i => hard.samples (Shared.PolyBounded.id.pow i)

/-- At the polynomial level the two are the same. -/
theorem lpnIsHard_iff_decisionLPN {δ : ℝ} : LpnIsHard Polynomially δ ↔ DecisionLPN Polynomially fun n => n ^ (-δ) :=
  decisionLPN_polynomially_iff.symm

theorem search_lpn_suffices : SearchLpnSuffices := by
  constructor <;> exact fun _ hard => lpnIsHard_of_decisionLPN hard.decision

/-- As `δ` decreases, the noise increases and the assumption gets weaker. -/
theorem LpnIsHard.more_noise {δ δ' : ℝ} (hard : LpnIsHard Polynomially δ) (pos : 0 < δ') (le : δ' ≤ δ) :
    LpnIsHard Polynomially δ' := by
  refine lpnIsHard_of_decisionLPN ((lpnIsHard_iff_decisionLPN.1 hard).more_noise ?_)
  have vanishes := (tendsto_rpow_neg_atTop pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, vanishes.eventually (gt_mem_nhds one_half_pos)] with n one below
  exact ⟨Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) (neg_le_neg le), below.le⟩

/-- With probability `(1 - η) ^ m` there is no noise at all. -/
private theorem searchHard_without_noise {S : ℕ} {η ε : ℝ} (nonneg : 0 ≤ η) (below : η < 1) (h : (lpn k m η).SearchHard S ε) :
    (lpn k m 0).SearchHard S (ε / (1 - η) ^ m) := fun D small => by
  have none : bernoulliBits (Fin m) 0 = .pure 0 := by rw [bernoulliBits, bernoulliBit, coin_zero]; exact Law.pi_pure 0
  rw [le_div_iff₀ (pow_pos (sub_pos.2 below) m)]
  refine le_trans ?_ (h D small)
  simp only [NoisyEquations.planted, lpn, none, Law.pr_bind, Law.pr_map, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun A => Law.ex_mono _ fun s => ?_
  by_cases found : D (A, A *ᵥ s + 0) = s
  · have quiet : (bernoulliBits (Fin m) η).mass 0 = (1 - η) ^ m := by simp [mass_bernoulli nonneg below.le]
    exact ((mul_le_of_le_one_left (pow_pos (sub_pos.2 below) m).le (Law.pr_le_one ..)).trans quiet.ge).trans
      (Law.pr_mono _ fun e zero => zero ▸ found)
  · exact (mul_eq_zero_of_left (ite_eq_right found) _).trans_le (Law.pr_nonneg ..)

/-- The range of `δ` ends where it must. At the rate `1 / n` or below, `n + 1` samples are often free of errors. -/
theorem lpn_is_easy_at_low_noise {δ : ℝ} (low : 1 ≤ δ) : ¬LpnIsHard Polynomially δ := fun hard => by
  have rate : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (-1 : ℝ) ∧ (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 - 1 / (n : ℝ) ^ 1 := by
    filter_upwards [eventually_ge_atTop 4] with n four
    have := one_div_natCast_le (S := 4) (by omega) four
    rw [Real.rpow_neg_one, pow_one, ← one_div]
    exact ⟨by positivity, by push_cast at this; linarith⟩
  have search := (lpnIsHard_iff_decisionLPN.1 (hard.more_noise one_pos low)).search rate
  have large : ∀ᶠ n : ℕ in atTop, n + 1 ≤ n ^ 6 ∧ 21 * (n + 1) ^ 5 + 2 * n * (n + 1) ≤ n ^ 6 ∧ 32 < n ^ 6 ∧ 2 ≤ n := by growth
  obtain ⟨n, hard, few, small, rare, two⟩ := (Eventually.and (search 6) large).exists
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have below : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast two)
  replace hard := (hard _ few).mono small le_rfl
  simp only [Real.rpow_neg_one] at hard
  have found := lpn_without_noise (searchHard_without_noise (by positivity) below hard) n.le_succ
  have quiet : (1 / 2 : ℝ) ^ 4 ≤ (1 - (n : ℝ)⁻¹) ^ (n + 1) := calc
    _ ≤ ((1 - (n : ℝ)⁻¹) ^ (n / 2)) ^ 4 := by
      have half : ((n / 2 : ℕ) : ℝ) * (n : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ pos]
        exact Nat.cast_div_le.trans_eq (by push_cast; ring)
      have := one_add_mul_le_pow (a := -(n : ℝ)⁻¹) (by linarith) (n / 2)
      rw [← sub_eq_add_neg] at this
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 4
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by linarith) (sub_le_self _ (by positivity)) (by omega)
  rw [show (2 : ℝ) ^ n / 2 ^ (n + 1) = 1 / 2 by rw [pow_succ]; field_simp, le_div_iff₀ (lt_of_lt_of_le (by norm_num) quiet)] at found
  have : (1 / (n ^ 6 : ℕ) : ℝ) ≤ 1 / (33 : ℕ) := one_div_natCast_le (by omega) rare
  push_cast at this found
  linarith

/-! ## Sparse LPN -/

private theorem pr_guess (guess : Str n) : ((unif (Str n)).pr fun x => guess = x ∨ guess = x + 1) ≤ 2 / 2 ^ n := by
  refine ((unif (Str n)).pr_le_add (F := (· = guess)) (G := (· = guess - 1))
    fun _ => .imp Eq.symm fun h => eq_sub_of_add_eq h.symm).trans_eq ?_
  simp [pr_unif_eq, ← two_mul, div_eq_mul_inv]

/-- An attacker that ignores the parities almost never finds the secret or its complement, however large it is. -/
theorem sparseLpn_guess_fails [NeZero n] (μ : ℝ) (A : Tuples n m k → Str n) :
    ((plantedLocal (unif _) (noisyXor μ)).pr fun (seen, x) => A seen.1 = x ∨ A seen.1 = x + 1) ≤ 2 / 2 ^ n :=
  (unif (Tuples n m k)).ex_le_const fun G => le_of_eq_of_le
    ((unif (Str n)).ex_congr fun x => (Law.pi fun i => noisyXor μ fun j => x (G i j)).ex_const
      ((Law.pure x).pr fun x => A G = x ∨ A G = x + 1)) (pr_guess (A G))

/-- At the noise rate 1/2, which the theorems exclude, the parities say nothing and the assumption is true. -/
theorem sparseLpnIsHard_half (k : ℕ) (σ : ℝ) : SparseLpnIsHard L k σ (1 / 2) := by
  refine Level.of_exponential ?_ fun _ _ _ _ _ hard le _ _ A small => hard A (small.mono le)
  filter_upwards [eventually_ge_atTop 2] with n two _ A _
  have blind (z : Str k) : noisyXor (1 / 2) z = unif F2 := by rw [noisyXor, bernoulliBit_half]; exact law_add_left _
  have few : (2 / 2 ^ n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos, one_mul, ← pow_two]
    exact pow_le_pow_right₀ one_le_two two
  simp only [plantedLocal, blind]
  refine (unif (Tuples n _ k)).ex_le_const fun G => (Law.ex_comm (unif (Str n)) ((unif F2).iid _) _).trans_le ?_
  exact Law.ex_le_const _ fun y => (pr_guess (A (G, y))).trans few

/-! ## Goldreich's function -/

/-- An attacker that ignores the outputs almost never finds a preimage, unless the predicate is constant. The first `r` tuples
rarely share a position, and if they do not, then their outputs are independent. -/
theorem goldreich_guess_fails [NeZero n] {P : Str k → F2} (varies : ∀ b, ∃ z, P z ≠ b) (A : Tuples n m k → Str n) {r : ℕ}
    (le : r ≤ m) : ((unif (Tuples n m k)).ex fun G => (unif (Str n)).pr fun x => localFunction P G (A G) = localFunction P G x) ≤
      (1 - 1 / 2 ^ k) ^ r + (r * k).choose 2 / n := by
  let positions (G : Tuples n m k) (p : Fin r × Fin k) : Fin n := G (p.1.castLE le) p.2
  have rare : ((unif (Tuples n m k)).pr fun G => ¬(positions G).Injective) ≤ (r * k).choose 2 / n := by
    have uniform : law positions = unif _ := (law_comp (law_coordinates (Fin.castLE_injective le)) Function.uncurry).trans
      (law_bijective (Equiv.curry ..).symm.bijective)
    show (law positions).pr (¬·.Injective) ≤ _
    rw [uniform]
    simpa using pr_not_injective_le_choose (ι := Fin r × Fin k) (α := Fin n)
  refine (Law.ex_le_add_pr _ (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))) r)
    (fun _ => Law.pr_le_one ..) fun G distinct => ?_).trans (add_le_add le_rfl rare)
  have independent : (law fun (x : Str n) i j => x (positions G (i, j))) = (unif (Str k)).iid (Fin r) :=
    ((law_comp (law_coordinates (not_not.1 distinct)) Function.curry).trans (law_bijective (Equiv.curry ..).bijective)).trans
      (unif_pi _)
  have one (b : F2) : ((unif (Str k)).pr fun z => b = P z) ≤ 1 - 1 / 2 ^ k := by
    obtain ⟨z, other⟩ := varies b
    refine (Law.pr_mono _ (E' := (¬· = z)) fun _ h same => other (same ▸ h.symm)).trans_eq ?_
    simp [Law.pr_not, pr_unif_eq]
  calc ((unif (Str n)).pr fun x => localFunction P G (A G) = localFunction P G x)
    _ ≤ ((unif (Str k)).iid (Fin r)).pr fun z => ∀ i, localFunction P G (A G) (i.castLE le) = P (z i) :=
      independent ▸ (unif (Str n)).pr_mono fun _ same _ => congrFun same _
    _ ≤ ∏ _ : Fin r, (1 - 1 / 2 ^ k : ℝ) :=
      (Law.pr_pi_forall _ fun (i : Fin r) z => localFunction P G (A G) (i.castLE le) = P z).trans_le
        (Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun _ _ => one _)
    _ = (1 - 1 / 2 ^ k) ^ r := by simp

/-! ## Attackers that read the tuples -/

/-- Gaussian elimination, applied to the parities. -/
private def eliminate (seen : Tuples n m k × Str m) : Str n := generalizedInverse (incidence seen.1) *ᵥ seen.2

private theorem hasCirc_eliminate [NeZero n] {c : ℕ} (hm : m ≤ n ^ (c + 1)) (large : k + 25 ≤ n) :
    HasCirc (eliminate (n := n) (m := m) (k := k)) (n ^ ((c + 1) * 6)) := by
  have hn : n ≤ n ^ (c + 1) := Nat.le_self_pow c.succ_ne_zero n
  rw [pow_mul]
  generalize n ^ (c + 1) = M at hm hn
  have p := IsProj.id (α := Tuples n m k × Str m)
  have matrix : HasCirc (incidence : Tuples n m k → _) _ := HasCirc.pi_const fun i => HasCirc.pi_const fun v =>
    HasCirc.sum Finset.univ fun j _ => (hasCirc_eq_const v).comp_proj
      ((IsProj.apply j).comp (IsProj.apply (δ := fun _ => Fin k → Fin n) i))
  have digits : Nat.clog 2 n ≤ M := ((Nat.clog_le_iff_le_pow one_lt_two).2 n.lt_two_pow_self.le).trans hn
  refine (ringCirc_F2.mulVec (((hasCirc_generalizedInverse (n := M) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id)
    (by simpa) (by simpa)).comp matrix).comp_proj p.fst) (p.snd.hasCirc (s := 0))).mono ?_
  simp only [Fintype.card_fin, Finset.card_univ, len_fin, len_F2]
  calc _ ≤ 21 * 1 * M ^ 5 + M * (M * (M * (M + M))) + 0 + 2 * 1 * M * M := by gcongr <;> omega
    _ ≤ 25 * M ^ 5 := by
      have := Nat.pow_le_pow_right (show 0 < M by omega) (show 4 ≤ 5 by omega)
      have := Nat.pow_le_pow_right (show 0 < M by omega) (show 2 ≤ 5 by omega)
      nlinarith
    _ ≤ M ^ 6 := by rw [pow_succ' M 5]; exact Nat.mul_le_mul_right _ (by omega)

private theorem ceil_le_pow {σ : ℝ} {c : ℕ} (long : σ ≤ c) (pos : 1 ≤ n) : ⌈(n : ℝ) ^ σ⌉₊ ≤ n ^ (c + 1) := Nat.ceil_le.2 <| by
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) (by push_cast; linarith)

/-- Goldreich's function is inverted if the predicate is the parity. -/
theorem goldreich_parity_is_easy (k : ℕ) (σ : ℝ) : ¬GoldreichIsHard Polynomially (fun z : Str k => ∑ j, z j) σ := fun hard => by
  obtain ⟨c, long⟩ := exists_nat_ge σ
  obtain ⟨n, hard, large⟩ := (Eventually.and (hard ((c + 1) * 6)) (eventually_ge_atTop (k + 25))).exists
  have : NeZero n := ⟨by omega⟩
  have linear (G : Tuples n ⌈(n : ℝ) ^ σ⌉₊ k) (x : Str n) : localFunction (fun z : Str k => ∑ j, z j) G x = incidence G *ᵥ x :=
    (incidence_mulVec G x).symm
  have := hard eliminate (hasCirc_eliminate (ceil_le_pow long (by omega)) large)
  norm_num [eliminate, linear, ← Matrix.mul_assoc, mul_generalizedInverse_mul] at this

/-- Among `n ^ 2` uniform positions, almost always every position occurs. -/
private theorem rarely_missed [NeZero n] (many : n * n ≤ m) :
    ((unif (Tuples n m 1)).pr fun G => ∃ v, ∀ i, G i 0 ≠ v) < 1 / 2 := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have one (v : Fin n) : ((unif (Tuples n m 1)).pr fun G => ∀ i, G i 0 ≠ v) ≤ Real.exp (-n) := by
    have other : ((unif (Fin 1 → Fin n)).pr fun t => t 0 ≠ v) = 1 - 1 / n := by
      rw [Law.pr_not, Law.pr_congr _ (F := (· = fun _ => v)) fun t => by simp [funext_iff, Fin.forall_fin_one], pr_unif_eq]
      simp
    rw [unif_fun, Law.iid, Law.pr_pi_forall _ fun _ (t : Fin 1 → Fin n) => t 0 ≠ v]
    simp only [other, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (1 - 1 / n : ℝ) ^ m ≤ Real.exp (-(1 / n)) ^ m :=
          pow_le_pow_left₀ (other ▸ Law.pr_nonneg ..) (Real.one_sub_le_exp_neg _) m
      _ ≤ Real.exp (-n) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ pos]
        exact_mod_cast many
  refine (Law.pr_exists_le_card_mul_const _ one).trans_lt ?_
  rw [Fintype.card_fin]
  exact (Real.mul_exp_neg_le_exp_neg_one n).trans_lt (Real.exp_neg_one_lt_d9.trans (by norm_num))

/-- Sparse LPN is solved if the parities show single bits of the secret, without noise. -/
theorem sparseLpn_is_easy_without_noise : ¬SparseLpnIsHard Polynomially 1 2 0 := fun hard => by
  obtain ⟨n, hard, large⟩ := (Eventually.and (hard ((2 + 1) * 6)) (eventually_ge_atTop (1 + 25))).exists
  have : NeZero n := ⟨by omega⟩
  have none : bernoulliBits (Fin ⌈(n : ℝ) ^ (2 : ℝ)⌉₊) 0 = .pure 0 := by
    rw [bernoulliBits, bernoulliBit, coin_zero]; exact Law.pi_pure 0
  have rare := rarely_missed (n := n) (m := ⌈(n : ℝ) ^ (2 : ℝ)⌉₊)
    (Nat.cast_le (α := ℝ).1 (le_trans (by rw [Real.rpow_two, sq, Nat.cast_mul]) (Nat.le_ceil _)))
  have found := hard eliminate (hasCirc_eliminate (ceil_le_pow (c := 2) (by norm_num) (by omega)) large)
  simp only [plantedLocal_noisyXor, none, Law.map_pure, add_zero] at found
  have often : ((unif (Tuples n ⌈(n : ℝ) ^ (2 : ℝ)⌉₊ 1)).pr fun G => ¬∃ v, ∀ i, G i 0 ≠ v) ≤ 1 / 2 := by
    refine le_trans (Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun G all =>
      (Law.pr_eq_one (unif (Str n)) (E := fun x => eliminate (G, incidence G *ᵥ x) = x ∨ _) fun x => ?_).ge) found
    refine .inl (generalizedInverse_mulVec (fun s zero => funext fun v => ?_) x)
    obtain ⟨i, rfl⟩ : ∃ i, G i 0 = v := by simpa using not_exists.1 all v
    simpa [incidence_mulVec] using congrFun zero i
  rw [Law.pr_not] at often
  linarith

end NashFromLpn
