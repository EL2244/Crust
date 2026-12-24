import ShamirLeakage.Leakage.Estimate

/-!
# Leakage from every share (Theorems 13.4 and 8.2)

We sum the estimate for product sets over all values of the leakage. The relations are the same for all values, so each
relation's total is a product over the parties, in which each party that it involves contributes at most about `c_m`.
-/

namespace ShamirLeakage

open Finset Real

namespace Resilience

variable {n m : ℕ}

/-- The total of one relation's terms over all values of the leakage. -/
theorem sum_terms_le (μ : Fin n → Law (Fin m → Bool)) (W : Finset (Fin n)) {ε c : ℝ} (hε : 0 ≤ ε)
    (le : arcFactor m + 2 ^ m * ε ≤ c) :
    ∑ b : Fin n → Fin m → Bool, ∏ i,
      (if i ∈ W then min ((μ i).mass (b i)) (sin (π * (μ i).mass (b i)) / π + ε) else (μ i).mass (b i)) ≤ c ^ #W := by
  rw [← Fintype.prod_sum
    fun i b => if i ∈ W then min ((μ i).mass b) (sin (π * (μ i).mass b) / π + ε) else (μ i).mass b]
  refine (prod_le_prod₀ (g := fun i => if i ∈ W then c else 1) (fun i _ => sum_nonneg fun b _ => ?_)
    fun i _ => ?_).trans_eq (by simp)
  · have nonneg := (μ i).mass_nonneg b
    have := sin_nonneg_of_mem_Icc (pi_mul_mem_Icc nonneg ((μ i).mass_le_one b))
    positivity
  · split_ifs
    · refine (sum_le_sum fun b _ => min_le_right _ _).trans (le_trans ?_ le)
      simpa [sum_add_distrib] using sum_sin_le_arcFactor (μ i)
    · exact (μ i).sum_mass.le

/-- With `C = 2 d m`, the errors of the expansion add up to at most `2 ^ (-k)`. -/
theorem sum_errors_le {d k : ℕ} (hm : 1 ≤ m) (le : k ≤ n) (steps : 9 * n ≤ d * k) :
    ∑ _b : Fin n → Fin m → Bool, (2 : ℝ) ^ (-(2 * d * m * k : ℝ)) ≤ 2⁻¹ ^ k := by
  rw [show (2 * d * m * k : ℝ) = (2 * d * m * k : ℕ) by push_cast; rfl, rpow_neg zero_le_two, rpow_natCast, ← inv_pow]
  refine le_of_eq_of_le (by simp [← pow_mul]) (two_pow_mul_half_pow_le (a := m * n) (b := 2 * d * m * k) ?_)
  linarith [Nat.mul_le_mul_left m steps, Nat.mul_le_mul_right n hm, n.zero_le]

/-- The error of the arc bound is small next to `1 - c_m`. -/
theorem arc_error_le {C γ : ℝ} (hm : 1 ≤ m) (hC : 2 * m ≤ C) (pos : 0 < γ) (third : γ ≤ 1 / 3) :
    2 ^ m * 2 ^ (-(C / γ)) ≤ γ * (4 ^ m)⁻¹ := by
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have exponent : (3 * m : ℕ) + γ⁻¹ ≤ C / γ := by
    rw [le_div_iff₀ pos, add_mul, inv_mul_cancel₀ pos.ne']
    push_cast
    nlinarith
  calc (2 : ℝ) ^ m * 2 ^ (-(C / γ)) ≤ 2 ^ m * (2 ^ (3 * m) * 2 ^ γ⁻¹)⁻¹ := by
        rw [← rpow_natCast 2 (3 * m), ← rpow_add two_pos, ← rpow_neg zero_le_two]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg exponent)) (by positivity)
    _ ≤ 2 ^ m * (2 ^ (3 * m) * γ⁻¹)⁻¹ := by
      gcongr _ * (_ * ?_)⁻¹
      exact le_rpow_of_logb_le one_lt_two (logb_two_le_self (by positivity))
    _ = _ := by rw [pow_mul, show (2 : ℝ) ^ 3 = 2 * 4 by norm_num, mul_pow]; field_simp

/-- **Inequality (13.3).** The leakage from a coset differs from that of independent shares by the error of the
expansion, and by a power of about `c_m` for each of a few long relations. -/
theorem close_up_to_relations : ForLargeK fun d K k => ∀ (n m : ℕ) (γ : ℝ), 1 ≤ k → k ≤ n → 9 * n ≤ d * k → 1 ≤ m →
    0 < γ → γ ≤ 1 / 3 → m / γ ≤ K → ∀ (p : ℕ) [Fact p.Prime], n < p →
    ∀ z v y : Fin n → ZMod p, Function.Injective z → (∀ i, v i ≠ 0) → ∀ L : Leakage (ZMod p) n m,
      ∃ (r : ℕ) (length : Fin r → ℕ), r ≤ few k ∧ (∀ j, (1 - γ) * k ≤ length j) ∧
        Close ((2⁻¹ ^ k + ∑ j, (arcFactor m + γ * (1 - arcFactor m)) ^ length j) / 2)
          ((grsCoset k z v y).map fun x i => L i (x i)) ((unif (Fin n → ZMod p)).map fun x i => L i (x i)) := by
  obtain ⟨a, estimate⟩ := few_long_relations
  for_large_k [(forLargeK_log a).comp fun d K => 2 * d * K]
  intro d K k large n m γ pos le steps hm hγ hγ' hK p _ hp z v y hz hv L
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have twice : (2 * m : ℝ) ≤ 2 * d * m := by
    nlinarith only [one, (Nat.one_le_cast (α := ℝ)).2 (one_le_steps (pos.trans le) steps)]
  -- Each value of the leakage confines the shares to a product set.
  obtain ⟨r, W, count, long, error⟩ := estimate n k d (2 * d * m) γ pos le steps (by linarith) hγ (by linarith)
    (large _ (by rw [mul_div_assoc]; push_cast; gcongr)) p hp z v y hz hv (Fin m → Bool)
    (by simpa using rpow_le_rpow_of_exponent_le one_le_two (by linarith : (m : ℝ) ≤ 2 * d * m))
    fun i b => {x | L i x = b}
  set μ := fun i => (unif (ZMod p)).map (L i)
  have density (i b) : (#{x | L i x = b} / p : ℝ) = (μ i).mass b := by rw [Law.mass_map, pr_unif, ZMod.card]
  simp only [density, mem_filter, mem_univ, true_and] at error
  -- Sum over the values.
  have total := sum_le_sum fun b (_ : b ∈ univ) => error b
  rw [sum_add_distrib, sum_comm] at total
  refine ⟨r, fun j => #(W j), count, long,
    close_of_sum_abs (le_of_eq_of_le (sum_congr rfl fun b _ => ?_) (total.trans ?_))⟩
  · simp only [Law.pr_map, funext_iff (g := b), μ, Law.mass_map]
    rw [unif_pi, Law.pr_pi_forall (fun _ => unif (ZMod p)) fun i x => L i x = b i]
  have arc := (arc_error_le hm twice hγ hγ').trans (mul_le_mul_of_nonneg_left (le_one_sub_arcFactor hm) hγ.le)
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact add_le_add (sum_errors_le hm le steps)
    (sum_le_sum fun j _ => sum_terms_le μ (W j) (by positivity) (by linarith))

/-- **The relations fade.** A third of `γ` each goes to the error of the arc bound, to the length of the relations, and
to their number. -/
theorem relations_fade {K k r : ℕ} {γ : ℝ} {length : Fin r → ℕ} (hm : 1 ≤ m) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hK : m / γ ≤ K)
    (large : (2 * (2 * (3 * K * 4 ^ K))) ^ 3 ≤ k) (count : r ≤ few k) (long : ∀ j, (1 - γ / 3) * k ≤ length j) :
    2⁻¹ ^ k + ∑ j, (arcFactor m + γ / 3 * (1 - arcFactor m)) ^ length j ≤
      (arcFactor m + γ * (1 - arcFactor m)) ^ k := by
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have half := half_le_arcFactor hm
  have gap := le_one_sub_arcFactor hm
  have tiny : (0 : ℝ) < (4 ^ m)⁻¹ := by positivity
  have bits : m ≤ K := by exact_mod_cast (le_div_self (by linarith) hγ hγ').trans hK
  have hK' : 0 < K := by omega
  have margin : ((3 * K * 4 ^ K : ℕ) : ℝ)⁻¹ ≤ γ / 3 * (1 - arcFactor m) :=
    calc _ ≤ (3 * (1 / γ) * 4 ^ m)⁻¹ := by
          push_cast
          gcongr
          exacts [le_trans (by gcongr) hK, by norm_num]
      _ = γ / 3 * (4 ^ m)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have loss : 0 ≤ γ / 3 * (1 - arcFactor m) := le_trans (by positivity) margin
  exact sum_pow_le (by positivity) large count (by linarith) (by nlinarith only [gap, tiny, hγ']) (by linarith)
    (by linarith) long (by linarith [mul_nonneg hγ.le loss])

/-- Any `m` bits from each coordinate of a coset of dimension `k` are within `ε` of those from a uniform vector. -/
def CosetsLookUniform {F : Type} [Field F] [Fintype F] (z : Fin n → F) (k m : ℕ) (ε : ℝ) : Prop :=
  ∀ v y : Fin n → F, (∀ i, v i ≠ 0) → ∀ L : Leakage F n m,
    Close ε ((grsCoset k z v y).map fun x i => L i (x i)) ((unif (Fin n → F)).map fun x i => L i (x i))

/-- **Theorem 13.4,** in a form that contains both of its parts. -/
theorem cosets_look_uniform : ForLargeK fun d K k => ∀ (n m : ℕ) (γ : ℝ), 1 ≤ k → k ≤ n → 9 * n ≤ d * k → 1 ≤ m →
    0 < γ → γ ≤ 1 → m / γ ≤ K → ∀ (p : ℕ) [Fact p.Prime], n < p → ∀ z : Fin n → ZMod p, Function.Injective z →
      CosetsLookUniform z k m ((arcFactor m + γ * (1 - arcFactor m)) ^ k / 2) := by
  for_large_k [close_up_to_relations.comp fun _ K => 3 * K, ForLargeK.le fun _ K => (2 * (2 * (3 * K * 4 ^ K))) ^ 3]
  rintro d K k ⟨close, large⟩ n m γ pos le steps hm hγ hγ' hK p _ hp z hz v y hv L
  obtain ⟨r, length, count, long, close⟩ := close n m (γ / 3) pos le steps hm (by positivity) (by linarith)
    (by rw [div_div_eq_mul_div, mul_div_right_comm]; push_cast; linarith) p hp z v y hz hv L
  exact close.mono (div_le_div_of_nonneg_right (relations_fade hm hγ hγ' hK large count long) zero_le_two)

/-- Corrupting `θ` parties leaves a coset of dimension `k`, and then every secret leaks like a uniform vector. -/
theorem CosetsLookUniform.resilient {F : Type} [Field F] [Fintype F] {z : Fin n → F} {k θ t : ℕ} {ε ε' : ℝ}
    (h : CosetsLookUniform z k m (ε / 2)) (hz : ValidPoints z) (room : k + θ < t) (le : ε ≤ ε') :
    (shamir t z).Resilient θ m ε' := by
  intro Θ few L s s' view
  obtain ⟨v, hv, redraw⟩ := shamir_redraw (k := k) (t := t) (Θ := Θ) hz (by omega)
  set complete := fun (ω : Θ → F) (b : Fin n → Fin m → Bool) =>
    (ω, fun i => if h : i ∈ Θ then L ω i (ω ⟨i, h⟩) else b i)
  have simulated (s : F) : Close (ε / 2) ((shamir t z s).map view)
      ((unif (Θ → F)).bind fun ω => ((unif (Fin n → F)).map fun x i => L ω i (x i)).map (complete ω)) := by
    rw [congrArg (Law.map · view) (redraw s), ← shamir_restrict hz (t := t) (by omega) s, Law.map_bind, Law.bind_map]
    refine Close.bind _ fun y => ?_
    convert (h v y hv (L fun j => y j)).map (complete fun j => y j) using 1
    rw [Law.map_map, Law.map_map]
    refine Law.map_congr _ fun x => ?_
    simp only [view, complete, coe_mem, ite_true]
    exact congrArg _ (funext fun i => by split_ifs <;> rfl)
  exact (((simulated s).trans (simulated s').symm).mono (by linarith)).statDist_le

end Resilience

open Resilience

/-- **Theorem 13.4.** Part (a) takes `γ = 1 / 9`. -/
theorem coset_leakage : CosetLeakage := by
  obtain ⟨a, large⟩ := cosets_look_uniform.exists_const
  refine ⟨a + 4, fun n k d m pos le steps hm p _ hp z v y hz hv L => ?_⟩
  intro leak Δ
  have uniform (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : m / γ * 2 ^ (a * d) ≤ logb 2 k) :
      Δ ≤ (arcFactor m + γ * (1 - arcFactor m)) ^ k :=
    (le_div_iff₀' two_pos).1 (large d k (m / γ) (one_le_steps (by omega) steps)
      ((one_le_div hγ).2 (hγ'.trans (Nat.one_le_cast.2 hm))) hk
      n m γ pos le steps hm hγ hγ' (Nat.le_ceil _) p hp z hz v y hv L).statDist_le
  have half := half_le_arcFactor hm
  have gap := arcFactor_le hm
  have tiny : (0 : ℝ) < (4 ^ m)⁻¹ := by positivity
  have spare {x : ℝ} (hx : 0 ≤ x) : 16 * (x * 2 ^ (a * d)) ≤ x * 2 ^ ((a + 4) * d) :=
    calc _ = x * 2 ^ (a * d + 4) := by ring
      _ ≤ _ := by gcongr; exacts [one_le_two, by linarith [one_le_steps (by omega) steps]]
  refine ⟨fun hk => ?_, fun γ hγ hγ' hk => ?_⟩
  · have : (0 : ℝ) ≤ m * 2 ^ (a * d) := by positivity
    exact (uniform (1 / 9) (by norm_num) (by norm_num) (by linarith [spare m.cast_nonneg])).trans
      (pow_le_exp (by linarith) (by linarith) k)
  · have : (0 : ℝ) ≤ m / γ * 2 ^ (a * d) := by positivity
    exact (uniform γ hγ hγ' (by linarith [spare (x := m / γ) (by positivity)])).trans
      (pow_le_pow_left₀ (by nlinarith) (by nlinarith) k)

/-- **Theorem 8.2.** Both parts are Theorem 13.4 for the uncorrupted shares. -/
theorem local_leakage : LocalLeakage := by
  obtain ⟨a, close⟩ := coset_leakage
  refine ⟨a, fun n t θ k d m le dealer pos steps hm p _ z hz => ?_⟩
  have close (v y) := close n k d m pos (by omega) steps hm p (lt_of_validPoints hz) z v y hz.1
  exact ⟨fun hk => CosetsLookUniform.resilient
      (fun v y hv L => statDist_le_iff.1 ((le_div_iff₀' two_pos).2 ((close v y hv L).1 hk))) hz (by omega) le_rfl,
    fun γ hγ hγ' hk => CosetsLookUniform.resilient
      (fun v y hv L => statDist_le_iff.1 ((le_div_iff₀' two_pos).2 ((close v y hv L).2 γ hγ hγ' hk))) hz (by omega)
      le_rfl⟩

end ShamirLeakage
