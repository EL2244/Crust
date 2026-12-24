import Vrf.Select.Statement.Expand
import Vrf.Math.Ideal.Proof.CoefficientCount
/-! # Chernoff's bound for events that are not positively correlated, and counts for permutations -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Finset
open scoped ENNReal
variable {Ω ι B : Type}

theorem mass_eq (p : PMF Ω) (T : Set Ω) : Core.mass p T = (mean p fun w => ind (w ∈ T)).toReal := by
  rw [mean_ind]; rfl
theorem le_of_mass {p : PMF Ω} {T : Set Ω} {r : ℝ} (h : Core.mass p T ≤ r) : mean p (fun w => ind (w ∈ T)) ≤ .ofReal r := by
  rw [mass_eq] at h; exact (ENNReal.ofReal_toReal (mean_ind_ne_top p _)).symm.trans_le (ENNReal.ofReal_le_ofReal h)
theorem mass_le {p : PMF Ω} {T : Set Ω} {r : ℝ} (h0 : 0 ≤ r) (h : mean p (fun w => ind (w ∈ T)) ≤ .ofReal r) :
    Core.mass p T ≤ r := by rw [mass_eq]; exact ENNReal.toReal_le_of_le_ofReal h0 h
theorem prod_ind (s : Finset ι) (E : ι → Prop) : ∏ i ∈ s, ind (E i) = ind (∀ i ∈ s, E i) := by
  induction s using Finset.induction with
  | empty => simp [ind]
  | insert a s h ih => rw [prod_insert h, ih, ← ind_and]; exact ind_congr (by simp)
theorem tail_pos (δ r n : ℝ) : 0 < tail δ r n := Real.exp_pos _

/-- If each set s of events holds together with chance r^|s| at most, more than (1 + δ) r n of the n events hold with
chance exp(-δ² r n / (2 + δ)) at most. -/
theorem chernoff [Fintype ι] (p : PMF Ω) (E : ι → Ω → Prop) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (h : ∀ s : Finset ι, mean p (fun w => ind (∀ i ∈ s, E i w)) ≤ .ofReal r ^ s.card) :
    mean p (fun w => ind ((1 + δ) * r * Fintype.card ι < (univ.filter fun i => E i w).card)) ≤
      .ofReal (tail δ r (Fintype.card ι)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let g : Ω → ℝ≥0∞ := fun w => ∏ i, (1 + .ofReal δ * ind (E i w))
  have gen : mean p g ≤ .ofReal (Real.exp (δ * r * n)) := by
    have e : g = fun w => ∑ s ∈ (univ : Finset ι).powerset, .ofReal δ ^ s.card * ind (∀ i ∈ s, E i w) := funext fun w => by
      simp only [g, prod_one_add, prod_mul_distrib, prod_const, prod_ind]
    rw [e, mean_sum]
    calc _ ≤ ∑ s ∈ (univ : Finset ι).powerset, ∏ _i ∈ s, (ENNReal.ofReal δ * .ofReal r) := sum_le_sum fun s _ => by
            rw [mean_mul, prod_const, mul_pow]; exact mul_le_mul_right (h s) _
      _ = ∏ _i : ι, (1 + ENNReal.ofReal δ * .ofReal r) := (prod_one_add _).symm
      _ ≤ ∏ _i : ι, ENNReal.ofReal (Real.exp (δ * r)) := prod_le_prod' fun _ _ => by
            rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hδ hr)]
            exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (δ * r)])
      _ = _ := by rw [prod_const, card_univ, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]
  let c : ℝ := Real.exp ((1 + δ) * r * n * (2 * δ / (δ + 2)))
  have big : ∀ w, (1 + δ) * r * n < (univ.filter fun i => E i w).card → ENNReal.ofReal c ≤ g w := fun w hw => by
    have e : g w = .ofReal ((1 + δ) ^ (univ.filter fun i => E i w).card) := by
      rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add zero_le_one hδ, ENNReal.ofReal_one, ← prod_const, prod_filter]
      exact prod_congr rfl fun i _ => by unfold ind; split_ifs <;> simp
    rw [e]; refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (show 0 < 1 + δ by linarith), ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (mul_le_mul hw.le (Real.le_log_one_add_of_nonneg hδ) (by positivity) (Nat.cast_nonneg _))
  have mk := (mul_le_mul_right (mean_ind_mono p fun w _ => big w) _).trans ((markov p g (.ofReal c)).trans gen)
  have c0 : ENNReal.ofReal c ≠ 0 := by simpa using Real.exp_pos _
  rw [← ENNReal.mul_le_mul_iff_right c0 ENNReal.ofReal_ne_top]
  refine mk.trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, tail, ← Real.exp_add]
  congr 2; field_simp; ring

/-- A union over contexts. -/
theorem union_le {C : Type} [Fintype C] (p : PMF Ω) (E : C → Ω → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ c, mean p (fun w => ind (E c w)) ≤ .ofReal b) : Core.mass p {w | ∃ c, E c w} ≤ Fintype.card C * b := by
  refine mass_le (by positivity) ((mean_ind_mono p (E' := fun w => ∃ c ∈ (univ : Finset C), E c w) fun w _ u => by
    simpa using u).trans ((mean_ind_exists_le univ p E).trans ((sum_le_sum fun c _ => h c).trans_eq ?_)))
  rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
/-- Independent coordinates of a uniform table. -/
theorem pi_all {K A : Type} [Fintype K] [Fintype A] [Nonempty A] (E : K → A → Prop) {r : ℝ≥0∞}
    (h : ∀ k, mean (unif A) (fun a => ind (E k a)) ≤ r) (s : Finset K) :
    mean (unif (K → A)) (fun t => ind (∀ k ∈ s, E k (t k))) ≤ r ^ s.card := by
  have := Ideal.mean_unif_pi (K := K) fun k (a : A) => if k ∈ s then ind (E k a) else 1
  simp only [prod_ite_mem, univ_inter, prod_ind] at this
  refine this.trans_le ((prod_le_prod' (g := fun k => if k ∈ s then r else 1) fun k _ => ?_).trans_eq ?_)
  · split_ifs
    · exact h k
    · exact mean_le _ fun _ _ => le_rfl
  · rw [prod_ite_mem, univ_inter, prod_const]

variable [Fintype ι] [Fintype B] [Nonempty B]
omit [Nonempty B] in
/-- A permutation takes given values at distinct points with chance 1/(N)_l, and only distinct values. -/
theorem perm_at {x : ι → B} (hx : Injective x) (y : ι → B) :
    mean (unif (Equiv.Perm B)) (fun P => ind ((fun i => P (x i)) = y)) ≤
      ind (Injective y) * ((Fintype.card B).descFactorial (Fintype.card ι) : ℝ≥0∞)⁻¹ := by
  by_cases hy : Injective y
  · have i : Injective fun i => (x i, y i) := fun a b e => hx (congrArg Prod.fst e)
    have := Ideal.perm_count (univ.image fun i => (x i, y i))
      (by simp only [coe_image]; rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ e; rw [hx e])
      (by simp only [coe_image]; rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ e; rw [hy e])
    rw [card_image_of_injective _ i, card_univ] at this
    rw [ind_pos hy, one_mul, ← this]
    exact mean_ind_mono _ fun P _ e => by simp [← e]
  · rw [ind_neg hy, zero_mul, nonpos_iff_eq_zero, mean_ind_eq_zero]
    exact fun P _ e => hy (e ▸ P.injective.comp hx)
omit [Nonempty B] in
theorem perm_set {x : ι → B} (hx : Injective x) (L : Set (ι → B)) :
    mean (unif (Equiv.Perm B)) (fun P => ind ((fun i => P (x i)) ∈ L)) ≤
      (univ.filter fun y => y ∈ L ∧ Injective y).card * ((Fintype.card B).descFactorial (Fintype.card ι) : ℝ≥0∞)⁻¹ := by
  refine (mean_ind_mono _ (E' := fun P => ∃ y ∈ univ.filter (· ∈ L), (fun i => P (x i)) = y) fun P _ u => by
    simpa using u).trans ((mean_ind_exists_le _ _ _).trans ((sum_le_sum fun y _ => perm_at hx y).trans_eq ?_))
  rw [← sum_mul, ← filter_filter, card_filter, Nat.cast_sum]
  congr 2; funext y; unfold ind; split_ifs <;> simp
theorem desc_ratio {a N : ℕ} (h : a ≤ N) (k : ℕ) : a.descFactorial k * N ^ k ≤ a ^ k * N.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (a - k) * N ≤ a * (N - k) := by
      rw [Nat.sub_mul, Nat.mul_sub]; exact Nat.sub_le_sub_left (by rw [mul_comm a]; exact Nat.mul_le_mul_left _ h) _
    calc _ = ((a - k) * N) * (a.descFactorial k * N ^ k) := by rw [Nat.descFactorial_succ]; ring
      _ ≤ (a * (N - k)) * (a ^ k * N.descFactorial k) := Nat.mul_le_mul this ih
      _ = _ := by rw [Nat.descFactorial_succ]; ring
theorem desc_ge (N k : ℕ) (hN : 0 < N) : (N : ℝ) ^ k * (1 - (k : ℝ) ^ 2 / (2 * N)) ≤ N.descFactorial k := by
  have h0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    by_cases neg : 1 - ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * N) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg).trans (by positivity)
    have s : (N : ℝ) - k ≤ (N - k : ℕ) := by
      rcases le_total k N with l | l
      · rw [Nat.cast_sub l]
      · exact (sub_nonpos.2 (Nat.cast_le.2 l)).trans (Nat.cast_nonneg _)
    push_cast at neg ⊢
    have pos : 0 ≤ 1 - (k : ℝ) ^ 2 / (2 * N) := by
      have : (k : ℝ) ^ 2 / (2 * N) ≤ (k + 1) ^ 2 / (2 * N) := by gcongr; linarith
      linarith
    have step : N * (1 - ((k : ℝ) + 1) ^ 2 / (2 * N)) ≤ (N - k) * (1 - (k : ℝ) ^ 2 / (2 * N)) := by
      have : (N - k) * (1 - (k : ℝ) ^ 2 / (2 * N)) - N * (1 - ((k : ℝ) + 1) ^ 2 / (2 * N)) = 1 / 2 + k ^ 3 / (2 * N) := by
        field_simp; ring
      have : 0 ≤ (k : ℝ) ^ 3 / (2 * N) := by positivity
      linarith
    calc _ = N ^ k * (N * (1 - ((k : ℝ) + 1) ^ 2 / (2 * N))) := by ring
      _ ≤ N ^ k * ((N - k : ℕ) * (1 - (k : ℝ) ^ 2 / (2 * N))) := by
          exact mul_le_mul_of_nonneg_left (step.trans (mul_le_mul_of_nonneg_right s pos)) (by positivity)
      _ = (N - k : ℕ) * (N ^ k * (1 - (k : ℝ) ^ 2 / (2 * N))) := by ring
      _ ≤ _ := by gcongr
theorem mass_unif {A : Type} [Fintype A] [Nonempty A] (T : Set A) :
    Core.mass (unif A) T = (univ.filter (· ∈ T)).card / Fintype.card A := by
  rw [mass_eq, mean_unif, ENNReal.toReal_div, card_filter]
  congr 1
  rw [ENNReal.toReal_sum fun _ _ => ind_ne_top _, Nat.cast_sum]
  exact sum_congr rfl fun a _ => by unfold ind; split_ifs <;> simp
/-- Distinct blocks are at most κ times likelier than uniform ones. -/
theorem perm_ratio {x : ι → B} (hx : Injective x) (L : Set (ι → B)) {κ ε : ℝ} (hκ : 0 ≤ κ) (hL : Core.mass (unif _) L ≤ ε)
    (h : 1 ≤ κ * (1 - (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card B))) :
    mean (unif (Equiv.Perm B)) (fun P => ind ((fun i => P (x i)) ∈ L)) ≤ .ofReal (κ * ε) := by
  have hN : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  have d := desc_ge (Fintype.card B) (Fintype.card ι) Fintype.card_pos
  set F := (Fintype.card B).descFactorial (Fintype.card ι)
  have e : (Fintype.card B : ℝ) ^ Fintype.card ι ≤ κ * F :=
    (le_mul_of_one_le_right (by positivity) h).trans (by rw [mul_left_comm]; gcongr)
  have F0 : (0 : ℝ) < F := by
    by_contra z; have : (F : ℝ) = 0 := le_antisymm (not_lt.1 z) (Nat.cast_nonneg _)
    rw [this, mul_zero] at e; exact absurd e (not_le.2 (by positivity))
  rw [mass_unif, Fintype.card_fun, Nat.cast_pow, div_le_iff₀ (by positivity)] at hL
  refine (perm_set hx L).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast F, ← ENNReal.ofReal_inv_of_pos F0, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ε0 : 0 ≤ ε := by
    by_contra z; exact absurd (hL.trans_lt (mul_neg_of_neg_of_pos (not_le.1 z) (by positivity))) (not_lt.2 (Nat.cast_nonneg _))
  rw [← div_eq_mul_inv, div_le_iff₀ F0]
  calc _ ≤ ((univ.filter (· ∈ L)).card : ℝ) := Nat.cast_le.2 (card_le_card fun y => by simp +contextual)
    _ ≤ ε * (κ * F) := hL.trans (by gcongr)
    _ = _ := by ring
/-- Sampling without replacement: distinct points all fall in T with chance (|T|/N)^l at most. -/
theorem perm_into {x : ι → B} (hx : Injective x) (T : Set B) {ρ : ℝ} (hT : Core.mass (unif _) T ≤ ρ) :
    mean (unif (Equiv.Perm B)) (fun P => ind (∀ i, P (x i) ∈ T)) ≤ .ofReal ρ ^ Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  refine (perm_set hx {y | ∀ i, y i ∈ T}).trans ?_
  set a := (univ.filter (· ∈ T)).card
  have c : (univ.filter fun y : ι → B => y ∈ {y : ι → B | ∀ i, y i ∈ T} ∧ Injective y).card ≤ a.descFactorial (Fintype.card ι) := by
    rw [show a = Fintype.card T from (Fintype.card_of_subtype _ (by simp)).symm, ← Fintype.card_embedding_eq, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun y => ⟨fun i => ⟨y.1 i, (mem_filter.1 y.2).2.1 i⟩, fun _ _ e =>
      (mem_filter.1 y.2).2.2 (congrArg Subtype.val e)⟩) fun y y' e => Subtype.ext (funext fun i => ?_)
    exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe e) i)
  have F0 : (0 : ℝ) < (Fintype.card B).descFactorial (Fintype.card ι) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 (Fintype.card_le_of_injective x hx))
  rw [mass_unif] at hT
  have ρ0 : 0 ≤ ρ := le_trans (by positivity) hT
  rw [← ENNReal.ofReal_pow ρ0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Nat.descFactorial _ _),
    ← ENNReal.ofReal_inv_of_pos F0, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have r : (a.descFactorial (Fintype.card ι) * (Fintype.card B : ℝ) ^ Fintype.card ι) ≤
      a ^ Fintype.card ι * (Fintype.card B).descFactorial (Fintype.card ι) := by
    exact_mod_cast desc_ratio (card_le_univ _) _
  rw [← div_eq_mul_inv, div_le_iff₀ F0]
  refine le_trans (b := (a.descFactorial (Fintype.card ι) : ℝ)) (by convert Nat.cast_le (α := ℝ).2 c) (le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hT _) F0.le))
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact r
end Vrf.Select
