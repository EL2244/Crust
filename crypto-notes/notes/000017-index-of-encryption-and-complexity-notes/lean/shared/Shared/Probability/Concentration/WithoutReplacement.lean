import Shared.Probability.Birthday
import Shared.Probability.Concentration.Chernoff
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Concentration.Jensen

/-!
# Sampling without replacement

Hoeffding showed that a sum of samples drawn without replacement is at least as concentrated as a sum of independent
samples. The sample is the image of a fixed set under a uniform permutation, or a uniform subset of given size.
-/

noncomputable section

open Real Finset Function

variable {ι Ω : Type*} [Fintype Ω] {f : ℝ → ℝ} {ε l u : ℝ}

/-- A uniform permutation maps a fixed set to a uniform set of the same size. -/
theorem law_perm_map_finset {k : ℕ} (h : (powersetCard k (univ : Finset Ω)).Nonempty) {S : Finset Ω} (hS : #S = k) :
    (law fun σ : Equiv.Perm Ω => S.map σ.toEmbedding) = unifOn (powersetCard k univ) h := by
  classical
  have same {T : Finset Ω} (hT : #T = k) : (law fun σ : Equiv.Perm Ω => T.map σ.toEmbedding) =
      ((unif (Equiv.Perm Ω)).map fun σ => S.map σ.toEmbedding) := by
    obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_map_finset_eq S T (hS.trans hT.symm)
    rw [unif_map, ← law_comp (law_mul_right τ) fun σ => S.map σ.toEmbedding]
    exact law_congr fun σ => Finset.map_map _ _ _
  refine Law.ext' fun φ => ?_
  have fixed (σ : Equiv.Perm Ω) : ((unifOn _ h).ex fun T => φ (T.map σ.toEmbedding)) = (unifOn _ h).ex φ := by
    rw [ex_unifOn, ex_unifOn]
    conv_rhs => arg 1; rw [← map_univ_equiv σ, powersetCard_map, sum_map]
    rfl
  rw [← (unif (Equiv.Perm Ω)).ex_const ((unifOn _ h).ex φ), ← Law.ex_congr _ fixed, Law.ex_comm]
  exact ((Law.ex_congr_support _ fun T hT =>
    congrArg (·.ex φ) (same (mem_powersetCard.1 (support_unifOn _ h ▸ hT)).2)).trans (Law.ex_const _ _)).symm

variable [Nonempty Ω]

/-- **Hoeffding's comparison** of sampling without and with replacement. -/
theorem ex_perm_le_ex_iid [Fintype ι] (hf : ConvexOn ℝ Set.univ f) (w : Ω → ℝ) {x : ι → Ω} (hx : Injective x) :
    ((unif (Equiv.Perm Ω)).ex fun σ => f (∑ i, w (σ (x i)))) ≤ (unif (ι → Ω)).ex fun y => f (∑ i, w (y i)) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  have swap {x' : ι → Ω} (hx' : Injective x') (r : ι → ι) : ((unif (Equiv.Perm Ω)).ex fun σ => f (∑ i, w (σ (x' (r i))))) =
      (unif (Equiv.Perm Ω)).ex fun σ => f (∑ i, w (σ (x (r i)))) :=
    congrArg (·.ex fun y => f (∑ i, w (y (r i)))) ((law_perm_comp hx').trans (law_perm_comp hx).symm)
  have fixed (σ : Equiv.Perm Ω) : ((unif (ι → Ω)).ex fun y => f (∑ i, w (σ (y i)))) = (unif (ι → Ω)).ex fun y => f (∑ i, w (y i)) :=
    ex_unif_equiv (Equiv.piCongrRight fun _ : ι => σ) fun y => f (∑ i, w (y i))
  rw [← (unif (Equiv.Perm Ω)).ex_const ((unif (ι → Ω)).ex _), ← Law.ex_congr _ fixed, Law.ex_comm]
  refine Law.const_le_ex _ fun y => ?_
  -- The points `y i` are among `|ι|` distinct points, and we average over the orderings of these.
  obtain ⟨T, sub, -, size⟩ := exists_subsuperset_card_eq (n := Fintype.card ι) (subset_univ (univ.image y)) card_image_le
    (Fintype.card_le_of_injective x hx)
  have e : ι ≃ T := Fintype.equivOfCardEq (by simp [size])
  obtain ⟨r, hr⟩ : ∃ r : ι → ι, ∀ i, y i = e (r i) :=
    ⟨fun i => e.symm ⟨y i, sub (mem_image_of_mem y (mem_univ i))⟩, fun i => by simp⟩
  simp only [hr]
  rw [swap (x' := fun i => e i) (Subtype.val_injective.comp e.injective) r,
    ← (unif (Equiv.Perm ι)).ex_const ((unif (Equiv.Perm Ω)).ex fun σ => f (∑ i, w (σ (x (r i))))),
    ← Law.ex_congr _ fun ρ : Equiv.Perm ι => swap (x' := fun i => x (ρ i)) (hx.comp ρ.injective) r, Law.ex_comm]
  refine Law.ex_mono _ fun σ => le_trans (congrArg f ?_).le (hf.map_ex_le _ fun _ _ => trivial)
  rw [Law.ex_sum, sum_congr rfl fun i _ => ex_unif_comp (law_perm_apply (r i)) fun j => w (σ (x j)), sum_const, card_univ,
    nsmul_eq_mul, sum_eq_card_mul_ex_unif]

variable (S : Finset Ω) {w : Ω → ℝ}

theorem ex_perm_sum (w : Ω → ℝ) : ((unif (Equiv.Perm Ω)).ex fun σ => ∑ a ∈ S, w (σ a)) = #S * (unif Ω).ex w := by
  rw [Law.ex_sum, sum_congr rfl fun a _ => ex_unif_comp (law_perm_apply a) w, sum_const, nsmul_eq_mul]
theorem ex_perm_exp_le (w : Ω → ℝ) :
    ((unif (Equiv.Perm Ω)).ex fun σ => exp (∑ a ∈ S, w (σ a))) ≤ ((unif Ω).ex fun a => exp (w a)) ^ #S := by
  have := ex_perm_le_ex_iid convexOn_exp w (x := fun a : S => (a : Ω)) Subtype.val_injective
  refine (Law.ex_congr _ fun σ => by rw [← sum_coe_sort]).trans_le (this.trans_eq ?_)
  simp only [exp_sum]
  rw [ex_unif_prod fun (_ : S) a => exp (w a), prod_const, card_univ, Fintype.card_coe]
theorem subGaussian_perm_sum (h : ∀ a, l ≤ w a ∧ w a ≤ u) :
    (unif (Equiv.Perm Ω)).SubGaussian (fun σ => ∑ a ∈ S, w (σ a)) (#S * (u - l) ^ 2 / 4) := fun s => by
  have := (ex_perm_exp_le S fun a => s * (w a - (unif Ω).ex w)).trans (pow_le_pow_left₀
    (Law.ex_nonneg _ _ fun _ => (exp_pos _).le) (Law.subGaussian_of_bounded (fun a _ => h a) s) #S)
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← exp_nat_mul] at this
  rw [ex_perm_sum]
  exact this.trans_eq (congrArg exp (by ring))
theorem subPoisson_perm_sum (h : ∀ a, 0 ≤ w a ∧ w a ≤ 1) :
    (unif (Equiv.Perm Ω)).SubPoisson (fun σ => ∑ a ∈ S, w (σ a)) (#S * (unif Ω).ex w) := fun s => by
  simp only [mul_sum, mul_assoc, exp_nat_mul]
  exact (ex_perm_exp_le S fun a => s * w a).trans (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => (exp_pos _).le)
    ((Law.ex_exp_le_coin (fun a _ => h a) s).trans (le_trans (by linarith) (add_one_le_exp _))) #S)

variable {k : ℕ} (hk : (powersetCard k (univ : Finset Ω)).Nonempty)

theorem ex_subset_sum (w : Ω → ℝ) : ((unifOn _ hk).ex fun T => ∑ a ∈ T, w a) = k * (unif Ω).ex w := by
  have size := (mem_powersetCard.1 hk.choose_spec).2
  simpa only [← law_perm_map_finset hk size, ex_law, sum_map, size, Equiv.coe_toEmbedding] using ex_perm_sum hk.choose w
theorem subGaussian_subset_sum (h : ∀ a, l ≤ w a ∧ w a ≤ u) :
    (unifOn _ hk).SubGaussian (fun T => ∑ a ∈ T, w a) (k * (u - l) ^ 2 / 4) := by
  have size := (mem_powersetCard.1 hk.choose_spec).2
  simpa only [← law_perm_map_finset hk size, Law.SubGaussian, ex_law, sum_map, size, Equiv.coe_toEmbedding] using
    subGaussian_perm_sum hk.choose h
theorem subPoisson_subset_sum (h : ∀ a, 0 ≤ w a ∧ w a ≤ 1) :
    (unifOn _ hk).SubPoisson (fun T => ∑ a ∈ T, w a) (k * (unif Ω).ex w) := by
  have size := (mem_powersetCard.1 hk.choose_spec).2
  simpa only [← law_perm_map_finset hk size, Law.SubPoisson, ex_law, sum_map, size, Equiv.coe_toEmbedding] using
    subPoisson_perm_sum hk.choose h

/-! ## The hypergeometric law -/

variable (E : Ω → Prop) [DecidablePred E]

theorem subPoisson_subset_count : (unifOn _ hk).SubPoisson (fun T => #(T.filter E)) (k * (unif Ω).pr E) := by
  simpa only [sum_boole, ← Law.pr_eq] using
    subPoisson_subset_sum hk (w := fun a => if E a then 1 else 0) fun a => by split_ifs <;> norm_num
theorem hoeffding_subset_upper (hε : 0 ≤ ε) :
    ((unifOn _ hk).pr fun T => k * ((unif Ω).pr E + ε) ≤ #(T.filter E)) ≤ exp (-(2 * k * ε ^ 2)) := by
  have := (subGaussian_subset_sum hk (w := fun a => if E a then 1 else 0) (l := 0) (u := 1)
    fun a => by split_ifs <;> norm_num).upper (mul_nonneg (Nat.cast_nonneg k) hε)
  rw [ex_subset_sum, Law.hoeffding_exponent, Law.hoeffding_exponent_mul] at this
  simpa only [sum_boole, ← Law.pr_eq, mul_add, sub_zero, one_pow, div_one] using this
theorem hoeffding_subset_lower (hε : 0 ≤ ε) :
    ((unifOn _ hk).pr fun T => #(T.filter E) ≤ k * ((unif Ω).pr E - ε)) ≤ exp (-(2 * k * ε ^ 2)) := by
  have := (subGaussian_subset_sum hk (w := fun a => if E a then 1 else 0) (l := 0) (u := 1)
    fun a => by split_ifs <;> norm_num).lower (mul_nonneg (Nat.cast_nonneg k) hε)
  rw [ex_subset_sum, Law.hoeffding_exponent, Law.hoeffding_exponent_mul] at this
  simpa only [sum_boole, ← Law.pr_eq, mul_sub, sub_zero, one_pow, div_one] using this
