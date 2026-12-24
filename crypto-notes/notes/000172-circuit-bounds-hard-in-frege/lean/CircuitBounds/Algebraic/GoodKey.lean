import CircuitBounds.Algebraic.Bias
import CircuitBounds.Algebraic.Equations
/-!
# Vectors that are independent where the refutation looks

There are `2 ^ n` vectors of dimension `N`, so we cannot ask that every set of `Ω(N)` of them be independent. But a short
refutation looks at few sets, and a union bound shows that some key of the generator is good for all of those.
-/
noncomputable section
namespace CircuitBounds.Algebraic
open Finset
variable {Key : Type} [Fintype Key] [Nonempty Key] {n N p w : ℕ} [Fact p.Prime] {G : Key → Input n → Fin N → ZMod p}

/-- Each coordinate of a form of `Z` is affine in the same coordinate of the vectors of the inputs of `Z`. -/
theorem form_is_affine (Z : Finset (Input n × Fin N)) (d : Z × Fin 3 → ZMod p) (k : Fin N) :
    ∃ (γ : Input n → ZMod p) (t : ZMod p), SupportedOn γ Z ∧
      ∀ a : Input n → Fin N → ZMod p, (∑ z, d z • stageForm a z.1 z.2) k = ∑ α, γ α * a α k + t := by
  have one (z : Z × Fin 3) : ∃ γ t : ZMod p, ∀ a : Input n → Fin N → ZMod p, stageForm a z.1 z.2 k = γ * a z.1.val.1 k + t :=
    match z with
    | (stage, 0) => ⟨0, (Pi.single stage.val.2 1 : Fin N → ZMod p) k, by simp [stageForm]⟩
    | (stage, 1) => ⟨if k.val < stage.val.2.val then 1 else 0, 0, by simp [stageForm, truncate]⟩
    | (stage, 2) => ⟨1, 0, by simp [stageForm]⟩
  choose γ t affine using one
  refine ⟨fun α => ∑ z, if z.1.val.1 = α then d z * γ z else 0, ∑ z, d z * t z, fun α outside => ?_, fun a => ?_⟩
  · exact sum_eq_zero fun z _ => ite_eq_right fun e => outside (mem_image.2 ⟨_, z.1.2, e⟩)
  · simp only [Finset.sum_apply, Pi.smul_apply, affine, smul_eq_mul, mul_add, sum_add_distrib, sum_mul]
    rw [sum_comm]
    simp [mul_assoc]

/-- One dependence amounts to `N` independent equations, one for each coordinate. -/
theorem pr_dependence_le (bias : HasSmallBias G) {Z Z' : Finset (Input n × Fin N)} (small : Z'.card + Z.card ≤ N)
    {c : Input n → ZMod p} (supported : SupportedOn c Z') (new : ¬SupportedOn c Z) (d : Z × Fin 3 → ZMod p) :
    ((unif Key).pr fun key => ∑ z, d z • stageForm (G key) z.1 z.2 = ∑ α, c α • G key α) ≤ 3 / p ^ N := by
  choose γ t old affine using form_is_affine Z d
  have within (k) : SupportedOn (c + -γ k) (Z' ∪ Z) := supported.add fun α outside => by simp [old k α outside]
  obtain ⟨α₀, outside, nonzero⟩ := not_forall₂.1 new
  have survives (k) : (c + -γ k) α₀ ≠ 0 := by simpa [old k α₀ outside] using nonzero
  have bound := pr_equations_le bias (Fintype.card_fin N).le (S := inputsOf (Z' ∪ Z))
    (card_image_le.trans ((card_union_le _ _).trans small)) (fun k α => Pi.single k ((c + -γ k) α))
    (fun k => ⟨α₀, not_not.1 (mt (within k α₀) (survives k)), k, by simpa using survives k,
      fun k' ne => Pi.single_eq_of_ne ne.symm _⟩) t
  rw [Fintype.card_fin] at bound
  refine (Law.pr_mono _ fun key dependence k => ?_).trans bound
  have coordinate := congrFun dependence k
  rw [affine, Finset.sum_apply] at coordinate
  simp only [single_dotProduct]
  rw [sum_subset (subset_univ _) fun α _ outside => by rw [within k α outside, zero_mul]]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_mul, neg_mul, sum_add_distrib, sum_neg_distrib]
    at coordinate ⊢
  linear_combination -coordinate

theorem pr_not_independent_le (bias : HasSmallBias G) {Z Z' : Finset (Input n × Fin N)} (small : Z'.card + Z.card ≤ N) :
    ((unif Key).pr fun key => ¬Independent (G key) Z Z') ≤ p ^ Z'.card * (p ^ (Z.card * 3) * (3 / p ^ N)) := by
  classical
  let bad := univ.filter fun c : Input n → ZMod p => SupportedOn c Z' ∧ ¬SupportedOn c Z
  have few : bad.card ≤ p ^ Z'.card := calc
    bad.card ≤ (univ : Finset (inputsOf Z' → ZMod p)).card :=
      card_le_card_of_injOn (fun c α => c α) (fun _ _ => by simp) fun c hc c' hc' e => funext fun α => by
        by_cases mem : α ∈ inputsOf Z'
        exacts [congrFun e ⟨α, mem⟩, ((mem_filter.1 hc).2.1 α mem).trans ((mem_filter.1 hc').2.1 α mem).symm]
    _ = p ^ (inputsOf Z').card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (Fact.out : p.Prime).pos card_image_le
  have each (c) (hc : c ∈ bad) := (unif Key).pr_exists_le_card_mul_const
    (pr_dependence_le bias small (mem_filter.1 hc).2.1 (mem_filter.1 hc).2.2)
  refine ((Law.pr_mono _ fun key dependent => ?_).trans ((unif Key).pr_exists_mem_le_card_mul bad each)).trans ?_
  · simp only [Independent, not_forall] at dependent
    obtain ⟨c, supported, mem, new⟩ := dependent
    exact ⟨c, mem_filter.2 ⟨mem_univ c, supported, new⟩, (Submodule.mem_span_range_iff_exists_fun _).1 mem⟩
  · rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    gcongr
    exact_mod_cast few

/-- **Lemma 13.3.** Some key is good for a given family of `2 ^ w` sets of `w` stages. -/
theorem exists_good_key (bias : HasSmallBias G) {𝒴 : Finset (Finset (Input n × Fin N))} (few : 𝒴.card ≤ 2 ^ w)
    (small : ∀ Z ∈ 𝒴, Z.card ≤ w) (long : 8 * w + 2 ≤ N) : ∃ key, GoodFor (G key) 𝒴 := by
  have two_le : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have one_le : (1 : ℝ) ≤ p := by linarith
  have each (Z) (hZ : Z ∈ 𝒴) (Z₁) (h₁ : Z₁ ∈ 𝒴) (Z₂) (h₂ : Z₂ ∈ 𝒴) :
      ((unif Key).pr fun key => ¬Independent (G key) Z (Z₁ ∪ Z₂)) ≤ p ^ (w + w) * (p ^ (w * 3) * (3 / p ^ N)) := by
    have := small Z hZ
    have := (card_union_le Z₁ Z₂).trans (Nat.add_le_add (small Z₁ h₁) (small Z₂ h₂))
    refine (pr_not_independent_le bias (by omega)).trans ?_
    gcongr <;> assumption
  have union := (unif Key).pr_exists_mem_le_card_mul 𝒴 fun Z hZ => (unif Key).pr_exists_mem_le_card_mul 𝒴 fun Z₁ h₁ =>
    (unif Key).pr_exists_mem_le_card_mul 𝒴 (each Z hZ Z₁ h₁)
  have count : (𝒴.card : ℝ) ≤ p ^ w := le_trans (by exact_mod_cast few) (pow_le_pow_left₀ zero_le_two two_le w)
  obtain ⟨key, -, good⟩ := Law.exists_not_of_pr_lt_one _ <| union.trans_lt <| calc
    _ ≤ (p ^ w * (p ^ w * (p ^ w * (p ^ (w + w) * (p ^ (w * 3) * (3 / p ^ N))))) : ℝ) := by gcongr
    _ = p ^ (8 * w) * 3 / p ^ N := by ring
    _ < 1 := (div_lt_one (by positivity)).2 <| calc
      (p ^ (8 * w) * 3 : ℝ) < p ^ (8 * w) * p ^ 2 := by gcongr; nlinarith
      _ ≤ p ^ N := by rw [← pow_add]; exact pow_le_pow_right₀ one_le long
  exact ⟨key, fun Z hZ Z₁ h₁ Z₂ h₂ => not_not.1 fun bad => good ⟨Z, hZ, Z₁, h₁, Z₂, h₂, bad⟩⟩

end CircuitBounds.Algebraic
