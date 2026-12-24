import Shared.Probability.Fourier.EfronStein

/-!
# Functions on which no small set has much effect (Lemma 10.2)

If the mean of `h` stays small whenever a few variables are fixed, then `h` has little weight on its low degrees.

The heart of the proof is the bound `E[u² h] ≤ 3ᵏ √γ E[u²]` for `u` of degree `k`. The paper gets it by expanding `u²`.
We get it by induction on the variables, as for Lemma 8.4.
-/

namespace CoinFlipping

open EfronStein Finset Function

variable {ι α : Type} [DecidableEq ι]

/-- The inequality for one variable, in which `c` is the constant part and `v` has mean zero. -/
private theorem one_variable (ν : Law α) (c : ℝ) {v : α → ℝ} (mean : ν.ex v = 0) (h : α → ℝ) :
    (ν.ex fun a => (c + v a) ^ 2 * h a) ≤ c ^ 2 * √(ν.ex fun a => h a ^ 2) +
      ν.ex fun a => 2 * (v a ^ 2 * √(ν.ex fun a => h a ^ 2)) + v a ^ 2 * h a := by
  have H0 := ν.ex_nonneg (fun a => h a ^ 2) fun _ => sq_nonneg _
  have V0 := ν.ex_nonneg (fun a => v a ^ 2) fun _ => sq_nonneg _
  have square : (ν.ex fun a => (c ^ 2 + 2 * c * v a) ^ 2) ≤ (c ^ 2 + 2 * ν.ex fun a => v a ^ 2) ^ 2 := by
    rw [ν.ex_congr (ψ := fun a => c ^ 4 + 4 * c ^ 3 * v a + 4 * c ^ 2 * v a ^ 2) fun a => by ring,
      Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, mean]
    linarith [sq_nonneg (ν.ex fun a => v a ^ 2)]
  have cauchy : (ν.ex fun a => (c ^ 2 + 2 * c * v a) * h a) ≤
      (c ^ 2 + 2 * ν.ex fun a => v a ^ 2) * √(ν.ex fun a => h a ^ 2) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((ν.ex_mul_sq_le _ _).trans ?_)
    rw [mul_pow, Real.sq_sqrt H0]
    exact mul_le_mul_of_nonneg_right square H0
  rw [ν.ex_congr (ψ := fun a => (c ^ 2 + 2 * c * v a) * h a + v a ^ 2 * h a) fun a => by ring,
    Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_mul_const]
  linarith

/-- `u` depends only on the variables in `S`, and has mean zero in each of them. -/
structure IsComponent (μ : ι → Law α) (S : Finset ι) (u : (ι → α) → ℝ) : Prop where
  dependsOn : DependsOn u S
  mean_zero : ∀ i ∈ S, ∀ y, ((μ i).ex fun a => u (update y i a)) = 0

variable {μ : ι → Law α}

/-- Fixing one of the variables of a component gives a component of the others. -/
theorem IsComponent.fix {S : Finset ι} {i : ι} {u : (ι → α) → ℝ} (hu : IsComponent μ (insert i S) u) (hi : i ∉ S)
    (a : α) : IsComponent μ S fun y => u (update y i a) where
  dependsOn x y same := hu.dependsOn fun j hj => by
    rcases mem_insert.1 hj with rfl | hj
    · simp
    · simp [update_apply, same j hj]
  mean_zero j hj y := by
    simpa only [update_comm (ne_of_mem_of_not_mem hj hi)] using hu.mean_zero j (mem_insert_of_mem hj) (update y i a)

variable [Fintype ι] {γ : ℝ}

/-- Against a function `h` whose mean square stays below `γ` when variables of a component are fixed, each variable
of a component costs a factor 3. -/
theorem ex_sq_mul_le (U : Finset ι) {u : Finset ι → (ι → α) → ℝ} {h : (ι → α) → ℝ}
    (hu : ∀ S ⊆ U, IsComponent μ S (u S))
    (small : ∀ S ⊆ U, (∃ y, u S y ≠ 0) → ∀ J ⊆ S, ∀ y, condEx μ (fun y => h y ^ 2) J y ≤ γ) :
    ((Law.pi μ).ex fun y => (∑ S ∈ U.powerset, u S y) ^ 2 * h y) ≤
      √γ * ∑ S ∈ U.powerset, 3 ^ #S * (Law.pi μ).ex fun y => u S y ^ 2 := by
  induction U using Finset.induction_on generalizing u h with
  | empty =>
    obtain ⟨x⟩ := (Law.pi μ).nonempty
    obtain ⟨c, hc⟩ : ∃ c, ∀ y, u ∅ y = c := ⟨_, fun y => (hu ∅ Subset.rfl).dependsOn (y := x) (by simp)⟩
    suffices c ^ 2 * (Law.pi μ).ex h ≤ c ^ 2 * √γ by simpa [hc, Law.ex_const_mul, mul_comm √γ] using this
    rcases eq_or_ne c 0 with rfl | ne
    · simp
    have := small ∅ Subset.rfl ⟨x, hc x ▸ ne⟩ ∅ Subset.rfl x
    rw [condEx_empty] at this
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((Law.ex_sq_le _ _).trans this)) (sq_nonneg c)
  | insert i U hi ih =>
    -- Split the sum as `u₀ + u₁`, according to whether `S` contains `i`, and let `h'` be the norm of `h` along `i`.
    let u₀ y := ∑ S ∈ U.powerset, u S y
    let u₁ a y := ∑ S ∈ U.powerset, u (insert i S) (update y i a)
    let h' y := √((μ i).ex fun a => h (update y i a) ^ 2)
    have without {S : Finset ι} (hS : S ⊆ U) : S ⊆ insert i U := hS.trans (subset_insert i U)
    have norm {J : Finset ι} (hJ : J ⊆ U) (y) : condEx μ (fun y => h' y ^ 2) J y = condEx μ (fun y => h y ^ 2) J y := by
      have : (fun y => h' y ^ 2) = condEx μ (fun y => h y ^ 2) (univ.erase i) := funext fun y => by
        rw [condEx_erase]; exact Real.sq_sqrt (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
      rw [this, condEx_condEx, inter_eq_left.2 (subset_erase.2 ⟨subset_univ J, fun h => hi (hJ h)⟩)]
    have split (y a) : ∑ S ∈ (insert i U).powerset, u S (update y i a) = u₀ y + u₁ a y := by
      rw [sum_powerset_insert hi]
      exact congrArg (· + _) <| sum_congr rfl fun S hS => (hu S (without (mem_powerset.1 hS))).dependsOn fun j hj =>
        update_of_ne (ne_of_mem_of_not_mem (mem_powerset.1 hS hj) hi) _ _
    have mean (y) : ((μ i).ex fun a => u₁ a y) = 0 := (Law.ex_sum _ _ _).trans <| sum_eq_zero fun S hS =>
      (hu _ (insert_subset_insert i (mem_powerset.1 hS))).mean_zero i (mem_insert_self i S) y
    -- The induction hypothesis applies to `u₀` and `h'`, to `u₁` and `h'`, and to `u₁` and `h` with `i` fixed.
    have fixed (a S) (hS : S ⊆ U) := (hu _ (insert_subset_insert i hS)).fix (fun h => hi (hS h)) a
    have first := ih (h := h') (fun S hS => hu S (without hS)) fun S hS ne J hJ y =>
      (norm (hJ.trans hS) y).trans_le (small S (without hS) ne J hJ y)
    have second (a) := ih (h := h') (fixed a) fun S hS ⟨_, ne⟩ J hJ y =>
      (norm (hJ.trans hS) y).trans_le (small _ (insert_subset_insert i hS) ⟨_, ne⟩ J (hJ.trans (subset_insert i S)) y)
    have third (a) := ih (h := fun y => h (update y i a)) (fixed a) fun S hS ⟨_, ne⟩ J hJ y => by
      refine le_trans (le_of_eq ?_)
        (small _ (insert_subset_insert i hS) ⟨_, ne⟩ _ (insert_subset_insert i hJ) (update y i a))
      exact Law.ex_congr _ fun z => congrArg (h · ^ 2) <| funext fun j => by
        by_cases hj : j = i <;> simp [Finset.piecewise, hj]
    rw [Law.ex_pi_update μ i]
    simp only [split]
    refine (Law.ex_mono _ fun y => one_variable (μ i) (u₀ y) (mean y) fun a => h (update y i a)).trans ?_
    rw [Law.ex_add, Law.ex_comm, sum_powerset_insert hi, mul_add]
    refine add_le_add first ?_
    calc _ ≤ (μ i).ex fun a =>
            √γ * (3 * ∑ S ∈ U.powerset, 3 ^ #S * (Law.pi μ).ex fun y => u (insert i S) (update y i a) ^ 2) :=
          Law.ex_mono _ fun a => by rw [Law.ex_add, Law.ex_const_mul]; linarith [second a, third a]
      _ = _ := by
        simp only [Law.ex_const_mul, Law.ex_sum]
        rw [mul_sum]
        refine congrArg _ (sum_congr rfl fun S hS => ?_)
        rw [Law.ex_comm, ← Law.ex_pi_update μ i fun y => u (insert i S) y ^ 2,
          card_insert_of_notMem fun h => hi (mem_powerset.1 hS h), pow_succ', mul_assoc]

/-- **Lemma 10.2.** If `0 ≤ h ≤ 1` and fixing up to `k` variables leaves the mean at most `γ`, then the weight of `h`
on the degrees up to `k` is at most `3ᵏ √γ E h`. -/
theorem low_degree_weight_le {h : (ι → α) → ℝ} {k : ℕ} (h0 : ∀ y, 0 ≤ h y) (h1 : ∀ y, h y ≤ 1)
    (small : ∀ J, #J ≤ k → ∀ y, condEx μ h J y ≤ γ) :
    ∑ S : Finset ι with #S ≤ k, weight μ h S ≤ 3 ^ k * √γ * (Law.pi μ).ex h := by
  set W := ∑ S : Finset ι with #S ≤ k, weight μ h S with hW
  let u (S : Finset ι) (y : ι → α) := if #S ≤ k then component μ h S y else 0
  have inner : ((Law.pi μ).ex fun y => (∑ S, u S y) * h y) = W := by
    simp only [hW, sum_mul, Law.ex_sum, sum_filter]
    exact sum_congr rfl fun S _ => by by_cases hS : #S ≤ k <;> simp [u, hS, weight, sq, ex_component_mul μ h h]
  have square : ((Law.pi μ).ex fun y => (∑ S, u S y) ^ 2 * h y) ≤ √γ * (3 ^ k * W) := by
    have := ex_sq_mul_le (μ := μ) (γ := γ) (u := u) (h := h) univ
      (fun S _ => ⟨fun x y same => by simp only [u, component_congr μ h same], fun i hi y => by
        by_cases hS : #S ≤ k <;> simp [u, hS, ex_component_update μ h hi]⟩)
      fun S _ ⟨_, ne⟩ J hJ y => (Law.ex_mono _ fun _ => pow_le_of_le_one (h0 _) (h1 _) two_ne_zero).trans <|
        small J ((card_le_card hJ).trans (not_not.1 fun hS => ne (ite_eq_right hS))) y
    rw [powerset_univ] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg γ))
    rw [hW, mul_sum, sum_filter]
    refine sum_le_sum fun S _ => ?_
    by_cases hS : #S ≤ k
    · simp only [u, ite_eq_left hS]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) (weight_nonneg μ h S)
    · simp [u, hS]
  have mean := (Law.pi μ).ex_nonneg h h0
  have cauchy := (Law.pi μ).ex_mul_sq_le (fun y => (∑ S, u S y) * √(h y)) fun y => √(h y)
  simp only [mul_pow, mul_assoc, Real.mul_self_sqrt (h0 _), Real.sq_sqrt (h0 _), inner] at cauchy
  rcases le_or_gt W 0 with W0 | W0
  · exact W0.trans (by positivity)
  · exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right square mean]) W0

/-- Suppose that `g + h i` does not depend on variable `i`, and that Lemma 10.2 applies to each `h i`. Then the low
degrees of `g` are bounded by that lemma, and the high ones because each appears in more than `k` of the `h i`. -/
theorem variance_le_of_small_effects {g : (ι → α) → ℝ} {h : ι → (ι → α) → ℝ} {k : ℕ}
    (blind : ∀ i y a, g (update y i a) + h i (update y i a) = g y + h i y) (h0 : ∀ i y, 0 ≤ h i y)
    (h1 : ∀ i y, h i y ≤ 1) (small : ∀ i J, #J ≤ k → ∀ y, condEx μ (h i) J y ≤ γ) :
    (Law.pi μ).variance g ≤
      3 ^ k * √γ * ∑ i, (Law.pi μ).ex (h i) + (∑ i, (Law.pi μ).ex fun y => h i y ^ 2) / (k + 1) := by
  have same {i : ι} {S : Finset ι} (hi : i ∈ S) : weight μ (h i) S = weight μ g S := by
    have average : condEx μ (fun y => g y + h i y) (univ.erase i) = fun y => g y + h i y :=
      funext fun y => by simp only [condEx_erase, blind, Law.ex_const]
    refine Law.ex_congr _ fun y => ?_
    have := component_condEx μ (fun y => g y + h i y) S (univ.erase i) y
    rw [average, ite_eq_right fun sub => notMem_erase i univ (sub hi), component_add] at this
    rw [eq_neg_of_add_eq_zero_left this, neg_sq]
  have nonneg (S : Finset ι) : 0 ≤ ∑ i, weight μ (h i) S := sum_nonneg fun i _ => weight_nonneg μ _ S
  have k0 : (0 : ℝ) < k + 1 := by positivity
  calc _ ≤ ∑ S : Finset ι, ((if #S ≤ k then ∑ i, weight μ (h i) S else 0) + (∑ i, weight μ (h i) S) / (k + 1)) := by
        rw [EfronStein.variance_eq]
        refine (sum_le_sum fun S hS => ?_).trans <| sum_le_sum_of_subset_of_nonneg (erase_subset ∅ univ) fun S _ _ =>
          add_nonneg (ite_nonneg (nonneg S) le_rfl) (div_nonneg (nonneg S) k0.le)
        have counted : #S * weight μ g S ≤ ∑ i, weight μ (h i) S := by
          rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun i hi => same hi]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => weight_nonneg μ _ S
        split_ifs with low
        · have one : (1 : ℝ) ≤ #S := Nat.one_le_cast.2 (card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hS)))
          linarith [le_mul_of_one_le_left (weight_nonneg μ g S) one, div_nonneg (nonneg S) k0.le]
        · have high : (k + 1 : ℝ) ≤ #S := by exact_mod_cast not_le.1 low
          rw [zero_add, le_div_iff₀ k0]
          linarith [mul_le_mul_of_nonneg_right high (weight_nonneg μ g S)]
    _ = ∑ i, ∑ S : Finset ι with #S ≤ k, weight μ (h i) S + (∑ i, ∑ S, weight μ (h i) S) / (k + 1) := by
        rw [sum_add_distrib, ← sum_filter, ← sum_div, sum_comm, sum_comm (s := (univ : Finset (Finset ι)))]
    _ ≤ _ := by
        simp only [parseval, mul_sum]
        exact add_le_add (sum_le_sum fun i _ => low_degree_weight_le (h0 i) (h1 i) (small i)) le_rfl

end CoinFlipping
