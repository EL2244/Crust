import GowersFour.Background.Entropy
/-!
# How well a linear map fits

A linear map `N` fits `g` if `g - N` is constant on a fraction `p ^ (-r)` of the space, and we call the least such `r`
the misfit. It is what the entropy calculations of Section 6 deliver, and it is all that the rest of that section needs.
-/

noncomputable section

open BigOperators Law Module Real

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G X W Ω β : Type} [AddCommGroup G] [Fintype G] [AddCommGroup W] [Finite W] {A : Set G}

/-- The value that `g` takes most often on `A`. -/
def mode (A : Set G) (g : G → W) : W := (Finite.exists_max fun c => Pr[a, a ∈ A ∧ g a = c]).choose

theorem pr_le_pr_mode (A : Set G) (g : G → W) (c : W) : Pr[a, a ∈ A ∧ g a = c] ≤ Pr[a, a ∈ A ∧ g a = mode A g] :=
  (Finite.exists_max fun c => Pr[a, a ∈ A ∧ g a = c]).choose_spec c

/-- The largest subset of `A` on which `g` is constant has density `p ^ (-misfit p A g)`. -/
def misfit (p : ℕ) (A : Set G) (g : G → W) : ℝ := -logb p Pr[a, a ∈ A ∧ g a = mode A g]

theorem pr_mode (hA : A.Nonempty) (g : G → W) : Pr[a, a ∈ A ∧ g a = mode A g] = (p : ℝ) ^ (-misfit p A g) := by
  obtain ⟨a, ha⟩ := hA
  rw [misfit, neg_neg, rpow_logb prime_pos one_lt_prime.ne']
  exact lt_of_lt_of_le (pr_unif_pos ⟨a, ha, rfl⟩) (pr_le_pr_mode A g (g a))

theorem large_pr_mode (hA : A.Nonempty) (g : G → W) : Large p (misfit p A g) Pr[a, a ∈ A ∧ g a = mode A g] :=
  (pr_mode hA g).ge

theorem misfit_nonneg (A : Set G) (g : G → W) : 0 ≤ misfit p A g :=
  neg_nonneg.2 (logb_nonpos one_lt_prime (pr_nonneg _ _) (pr_le_one _ _))

variable [Module (ZMod p) G]

/-- A map that sends a point of almost full entropy to one of small entropy is constant on a large set. -/
theorem misfit_le_entropy (μ : Law Ω) (a : Ω → G) (g : G → W) (mem : ∀ w ∈ μ.support, a w ∈ A) :
    misfit p A g * logb 2 p ≤ finrank (ZMod p) G * logb 2 p - (μ.map a).entropy + (μ.map fun w => g (a w)).entropy := by
  classical
  have small (w) (hw : w ∈ μ.support) :
      logb 2 (Finset.card {x | x ∈ A ∧ g x = g (a w)}) ≤ (-misfit p A g + finrank (ZMod p) G) * logb 2 p := by
    rw [← logb_prime_rpow, rpow_add prime_pos, ← pr_mode ⟨_, mem w hw⟩, ← card_eq_rpow, Nat.card_eq_fintype_card]
    refine logb_two_le_logb_two (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a w, by simpa using mem w hw⟩)) ?_
    rw [← div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), ← pr_unif]
    exact pr_le_pr_mode A g _
  have := (μ.condEntropy_le_ex_logb_card a (fun w => g (a w)) (fun c => {x | x ∈ A ∧ g x = c})
    (by simpa using mem)).trans (μ.ex_le_const_support small)
  linarith [μ.entropy_sub_entropy_le_condEntropy a fun w => g (a w)]

theorem ex_misfit_le (μ : Law Ω) (a : Ω → G) (Z : Ω → β) (g : β → G → W) (mem : ∀ w ∈ μ.support, a w ∈ A) :
    (μ.ex fun w => misfit p A (g (Z w))) * logb 2 p ≤
      finrank (ZMod p) G * logb 2 p - μ.condEntropy a Z + μ.condEntropy (fun w => g (Z w) (a w)) Z := by
  have each := (μ.map Z).ex_mono fun z =>
    misfit_le_entropy (p := p) (μ.cond (Z · = z)) a (g z) fun w hw => mem w (support_cond_subset _ _ hw)
  rw [ex_mul_const, ex_add, ex_sub, ex_const, ← condEntropy_eq_ex] at each
  rwa [condEntropy_eq_ex_given μ (fun z w => g z (a w)) Z]

variable [Module (ZMod p) W]

theorem rank_le_misfit (M : G →ₗ[ZMod p] W) : rank M ≤ misfit p Set.univ M := by
  have large := large_pr_mode (p := p) Set.univ_nonempty M
  obtain ⟨a, -, ha⟩ := exists_of_pr_pos _ large.pos
  rw [← pr_unif_comp (law_add_right a), ← ha] at large
  rw [← large_rpow_iff (p := p), ← pr_apply_eq_zero]
  exact large.trans (pr_mono _ fun x h => by simpa using h.2)

/-- An error of rank `r` thins out the fit by a factor of at most `p ^ r`. -/
theorem misfit_add_le (hA : A.Nonempty) (g : G → W) (M : G →ₗ[ZMod p] W) :
    misfit p A (fun a => g a + M a) ≤ misfit p A g + rank M := by
  have := Fintype.ofFinite (LinearMap.range M)
  have union := (unif G).pr_exists_le_card_mul_const fun v : LinearMap.range M =>
    pr_le_pr_mode A (fun a => g a + M a) (mode A g + v)
  rw [← Nat.card_eq_fintype_card, card_subspace, pr_mode (p := p) hA, ← rpow_add prime_pos] at union
  have := (large_pr_mode (p := p) hA g).trans (le_trans
    (pr_mono _ fun a h => ⟨⟨M a, a, rfl⟩, h.1, congrArg (· + M a) h.2⟩) union)
  rw [Large, rpow_le_rpow_left_iff one_lt_prime, ← rank] at this
  linarith

/-- **From vectors back to matrices** (Lemma 6.2). If for a typical `y` in a large subspace many of the vectors `ψ a y`
agree, then many of the matrices `ψ a` are close to one another. We count the triples with `ψ a y = ψ a' y` in two
ways. -/
theorem exists_near_constant [AddCommGroup X] [Module (ZMod p) X] [Fintype X] (hA : A.Nonempty) (ψ : G → X →ₗ[ZMod p] W)
    (V : Submodule (ZMod p) X) {t : ℝ} (h : codim V + 2 * ((uniformOn V).ex fun y => misfit p A (ψ · y)) ≤ t) :
    ∃ M, Large p (t + 1) Pr[a, a ∈ A ∧ rank (ψ a - M) ≤ t + 1] := by
  let agree (y : X) := 𝔼 a', Pr[a, a ∈ A ∧ (ψ a - ψ a') y = 0]
  have nonneg (y) : 0 ≤ agree y := Finset.expect_nonneg fun _ _ => pr_nonneg _ _
  have pairs (y : X) : Large p (2 * misfit p A (ψ · y)) (agree y) := by
    have one := large_pr_mode (p := p) hA (ψ · y)
    simp only [two_mul, agree, ← ex_unif_eq_expect]
    refine (one.mul one).trans ((pr_prod_and _ _ _ _).ge.trans (ex_mono (unif G) fun a' => (unif G).pr_mono fun a h => ?_))
    exact ⟨h.2.1, sub_eq_zero.2 (h.2.2.trans h.1.2.symm)⟩
  have triples : Large p t (𝔼 y, agree y) := by
    have := (large_rpow_iff.2 (le_refl (codim V))).mul (large_mean (uniformOn V) pairs)
    rw [ex_const_mul, mean_subspace] at this
    exact (this.mono h).trans (Finset.expect_le_expect fun y _ => by split_ifs; exacts [le_rfl, nonneg y])
  rw [show 𝔼 y, agree y = 𝔼 a', 𝔼 a, Pr[y, a ∈ A ∧ (ψ a - ψ a') y = 0] from
    (Finset.expect_comm _ _ _).trans (Finset.expect_congr rfl fun _ _ => mean_pr_comm _)] at triples
  obtain ⟨a', large⟩ := triples.exists
  refine ⟨ψ a', (large.popular fun _ => pr_le_one _ _).trans (pr_mono _ fun a often => ?_)⟩
  rw [← large_rpow_iff (p := p), ← pr_apply_eq_zero]
  exact ⟨(exists_of_pr_pos _ often.pos).choose_spec.1, often.trans (pr_mono _ fun _ => And.right)⟩

end GowersFour
