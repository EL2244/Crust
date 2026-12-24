import DeterminantPCP.Verifier.Uniform
import DeterminantPCP.Verifier.Rejection
import DeterminantPCP.Directions.Evading
import DeterminantPCP.Tests.LowDegree
import DeterminantPCP.Tests.Linearity

/-!
# Decoding a proof that seldom fails

Steps 1 and 2 of Section 8.3. Suppose that `f` fails each test with probability at most `2⁻⁴⁹`. Then it is close to the
honest proof for some functions `A` and `G`, and these have degree at most 9 along nearly all the directions. In each
step the tests of form give a first guess, and the low-degree test repairs it.
-/

noncomputable section

namespace DeterminantPCP.Verifier

/-- The triangle inequality for the distance between functions. -/
theorem pr_ne_le {Ω Y : Type} (μ : Law Ω) (f g h : Ω → Y) :
    μ.pr (fun x => f x ≠ h x) ≤ μ.pr (fun x => f x ≠ g x) + μ.pr fun x => g x ≠ h x :=
  μ.pr_le_add fun x => by grind

variable {F V ρ : Type} [Field F] [Fintype F]

/-- The low-degree test (Lemma 7.2) with `d = 9` and `r = 2⁻²⁰`. -/
theorem repair {X Y : Type} [AddCommGroup X] [Module F X] [Finite X] [AddCommGroup Y] [Module F Y] {K : Law X}
    (large : 2 ^ 21 ≤ Fintype.card F) (evading : Evading F K (1 / 2 ^ 20)) (f : X → Y)
    (passes : rejection F K 9 f ≤ 1 / 2 ^ 40) :
    ∃ g, (unif X).pr (fun x => f x ≠ g x) ≤ 1 / 2 ^ 18 ∧ 7 / 8 ≤ K.pr (DegreeAlong F g 9) := by
  have := Fintype.ofFinite X
  have large : (2 : ℝ) ^ 21 ≤ Fintype.card F := by exact_mod_cast large
  obtain ⟨g, close, low⟩ := lowDegreeTest F X Y K 9 (1 / 2 ^ 20) f
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by norm_num) evading (passes.trans (by norm_num))
  exact ⟨g, close.trans (by norm_num), le_trans (by norm_num) low⟩

variable [AddCommGroup V] [Finite V] [Fintype ρ] (f : Place F V ρ → Fin 4 → F)

/-- If the consistency tests seldom fail, the first three coordinates are nearly one function of the three blocks. -/
theorem exists_common_function : ∃ A : V → F, ∀ b : Fin 3,
    (unif (Place F V ρ)).pr (fun x => f x b.castSucc ≠ A (x.1 b)) ≤
      violation (consistency b) f + violation (consistency 0) f := by
  -- Among the places with first block `m`, take one whose value is at least as popular as the average.
  choose y hy using fun m : V => (unif (Place F V ρ)).exists_le_ex fun y =>
    (unif (Place F V ρ)).pr fun x => f (withFirst y m) 0 ≠ f (withFirst x m) 0
  let A (m : V) := f (withFirst (y m) m) 0
  have first : (unif (Place F V ρ)).pr (fun x => f x 0 ≠ A (x.1 0)) ≤ violation (consistency 0) f := by
    rw [violation_consistency, pr_unif_prod (Ξ := Place F V ρ), ← ex_withFirst]
    exact (ex_withFirst _).ge.trans (Law.ex_mono _ fun m => (Law.pr_congr _ fun _ => ne_comm).trans_le (hy m))
  refine ⟨A, fun b => ?_⟩
  rw [← pr_unif_comp (law_withFirst b)] at first
  rw [violation_consistency f b, ← pr_unif_fst (Ξ := Place F V ρ)]
  exact (pr_ne_le _ _ (fun p : Place F V ρ × Place F V ρ => f (withFirst p.2 (p.1.1 b)) 0) _).trans
    (add_le_add le_rfl first)

/-- If the linearity tests seldom fail, the last coordinate is nearly a Hadamard encoding. -/
theorem exists_encoded_function : ∃ G : (Fin 3 → V) → ρ → F,
    (unif (Place F V ρ)).pr (fun x => f x 3 ≠ x.2 ⬝ᵥ G x.1) ≤ 20 * (violation additivity f + violation homogeneity f) := by
  classical
  choose ψ hψ using fun M => linearityTest fun v : ρ → F => f (M, v) 3
  choose G hG using fun M => (dotProductEquiv F ρ).surjective (ψ M)
  refine ⟨G, ?_⟩
  rw [violation_additivity, violation_homogeneity, ← Law.ex_add, ← Law.ex_const_mul, pr_unif_prod]
  exact Law.ex_mono _ fun M => by simpa only [← hG, dotProductEquiv_apply_apply, dotProduct_comm (G M)] using hψ M

variable [Module F V] {H : Law V} (large : 2 ^ 21 ≤ Fintype.card F) (evading : Evading F H (1 / 2 ^ 20))
include large evading

/-- **Step 1: the function `A`.** -/
theorem decode_witness (consistent : ∀ b, violation (consistency b) f ≤ 1 / 2 ^ 49)
    (low : violation (degree H 0) f ≤ 1 / 2 ^ 49) :
    ∃ A : V → F, (∀ b : Fin 3, (unif (Place F V ρ)).pr (fun x => f x b.castSucc ≠ A (x.1 b)) ≤ 1 / 2 ^ 17) ∧
      7 / 8 ≤ H.pr (DegreeAlong F A 9) := by
  obtain ⟨A, close⟩ := exists_common_function f
  have passes : rejection F H 9 A ≤ 1 / 2 ^ 40 := by
    let first : Place F V ρ →ₗ[F] V := LinearMap.proj 0 ∘ₗ LinearMap.fst F (Fin 3 → V) (ρ → F)
    have blocks : (testDirections H).map first = H := Law.pi_map_apply (fun _ : Fin 3 => H) 0
    have near : (unif (Place F V ρ)).pr (fun x => f x 0 ≠ A (first x)) ≤ _ := close 0
    have compare := rejection_le_of_close (F := F) (testDirections H) 9 (f · 0) fun x => A (first x)
    rw [rejection_comp _ 9 first (law_block 0), blocks, ← violation_degree, Nat.cast_ofNat] at compare
    linarith [consistent 0]
  obtain ⟨A', repaired, degree⟩ := repair large evading A passes
  refine ⟨A', fun b => (pr_ne_le _ _ (fun x : Place F V ρ => A (x.1 b)) _).trans ?_, degree⟩
  rw [← pr_unif_comp (law_block (F := F) (V := V) (ρ := ρ) b)] at repaired
  linarith [close b, consistent b, consistent 0]

/-- **Step 2: the function `G`.** -/
theorem decode_certificate (additive : violation additivity f ≤ 1 / 2 ^ 49)
    (homogeneous : violation homogeneity f ≤ 1 / 2 ^ 49) (low : violation (degree H 3) f ≤ 1 / 2 ^ 49) :
    ∃ G : (Fin 3 → V) → ρ → F, (unif (Place F V ρ)).pr (fun x => f x 3 ≠ x.2 ⬝ᵥ G x.1) ≤ 1 / 2 ^ 17 ∧
      7 / 8 ≤ (H.iid (Fin 3)).pr (DegreeAlong F G 9) := by
  obtain ⟨G, close⟩ := exists_encoded_function f
  have passes : rejection F (H.iid (Fin 3)) 9 G ≤ 1 / 2 ^ 40 := by
    have compare := rejection_le_of_close (F := F) (testDirections H) 9 (f · 3) fun x => x.2 ⬝ᵥ G x.1
    rw [← violation_degree, testDirections, rejection_dotProduct, Nat.cast_ofNat] at compare
    have small : (1 : ℝ) / Fintype.card F ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast le_trans (by norm_num) large)
    have loss := mul_le_mul_of_nonneg_right small (show 0 ≤ rejection F (H.iid (Fin 3)) 9 G from Law.pr_nonneg _ _)
    linarith
  obtain ⟨G', repaired, degree⟩ := repair large (evading.iid (Fin 3)) G passes
  refine ⟨G', (pr_ne_le _ _ (fun x : Place F V ρ => x.2 ⬝ᵥ G x.1) _).trans ?_, degree⟩
  rw [← pr_unif_fst (Ξ := ρ → F)] at repaired
  have encoded : (unif (Place F V ρ)).pr (fun x => x.2 ⬝ᵥ G x.1 ≠ x.2 ⬝ᵥ G' x.1) ≤ 1 / 2 ^ 18 :=
    (Law.pr_mono _ fun x ne same => ne (congrArg _ same)).trans repaired
  linarith

end DeterminantPCP.Verifier
