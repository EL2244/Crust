import ProjectedQuotients.MainTheorem
/-! Small facts. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le IsGenerator)

lemma Pr_good {Ω : Type} [Fintype Ω] (good E : Ω → Prop) :
    Pr (fun o => good o ∧ E o) ≤ Pr (fun o : {o // good o} => E o.1) := by
  rcases isEmpty_or_nonempty {o // good o} with h0 | h0
  · rw [Pr_false fun o h => h0.elim ⟨o, h.1⟩]; exact PolyMultLevels.Pr_nonneg _
  unfold Pr
  have h : #{o | good o ∧ E o} = #{o : {o // good o} | E o.1} :=
    (card_bij (fun o _ => o.1) (fun o h => by simpa using ⟨o.2, by simpa using h⟩) (fun _ _ _ _ => Subtype.ext)
      fun o h => ⟨⟨o, (mem_filter.1 h).2.1⟩, by simpa using (mem_filter.1 h).2.2, rfl⟩).symm
  refine div_le_div₀ (by positivity) (le_of_eq ?_) (by exact_mod_cast Fintype.card_pos) ?_
  · norm_cast; convert h
  · exact_mod_cast Fintype.card_subtype_le _

lemma Pr_good' {Ω : Type} [Fintype Ω] (good E : Ω → Prop) {a : ℝ} (h : Pr (fun o : {o // good o} => E o.1) ≤ a) :
    Pr E ≤ a + Pr fun o => ¬ good o :=
  (Pr_mono fun o h => (em (good o)).imp_left fun g => ⟨g, h⟩).trans
    ((Pr_or_le _ _).trans (add_le_add ((Pr_good good _).trans h) le_rfl))

variable {B W ι Ω : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω] {d s As r r₀ c' : ℕ}
  {x : ι → B} {U : ι → W → B} {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
  [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}

theorem Names.of_good (good : Ω → Prop) {O : Finset W} {a b : ℝ}
    (h : Names (R := fun o : {o // good o} => R o.1) d x U (fun o => ψ o.1) s As r r₀ c' O a b) :
    Names d x U ψ s As r r₀ c' O (a + Pr fun o => ¬ good o) b := by
  unfold Names NamesFit at *
  exact Pr_good' good _ h

omit [Fintype B] in
/-- honest rows and true claims pass for every `γ` -/
theorem honest {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
    (hM : Gap B M 2) {O : Finset W} {ψ : W → M} {f : W → B[X]} (hf : ∀ i, (f i).degree < (d + 1 : ℕ))
    (hO : ∀ i ∈ O, (f i).degree < d) (γ : M × (O → B) →ₗ[B] Fin s → B) :
    ∃ g, ∀ p, Agrees d x (fun p i => (f i).eval (x p)) O ψ (∑ i, f i • ψ i) γ g p := by
  have key : ∀ (l : M →ₗ[B] B) (m : M) (n : ℕ) (f : B[X]), f.degree < (n + 1 : ℕ) →
      ∃ g : degreeLT B n, ∀ a : B, g.1.eval a = l (inv (C a - X) ((C (f.eval a) - f) • m)) := by
    intro l m n
    induction n with
    | zero =>
      intro f hf
      refine ⟨0, fun a => ?_⟩
      rw [eq_C_of_degree_le_zero (p := f) (Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using hf))]
      simp
    | succ n ih =>
      intro f hf
      have h1 : f.divX.degree < (n + 1 : ℕ) := by
        rw [degree_lt_iff_coeff_zero] at hf ⊢
        exact fun m hm => by rw [coeff_divX]; exact hf _ (by omega)
      obtain ⟨g, hg⟩ := ih f.divX h1
      refine ⟨⟨X * g.1 + C (l (f.divX • m)), mem_degreeLT.2 (PolyMultLevels.deg_add_lt (PolyMultLevels.deg_mul_lt natDegree_X_le
        (mem_degreeLT.1 g.2) le_rfl) (degree_C_le.trans_lt (by exact_mod_cast n.succ_pos)))⟩, fun a => ?_⟩
      have e : C (f.eval a) - f = C a * (C (f.divX.eval a) - f.divX) + (C a - X) * f.divX := by
        conv_lhs => rw [← X_mul_divX_add f]
        simp only [eval_add, eval_mul, eval_X, eval_C, map_add, map_mul]
        ring
      have e2 : ∀ y : M, (C a : B[X]) • y = a • y := fun y => algebraMap_smul B[X] a y
      rw [e, add_smul, mul_smul, mul_smul, map_add, inv_smul (hM.lin' a), LinearMap.map_smul, e2, map_add,
        LinearMap.map_smul, ← hg]
      simp
  choose g hg using fun a i => key (LinearMap.proj a ∘ₗ γ ∘ₗ LinearMap.inl B M (O → B)) (ψ i) d (f i) (hf i)
  refine ⟨fun a => ∑ i, g a i + ∑ i : O, γ (0, Pi.single i 1) a • ⟨f i, mem_degreeLT.2 (hO i i.2)⟩, fun p a => ?_⟩
  have e : word x (fun p i => (f i).eval (x p)) O ψ (∑ i, f i • ψ i) p =
      ∑ i, (inv (C (x p) - X) ((C ((f i).eval (x p)) - f i) • ψ i), 0) +
        ∑ i : O, (f i).eval (x p) • (0, Pi.single i 1) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [word, quo, defect_apply, one_smul, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
        sum_const_zero, add_zero, ← map_sum, sub_smul, sum_sub_distrib]
    · simp [word, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e, map_add, map_sum, map_sum]
  simp only [LinearMap.map_smul]
  simp [eval_finsetSum, hg, mul_comm]
end ProjQuotientTest
