import RowLevels.TopLevelExistence
/-! Completeness of the last stage. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma cube_ok {V : Type} [AddCommGroup V] [Module F V] (n : ℕ) (w : Dual F ((Fin n → Bool) → V)) {v : F}
    (f : (Fin n → Bool) → V) (h : w f = v) :
    (cubeRounds n (fun b => w ∘ₗ LinearMap.single F _ b) v).Complete fun o => o.2.1 (∑ b, eqw o.1 b • f b) = o.2.2 := by
  have := cube_complete n (fun b => w ∘ₗ LinearMap.single F _ b) f
  simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, univ_sum_single] at this
  exact h ▸ this

theorem last_stage_complete (L : Last B F) (h2 : 2 ≤ L.c) (Dom₀ : Finset B) (As m : ℕ) (ε₁ εζ εγ εq : ℝ≥0)
    {Q : Type} [Fintype Q] {t : ℕ} (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ Dom₀)
    (f : L.W × (Fin L.ν → Bool) → B[X]) (hf : ∀ j, (f j).degree < L.H) (cl : Proto (Prop × Dual F (L.Words → F) × F))
    (hcl : cl.Complete fun c => c.1 ∧
      c.2.1 (L.words (∑ r, Pi.single (L.idx r) fun u => PolyMultLevels.fold L.θ fun a => f ((r, a), u))) = c.2.2) :
    (L.stage Dom₀ As m ε₁ εζ εγ εq pts cl).Complete fun o => o.1 := by
  choose g g1 g2 using last_complete L h2 f hf
  refine ⟨(⟨Dom₀, Subset.rfl⟩, _), fun s => ⟨_, (Proto.complete_bind _ _).2 (hcl.mono fun c hc =>
    (Proto.complete_bind _ _).2 ((cube_ok _ (c.2.1 ∘ₗ L.words) _ hc.2).mono fun o ho =>
    (Proto.complete_bind _ _).2 ((cube_ok _ o.2.1 _ ho).mono fun o' ho' =>
      ⟨⟨∑ u, eqw o'.1 u • ∑ r, eqw o.1 (L.idx r) • PolyMultLevels.fold L.θ fun a => f ((r, a), u),
        Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ =>
          Submodule.smul_mem _ _ (mem_degreeLT.2 (fold_deg _ fun a => hf _)))⟩, fun ζ => ⟨_, fun γ =>
        ⟨⟨g s (fun r => eqw o.1 (L.idx r)) ζ γ, mem_degreeLT.2 (g1 ..)⟩, fun q =>
          ⟨hc.1, Eq.trans (congrArg _ ?_) ho', ?_, fun i => mem_filter.2 ⟨hp q i, g2 s _ ζ γ _⟩⟩⟩⟩⟩)))⟩⟩
  · refine sum_congr rfl fun u _ => congrArg _ (Eq.symm ?_)
    simp only [Finset.sum_apply, smul_sum, Pi.smul_apply]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => by
      rw [sum_eq_single (L.idx r) (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
  · simp only [eval_finsetSum, eval_smul, smul_eq_mul, fold_eval]
end BlockRowFolds.BlockRowProofs
