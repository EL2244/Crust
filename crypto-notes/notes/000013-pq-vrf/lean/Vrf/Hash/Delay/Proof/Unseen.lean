import Vrf.Hash.Delay.Proof.Base
/-! # Unknown values are independent of the ideal game -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum.Textbook Function
open scoped ENNReal
variable {X ι κ Y α : Type} [Fintype ι] [Fintype Y] [Nonempty Y] (F : Family X ι κ Y)

theorem unseen_from (reads : ∀ n v v', (∀ j ∈ F.ins n, v j = v' j) → F.point n v = F.point n v') {γ : ℝ≥0∞}
    {φ : Family.End ι Y α → ℝ≥0∞} (h : ∀ a S w, mean (unif (ι → Y)) (fun u => φ (a, S, mix (F.Known S) w u)) ≤ γ)
    (p : Program (Call X ι κ) Y α) (S T w) : mean (unif (ι → Y)) (fun u => mean (lazy (fun _ => unif Y)
      (p.serve (F.delayed (mix (F.Known S) w u)) S) T) fun r => φ (r.1, r.2, mix (F.Known S) w u)) ≤ γ := by
  induction p generalizing S T w with
  | ret a => simpa only [Prog.serve, lazy_ret, mean_pure] using h a S w
  | draw p k ih =>
    simp only [Prog.serve, lazy_draw, mean_bind]
    rw [mean_comm]; exact mean_le _ fun b _ => ih b S T w
  | ask c k ih =>
    have still (t : Program (X ⊕ κ) Y Y) (e : ∀ u, F.delayed (mix (F.Known S) w u) c S = (·, S) <$> t) :
        mean (unif (ι → Y)) (fun u => mean (lazy (fun _ => unif Y) ((Prog.ask c k).serve (F.delayed (mix (F.Known S) w u)) S) T)
          fun r => φ (r.1, r.2, mix (F.Known S) w u)) ≤ γ := by
      simp only [Prog.serve, e, Law.map_bind]
      simp only [← bind_eq, lazy_bind, mean_bind]
      rw [mean_comm]; exact mean_le _ fun b _ => ih b.1 S b.2 w
    cases c with
    | ask x =>
      exact still (F.read w S x) fun u => congrArg (fun t => (·, S) <$> t) (F.read_congr reads (w := mix (F.Known S) w u) (w' := w) (fun _ => .rfl) (fun _ => mix_on) x)
    | tip t => exact still _ fun _ => rfl
    | «show» i =>
      rw [← mean_mix (F.Known (insert i S))]
      refine mean_le _ fun u' _ => ?_
      have sub (j) (a : F.Known S j) : F.Known (insert i S) j := a.mono fun _ b => .shown (.inr b)
      simp only [← mix_mix sub]
      refine le_trans (le_of_eq (mean_congr _ fun u _ => ?_)) (ih (mix (F.Known S) w u' i) (insert i S) T (mix (F.Known S) w u'))
      rw [← mix_on (K := F.Known (insert i S)) (w := mix (F.Known S) w u') (u := u) (.shown (.inl rfl))]; rfl
theorem mean_ideal (p : Program (Call X ι κ) Y α) (φ : Family.End ι Y α → ℝ≥0∞) : mean (F.ideal p) φ =
    mean (unif (ι → Y)) fun w => mean (lazy (fun _ => unif Y) (p.serve (F.delayed w) ∅) fun _ => none) fun r => φ (r.1, r.2, w) := by
  show mean ((unif (ι → Y)).bind fun w => lazy _ (_ <$> _) _) φ = _
  simp only [mean_bind, lazy_map, mean_map]
theorem unseen : Unseen := fun _ _ _ _ _ _ _ F _ _ ok _ p E γ h => by
  have ⟨a, _⟩ := (F.ideal p).support_nonempty
  refine pr_le_of_mean (ENNReal.toReal_nonneg.trans (h a.1 ∅ a.2.2)) ?_
  rw [mean_ideal, ← mean_mix (F.Known ∅)]
  exact mean_le _ fun w _ => unseen_from F ok.reads (φ := fun r => Common.ind (E r)) (fun a S w => mean_le_of_pr (h a S w)) p ∅ _ w
end Vrf.Hash.Delay
