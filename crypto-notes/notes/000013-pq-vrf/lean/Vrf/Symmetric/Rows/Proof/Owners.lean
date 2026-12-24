import Vrf.Symmetric.Rows.Statement.Owners
import Vrf.Symmetric.Rows.Proof.Primitive
import Vrf.Symmetric.Rows.Proof.UpTo
/-! # The named owner and the game of two openings -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vrf.Core.Proof Vole Qrom
open Common hiding beside right
theorem owners : Owners := fun G Z Y W O P Out RG V T ℓ R offset wit rel Γ E E' μ t hE => by
  let F := R.frame V offset wit
  have one {α : Type} (p : Prog _ _ α) (f : α → List (F.core Γ).Claim) (f' : α → List R.PK) (h : ∀ a, ∀ c ∈ f a, c.1 ∈ f' a) :
      F.ambiguous Γ (beside E E') (fun _ => aside (fun _ : (R.PK × R.In) × R.Val => μ) (f <$> computing t p ())) ≤
        twoKeys (.pure ()) (fun _ => t) R.read (fun _ => R.opens) (beside E (beside E' (.random fun _ => μ))) (f' <$> p) := by
    rw [Frame.ambiguous, Normal.aside_bind, ← Normal.beside_pr, Via.assoc.pr, twoKeys_eq, via_bind, via_map, computing, via_via,
      show (fun c => _) = filled t from funext fun | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => rfl]
    refine hE.pr_le fun g => ?_
    simp only [Math.fixed_seq, Math.fixed_sample, PMF.pure_bind, via_map, Math.fixed_map, ← mean_ind_true, mean_bind, mean_map]
    refine mean_mono _ fun a _ => ?_
    have n (l) : NoDraw (anyOf l fun c : (F.core Γ).Claim => F.twice c.1) := noDraw_anyOf (fun _ => noDraw_map _ (noDraw_left (R.plain.1 _))) _
    have e (l) : fixed g ((left (anyOf l fun c : (F.core Γ).Claim => F.twice c.1)).via Via.assocMap) =
        fixed (fun | .inl x => g (.inl x) | .inr z => g (.inr (.inl z))) (anyOf l fun c : (F.core Γ).Claim => F.twice c.1) := by
      rw [left, via_via]
      generalize (anyOf l fun c : (F.core Γ).Claim => F.twice c.1) = q
      induction q with
      | ret => rfl
      | draw d k ih => exact congrArg _ (funext ih)
      | ask x k ih => cases x <;> exact ih _
    rw [mean_ind_true, mean_ind_true, e, fixed_true _ (n _), fixed_true _ (noDraw_anyOf (fun _ => noDraw_map _ (noDraw_left (R.plain.1 _))) _),
      val_anyOf, val_anyOf]
    refine ind_mono fun ⟨c, m, o⟩ => ⟨c.1, h a c m, ?_⟩
    rw [Frame.twice, val_map, val_left] at o; rw [val_map, val_left]
    obtain ⟨k, k', ne, o⟩ := o
    exact ⟨k, k', fun e => ne (e ▸ rfl), o⟩
  refine ⟨fun p => le_of_eq_of_le ?_ (one p id _ fun _ _ => List.mem_map_of_mem), fun p => le_of_eq_of_le ?_
    (one p (fun c => [c.1, (c.1.1, c.1.2.1, c.2)]) _ fun a c m => ?_)⟩
  · simp only [Frame.ambiguous, Normal.holding_run]; rfl
  · have e : (F.scheme Γ Out).toVerifier.pair.run (computing t p) () = (fun c => [c.1, (c.1.1, c.1.2.1, c.2)]) <$> computing t p () := by
      change (computing t p ()).serve (fun x s => (·, s) <$> call x) () >>= (fun r => pure _) = _
      rw [serve_still (fun x => call x), via_self, bind_map_left]; rfl
    simp only [Frame.ambiguous, Normal.holding_run, id_map]
    rw [e]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl <;> rfl
end Vrf.Symmetric.Rows
