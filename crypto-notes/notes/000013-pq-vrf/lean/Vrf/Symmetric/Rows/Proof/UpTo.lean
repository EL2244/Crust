import Vrf.Symmetric.Rows.Statement.UpTo
import Vrf.Symmetric.AnyKey.Proof.Frames
/-! # From values to outputs, for each owner -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort
open Common hiding beside right
open Quantum (Tabled)
variable {Q Z : Type} {R : Q → Type} {V : Z → Type} {S : Verifier Q R} {E : Env Q R} {T : S.Truth} {b : Effort → ℕ → ℝ}
  {J : List S.Claim → Prog Q R Prop}

theorem aside_le (H : ∀ (e : Effort) m A, e.Fits all (A ()) → Short m A → S.wrong E T A ≤ b e m + E.Pr (A () >>= J))
    (ν : (z : Z) → PMF (V z)) {e : Effort} {m} {p p' : Prog _ (Two R V) (List S.Claim)} (u : e.Fits all p') (s : p.Same p')
    (l : Leaves (·.length ≤ m) p) : S.wrong E T (fun _ => Common.aside ν p) ≤ b e m + E.Pr (Common.aside ν p >>= J) := by
  let cut (l : List S.Claim) := l.take m
  have : p.Same (cut <$> p') := by
    exact (Prog.Same.of_eq ((id_map p).symm.trans (Nizk.map_congr_leaves l (f := id) fun a h => (List.take_of_length_le h).symm))).trans (s.map _)
  rw [Verifier.wrong, Normal.aside_bind, Normal.aside_bind, ← Normal.beside_pr, ← Normal.beside_pr, (this.left _).pr, (this.left _).pr, add_comm]
  have back {α} (g) (f : List S.Claim → Prog Q R α) : ((cut <$> p') >>= fun l => left (f l)).via (down call g) = (cut <$> p').via (down call g) >>= f := by
    rw [via_bind]; exact congrArg _ (funext fun l => by rw [← via_down, via_self, left_down])
  refine Via.refl.le_add (Quantum.Lifting.tabled_random _ _) fun g => ?_
  rw [back, back, add_comm]
  exact H e m (fun _ => (cut <$> p').via (down call g)) (fits_of_has (((has_of_fits u).map _).via fun _ => reads_down (reads_call rfl le_rfl) g))
    (Nizk.leaves_via (A := fun l : List S.Claim => l.length ≤ m) (Hop.leaves_map _ fun _ => List.length_take_le ..) _)
theorem fromValues : FromValues := fun G Z W P K Y RG V F rel Γ E μ b hE H => by
  let S := (F.core Γ).toVerifier
  have wrong (e : Effort) m A (u : e.Fits all (A ())) (l : Short m A) : (S.hashed Y).wrong (beside E (.random fun _ => μ)) (F.truth.hashed Y) A ≤
      b e m + F.ambiguous Γ E ((Normal.holding μ id).run A) := by
    refine ((Normal.forks _ _ _ S E μ hE).2 _ A).trans (le_of_eq_of_le ?_ ((aside_le H (fun _ => μ) u (.refl _) l).trans_eq ?_))
    · simp only [Verifier.wrong, Normal.holding_run, id_map]; rfl
    · simp only [Frame.ambiguous, Normal.holding_run, id_map]
  refine ⟨wrong, fun e A u => ?_, fun e target A p u p0 hp => ?_, fun e m N χ want A ε u ε0 hε => ?_⟩
  · have e : (S.hashed Y).pair.run A () = (fun c => [c.1, (c.1.1, c.1.2.1, c.2)]) <$> A () := by
      change (A ()).serve (fun x s => (·, s) <$> call x) () >>= (fun r => pure _) = _
      rw [serve_still (fun x => call x), via_self, bind_map_left]; rfl
    refine ((Proof.forksAreWrong _ _ _ (Normal.tabled_beside hE _)).1 (S.hashed Y) (F.truth.hashed Y) A).trans (wrong _ 2 _ ?_ ?_)
    · rw [e]; exact fits_of_has ((has_of_fits u).map _)
    · rw [Short, e]; exact Hop.leaves_map _ fun _ => le_rfl
  · exact (Normal.chosen _ _ _ S E μ target A p 1 e.q e.d e.h hE p0 hp (counted_mark (fun _ _ => rfl) (has_of_fits u).counted)).trans_eq
      (by rw [work_eq]; simp)
  · refine (Normal.late _ _ N _ S E μ F.truth m χ want A ε 1 e.q e.d e.h hE ε0 hε (counted_mark
      (fun | .inl (.inr _), _ => rfl) (has_of_fits u).counted)).trans (add_le_add ((add_le_add le_rfl ?_).trans_eq (add_assoc ..).symm)
      (by rw [work_eq]; simp))
    let L := Normal.toClaims (S := S) (N := N) (m := m) μ χ
    obtain ⟨p', f, s⟩ := u.run (a' := all) (codeOf L) (fun | .inl x, _ => call x) (fun | .inl _, _ => reads_call rfl le_rfl)
      (fun | .inl _, _, _ => rfl) (fun | .inl _, _, h => (h rfl).elim | .inr _, none, _ => fun _ _ => trivial | .inr _, some _, _ => trivial)
      rfl fun _ _ => trivial
    refine aside_le H (fun _ => μ) f s (Hop.leaves_bind (Hop.leaves_true ((A ()).serve L.host none)) fun r _ => ?_)
    show (Option.elim r.2 _ _ : List _).length ≤ m
    cases r.2
    exacts [Nat.zero_le _, (List.length_filterMap_le ..).trans List.length_finRange.le]
end Vrf.Symmetric.Rows
