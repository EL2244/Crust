import Vrf.Ring.Proof.BlocksOwner
/-! # Completeness on the code's calls -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Nizk Vrf.Math
variable {G Z α : Type} {RG : G → Type} {R : Z → Type} (E : Env G RG)
/-- The further oracles, played by the program. -/
def playing : (c : G ⊕ Z) → E.σ → Prog Z R (Two RG R c × E.σ)
  | .inl x, e => sample (E.answer x e) | .inr z, e => (·, e) <$> call z
theorem rom_playing (ν : (z : Z) → PMF (R z)) (p : World RG R Prop) :
    (rom E ν).Pr p = (Env.random ν).Pr (sample E.start >>= fun e => Prod.fst <$> p.serve (playing E) e) := by
  have a (e T) : lawWith (rom E ν).answer p (e, T) =
      (lawWith (ro ν) (p.serve (playing E) e) T).map fun r => (r.1.1, r.1.2, r.2) := by
    rw [lawWith_serve, PMF.map_comp]
    refine Eq.trans ?_ (PMF.map_id _).symm
    congr 1; funext c u
    rcases c with x | z
    · exact (rom_inl E ν x u).trans (by rw [playing, lawWith_sample, PMF.map_comp]; rfl)
    · exact (rom_inr E ν z u).trans (by rw [playing, lawWith_map, lawWith_call, PMF.map_comp]; rfl)
  rw [Env.Pr, Env.Pr, Env.law_true, Env.law_true]
  simp only [rom, Env.random, mean_map, mean_pure, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_map] at a ⊢
  simp only [a, mean_map]; rfl
theorem own_playing (p : Prog Z R α) (e) : (own p : World RG R α).serve (playing E) e = (·, e) <$> p := by
  rw [own, serve_via]
  simp only [serve_call, playing]
  rw [serve_still call p e, via_self]
open Scheme in
theorem recutComplete : RecutComplete := fun W K X M V T S β tag _ ε h ht c G RG E B q hB => by
  let t : (c : G ⊕ β.Call) → Prog ((G ⊕ S.Z) ⊕ β.B) (Two (Two RG S.RZ) β.E) (Two RG β.Ans c) := fun
    | .inl x => up (call (R := Two RG S.RZ) (.inl x)) | .inr y => β.backBy (fun z => call (R := Two RG S.RZ) (.inr z)) y
  refine le_trans ?_ (c G RG E (β.spare (B.via t)) (2 * q) ?_)
  swap
  · refine Law.calls_map.2 (one_mul (2 * q) ▸ calls_serve_one (o := Sum.elim Sum.isRight fun _ => false) (fun x s => ?_)
      (Hop.calls_via hB fun x => ?_) _)
    · rcases x with x | b
      · exact Law.calls_map.2 (Hop.calls_call _ (by simp))
      · simp only [keeps]; split
        exacts [trivial, fun _ _ => trivial]
    · rcases x with x | y
      · exact (calls_lifted (Prog.Calls.call_zero rfl _)).law
      · exact (calls_backBy h (o := Sum.isRight) (j := fun z => call (R := Two RG S.RZ) (.inr z)) (k := 1) (n := 2)
          (fun z => .call_one _) y le_rfl).law
  rw [System.incomplete, System.incomplete, rom_playing, rom_playing]
  refine (Blocks.pr_le h (Keeps.before _ fun e => (((Keeps.base _).after _).serve _ e).map _)).1 fun g x => fixed_le ?_
  have b (e) : onTable (β.table g x) (B.serve (playing E) e) =
      onTable g (((B.via t).via (Keeps.plug x)).serve (playing E) e) := by
    rw [onTable, onTable, via_via, serve_via, via_serve, via_serve]
    congr 1; funext c s
    rcases c with c | y
    · rfl
    · rw [via_serve]
      exact (serve_back h g x (k := fun c s => onTable g (playing E c s)) (fun _ _ => rfl) y s).symm
  have r {α} (p : Prog S.Z S.RZ α) : onTable (β.table g x) (p.via β.run) = onTable g p := by
    simp only [onTable, via_via]
    congr 1; funext z
    exact (flat_val (β.table g x) (p := β.run z) (Vole.noDraw_map _ (Vole.noDraw_each fun _ => Vole.noDraw_call _))).trans
      (congrArg _ (Blocks.val_run h g x z))
  have v (s w) : onTable (β.table g x) ((S.recut β tag).Γ.prove s w >>= fun π => π.elim (pure false) ((S.recut β tag).Γ.verify s)) =
      onTable g (S.Γ.prove s w >>= fun π => π.elim (pure false) (S.Γ.verify s)) := by
    have tg π : (tag s π).via (fun z => pure (g z)) = (pure (Vole.val g (tag s π)) : Draws T) := flat_val g (ht s π)
    simp only [onTable] at r ⊢
    simp only [via_bind, r, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun π => ?_)
    cases π with
    | none => rfl
    | some π =>
      simp only [Option.elim, via_map, via_bind, tg, map_pure, pure_bind, r, via_pure, decide_true, Bool.and_true, bind_pure]
  refine .draw _ fun e => ?_
  show Twin _ (onTable _ (Prod.fst <$> _)) (onTable _ (Prod.fst <$> _))
  simp only [onTable] at b v
  simp only [onTable, serve_seq, own_playing, via_map, via_bind, b, serve_pure, via_pure, bind_map_left] at v ⊢
  simp only [v]
  exact (Twin.refl _).mono fun _ _ e => e ▸ id
end Vrf.Ring
