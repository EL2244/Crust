import Games.Layer.Eager
import Games.Layer.Subst
/-! Programs that ask a finite set of queries see a random function on that set. -/
open Sylvanite
namespace Games
variable {Q A α β : Type} {R : Q → Type}

/-- All queries lie in `S`. -/
def Within (S : Finset Q) : Comp Q R α → Prop
  | .pure _ => True
  | .query q k => q ∈ S ∧ ∀ r, Within S (k r)
  | .sample _ k => ∀ b, Within S (k b)

theorem Within.mono {S T : Finset Q} (h : S ⊆ T) {c : Comp Q R α} (hc : Within S c) : Within T c := by
  induction c with
  | pure a => trivial
  | query q k ih => exact ⟨h hc.1, fun r => ih r (hc.2 r)⟩
  | sample p k ih => exact fun b => ih b (hc b)

variable [DecidableEq Q] [Fintype A] [Nonempty A]

/-- A function on `S`, continued by a constant. -/
noncomputable def beyond (S : Finset Q) (g : S → A) (q : Q) : A := if h : q ∈ S then g ⟨q, h⟩ else Classical.arbitrary A

theorem rom_within {S : Finset Q} {c : Comp Q (fun _ => A) α} (hc : Within S c) :
    rom (unif _) c = (PMF.uniformOfFintype (S → A)).bind fun g => c.eval (beyond S g) := by
  let res (q : Q) : Comp S (fun _ => A) A := if h : q ∈ S then Comp.ask (R := fun _ => A) ⟨q, h⟩ else .pure (Classical.arbitrary A)
  let up (L : Log S fun _ => A) : Log Q fun _ => A := L.map fun e => ⟨e.1, e.2⟩
  have get (L : Log S fun _ => A) (q : S) : (up L).get q = L.get q := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      by_cases h : q = e.1
      · subst h; exact (List.dlookup_cons_eq (up L) e.1.1 e.2).trans (List.dlookup_cons_eq L e.1 e.2).symm
      · exact (List.dlookup_cons_ne (up L) ⟨e.1.1, e.2⟩ fun x => h (Subtype.ext x)).trans (ih.trans (List.dlookup_cons_ne L e h).symm)
  have key (L) : (c.run (ro (unif _)) (up L)).map Prod.fst = ((c.subst res).run (ro (unif _)) L).map Prod.fst := by
    induction c generalizing L with
    | pure a => simp [Comp.run, Comp.subst, PMF.pure_map]
    | sample p k ih => simp only [Comp.run, Comp.subst, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hc b) L)
    | query q k ih =>
      simp only [Comp.run, Comp.subst, res, dif_pos hc.1, Comp.ask, Comp.bind, PMF.map_bind, ro, ← get L ⟨q, hc.1⟩]
      cases (up L).get q with
      | some r => simp only [PMF.pure_bind]; exact ih r (hc.2 r) L
      | none => simp only [PMF.bind_map]; exact congrArg _ (funext fun r => ih r (hc.2 r) (⟨⟨q, hc.1⟩, r⟩ :: L))
  refine (key []).trans ((rom_eager _).trans (congrArg _ (funext fun g => eval_subst _ _ _ (fun q => ?_) _)))
  simp only [res, beyond]; split <;> rfl

end Games
