import Vrf.Ring.Proof.AnyKeyLift
/-! # The owner's game and the games of the reductions, at one draw of the public oracles -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y B α : Type}

/-- The public oracles at `ω`. -/
def atDraw (W : Ideal.World) {σ : Type} (ω : W.Ω) (z : W.Z) (u : σ) : PMF (W.R z × σ) := .pure (W.g ω z, u)
/-- The host of the committing game at `ω`. -/
def comLaw {A : Type} {F : Fn W K A V} (L : Labeller F) (ω : W.Ω) :
    (c : W.Z ⊕ A × V) → Seen W K A V → PMF (Two W.R (fun _ => Unit) c × Seen W K A V)
  | .inl z, s => .pure (W.g ω z, z :: s.1, s.2)
  | .inr p, s => .pure ((), L.present ω p s)
theorem com_law {A : Type} {F : Fn W K A V} (L : Labeller F) (B' : ComAdv W K A V) : com L B' =
    (mean W.μ fun ω => mean (lawWith (comLaw L ω) B' ([], fun _ => none)) fun r =>
      ind (∃ c ∈ r.1, (F c.2 c.1.1).val ω = c.1.2 ∧ ∃ l, r.2.2 c.1 = some l ∧ l ≠ some c.2)).toReal := by
  rw [com, worldPr_eq]
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  rw [mean_lawWith_seq, lawWith_serve_still (h := comLaw L ω) fun c s => by
    cases c with
    | inl z => simp only [comHost, comLaw, lawWith_map, lawWith_call, PMF.pure_map]
    | inr p => simp only [comHost, comLaw, lawWith_pure, PMF.pure_map], mean_map]
  simp
/-- Closing the calls that present a pair forgets what was seen. -/
theorem lawWith_closeWorld {A : Type} {F : Fn W K A V} (L : Labeller F) (ω : W.Ω)
    (p : Prog (W.Z ⊕ A × V) (Two W.R fun _ => Unit) α) (s : Seen W K A V) :
    lawWith (atDraw W ω) (closeWorld (fun _ => pure ()) p) () = (lawWith (comLaw L ω) p s).map fun r => (r.1, ()) := by
  rw [closeWorld, lawWith_via]
  refine (lawWith_abs (fun _ => ()) (fun c s => ?_) p s).symm
  cases c with
  | inl z => simp only [comLaw, lawWith_call, PMF.pure_map, atDraw]
  | inr p => simp only [comLaw, lawWith_pure, PMF.pure_map]

namespace Scheme
variable (S : Scheme W K X M V) [Fintype Y] [Nonempty Y]
abbrev Real (Y B : Type) := Desk (W := W) (K := K) (X := X) (V := V) Y B × Tab S.RZ
/-- The owner's host at `ω`. -/
def ownerLaw (β : PMF B) (L : Labeller S.F) (ω : W.Ω) : (c : Act W.Z S.Z X V) → S.Real Y B → PMF (Act.Reply S Y B c × S.Real Y B)
  | .world z, s => .pure (W.g ω z, (s.1.1, s.1.2.1, z :: s.1.2.2.1, s.1.2.2.2), s.2)
  | .hash z, s => (ro S.ν z s.2).map fun r => (r.1, s.1, r.2)
  | .out x v, s => (look (x, v) s.1.1).map fun r => (r.1, (r.2, .tried x r.1 :: s.1.2.1, L.present ω (some x, v) s.1.2.2), s.2)
  | .show pk, s => .pure ((), (s.1.1, .shown pk :: s.1.2.1, L.present ω (none, pk) s.1.2.2), s.2)
  | .coin, s => β.map fun b => (b, (s.1.1, .coin b :: s.1.2.1, s.1.2.2), s.2)
/-- The owner's game at `ω`. -/
def ownRun (β : PMF B) (L : Labeller S.F) (A : S.Owner Y B) (ω : W.Ω) : PMF (List (S.Sub × Y) × S.Real Y B) :=
  lawWith (S.ownerLaw β L ω) (S.accepted A) ((fun _ => none, [], [], fun _ => none), fun _ => none)
theorem owned_eq (β : PMF B) (L : Labeller S.F) (A : S.Owner Y B) (win) : S.owned β L A win =
    (mean W.μ fun ω => mean (S.ownRun β L A ω) fun r => ind (win ω r.1 r.2.1)).toReal := by
  rw [owned, Scheme.Pr, worldPr_eq]
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  rw [lawWith_aside, mean_map, mean_lawWith_map]
  have := lawWith_serve_as (g := side (atDraw W ω) S.ν) (k := S.ownerHost (Y := Y) β L ω) (h := S.ownerLaw β L ω) Prod.fst
    (fun u => ((), u.2)) (fun c u => by
      cases c with
      | world z => simp only [ownerHost, ownerLaw, lawWith_map, lawWith_call, side, atDraw, PMF.pure_map]
      | hash z => simp only [ownerHost, ownerLaw, lawWith_map, lawWith_call, side, PMF.map_comp]; rfl
      | out x v => simp only [ownerHost, ownerLaw, lawWith_map, lawWith_lookup, PMF.map_comp]; rfl
      | «show» pk => simp only [ownerHost, ownerLaw, lawWith_pure, PMF.pure_map]
      | coin => simp only [ownerHost, ownerLaw, lawWith_map, lawWith_sample, PMF.map_comp]; rfl)
    (S.accepted A) ((fun _ => none, [], [], fun _ => none), fun _ => none)
  exact (congrArg (mean · _) this).trans (mean_map ..)

abbrev Simd := S.Γ.State × Seen W K (Option X) V × Tab S.RZ
/-- The simulated world at `ω`, with pairs presented to the labeller. -/
def simLaw (L : Labeller S.F) (ω : W.Ω) := under (side (comLaw L ω) S.ν) (S.Γ.idealHost true)
/-- A program in that world. -/
def joint (L : Labeller S.F) (p : S.Sim _ (Pres X V) α) (ω : W.Ω) : PMF (α × S.Simd) :=
  lawWith (S.simLaw L ω) p (⟨S.Γ.start, [], [], [], False, False⟩, ([], fun _ => none), fun _ => none)
omit [Fintype Y] [Nonempty Y]
theorem lawWith_inside (L : Labeller S.F) (p : S.Sim _ (Pres X V) α) (ω : W.Ω) :
    lawWith (comLaw L ω) (S.inside true p) ([], fun _ => none) = (S.joint L p ω).map fun r => (r.1, r.2.2.1) := by
  rw [inside, lawWith_aside, lawWith_map, System.ideal, lawWith_under, PMF.map_comp, PMF.map_comp]; rfl
theorem closed_eq (L : Labeller S.F) (p : S.Sim _ (Pres X V) α) (f : W.Ω → α → Prop) :
    W.Pr (fun ω => f ω <$> closeWorld (fun _ => pure ()) (S.inside true p)) =
      (mean W.μ fun ω => mean (S.joint L p ω) fun r => ind (f ω r.1)).toReal := by
  rw [worldPr_eq]
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  rw [mean_lawWith_map]
  erw [lawWith_closeWorld L ω _ ([], fun _ => none)]
  rw [lawWith_inside, mean_map, mean_map]

/-- Answers the calls that present a pair, below the simulated world. -/
def shut : (c : (W.Z ⊕ Option X × V) ⊕ S.Z) → S.Base (Two (Two W.R (Pres X V)) S.RZ c)
  | .inl (.inl z) => call (R := Two W.R S.RZ) (.inl z)
  | .inl (.inr _) => pure ()
  | .inr z => call (R := Two W.R S.RZ) (.inr z)
theorem own_shut (p : Prog S.Z S.RZ α) : (own p).via S.shut = own p := by
  rw [own, via_via]; rfl
theorem ideal_close (w : Bool) (p : S.Sim _ (Pres X V) α) :
    S.Γ.ideal w (S.close (fun _ => pure ()) p) = (S.Γ.ideal w p).via S.shut := by
  rw [System.ideal, System.ideal, close, serve_via, via_serve]
  refine congrArg (Prog.serve · p _) (funext fun c => funext fun t => ?_)
  rcases c with (z | e) | z | s | ⟨s, π⟩ | _
  · rfl
  · rfl
  all_goals simp only [serve_call, System.idealHost, via_map, own_shut, via_pure]
theorem simExt_eq (L : Labeller S.F) (p : S.Sim _ (Pres X V) α) :
    S.Γ.simExt S.env (S.close (fun _ => pure ()) p) =
      (mean W.μ fun ω => mean (S.joint L p ω) fun r => ind r.2.1.failed).toReal := by
  rw [System.simExt, Env.pr_eq_mean, env, rom_answer]
  refine congrArg _ ((mean_map ..).trans (congrArg _ (funext fun ω : W.Ω => ?_)))
  show mean (lawWith (side (fun z (u : W.Ω) => PMF.pure (W.g u z, u)) S.ν) _ (ω, fun _ => none)) (fun r => ind r.1) = _
  rw [mean_lawWith_map, ideal_close, lawWith_via]
  have := lawWith_abs (h := side (comLaw L ω) S.ν) (fun u => (ω, u.2))
    (h' := fun x t => lawWith (side (fun z (u : W.Ω) => PMF.pure (W.g u z, u)) S.ν) (S.shut x) t) (fun c u => by
      rcases c with (z | e) | z
      · simp only [shut, lawWith_call, side, comLaw, PMF.pure_map]
      · simp only [shut, lawWith_pure, side, comLaw, PMF.pure_map]
      · simp only [shut, lawWith_call, side, PMF.map_comp]; rfl) (S.Γ.ideal true p) (([], fun _ => none), fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map, System.ideal, lawWith_under, mean_map]; rfl
end Scheme

end Vrf.Ring
