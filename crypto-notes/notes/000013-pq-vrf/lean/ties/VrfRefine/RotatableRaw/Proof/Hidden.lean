import VrfRefine.RotatableRaw.Proof.Games
import VrfRefine.Rotatable.Proof.Games.Hide
import VrfRefine.Raw.Proof.Coded
/-! # Hiding, from the game on tables -/
noncomputable section
namespace VrfRefine.RotatableRaw
open Classical rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Common Rotatable Rotatable.Play Vrf.Vole MeasureTheory
variable {cap L : ℕ}

def desk (h : ∀ long, Builds long) (D : ℕ) : Quantum.Code Unit (Two (Ans cap) fun _ : Order => Option Bytes) Prop Unit (Ans cap) Prop :=
  ⟨Unit, fun _ => pure ((), ()), fun | .inl z, s => (·, s) <$> call z | .inr o, s => (·, s) <$> host h D o, fun a _ => pure a⟩
theorem run_still {Q Z : Type} {R : Q → Type} {V : Z → Type} {k : (x : Q) → Unit → Prog Z V (R x × Unit)} (v : (x : Q) → Prog Z V (R x))
    (e : ∀ x s, k x s = (·, s) <$> v x) (p : Prog Q R Prop) : (p.serve k () >>= fun r => pure r.1) = p.via v := by
  rw [funext₂ e, serve_still, bind_map_left]; exact LawfulMonad.bind_pure_comp id _ |>.trans (id_map _)
theorem hidden (sv : Rotatable.Served) (E : ForAll Evaluates) (P : ForAll Proves) (Ro : ForAll Rotates) (u : InRom Rotatable.Hidden) :
    OnStrings Hidden := fun cap L X hc hL hX h D t B q n hD ht a b => by
  choose F hF using sv cap
  let r := (cells cap L).bridge fun _ => unif _
  obtain ⟨-, ex, -, nd, -, cost⟩ := Raw.Proof.reads _ _ _ _ _ _ _ _ (sound hL).1
  have l := Raw.Proof.lifts _ _ _ _ r Unit Prop
  have k := (Raw.Proof.lifts _ _ _ _ (r.beside fun _ : Order => Option Bytes) Unit Prop).1
  have e₁ {Y : Type} : (onBelow fun _ => true : Y ⊕ Order → Bool) = Sum.isLeft := funext fun x => by cases x <;> rfl
  have e₂ {Y : Type} : (onSide fun _ => true : Y ⊕ Order → Bool) = Sum.isRight := funext fun x => by cases x <;> rfl
  have a' : Law.Calls Sum.isLeft (met cap B) q := by
    simpa only [e₁, one_mul, met, r, cells] using k _ _ 1 (fun _ => B) q ((l.2.1 _ _).1 _ _ 1 (cost (fun _ => true) (fun _ => true) (by simp)))
      (fun _ => by rwa [e₁]) ()
  have b' : Law.Calls Sum.isRight (met cap B) n := by
    simpa only [e₂, one_mul, met, r, cells] using k _ _ 1 (fun _ => B) n ((l.2.1 _ _).2 fun _ => true) (fun _ => by rwa [e₂]) ()
  have at' g Y (c : Computes Y g) o := fixed_host (g := g) (X := Y) h (D := D) (fun long => E cap g Y long hc c) (fun long => P cap g Y long hc c)
    (fun long => Ro cap g Y long hc c) o
  have m := u cap F hc hF h D t _ q n hD ht a' b'
  have w g : (Env.fixed g).Pr (Rotatable.serving D (F g) (met cap B)) = (Env.fixed g).Pr (hosted h D (met cap B)) := by
    rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed, Rotatable.serving, hosted, Play.fixed_via]
    rintro (z | o); exacts [rfl, at' g _ (hF g) o]
  have v := ((Vrf.Core.Proof.means Pt (Ans cap)).2 (law cap) (hosted h D (met cap B))).2
  have run : (desk h D).run (r.turn fun _ => B) () = hosted h D (met cap B) := run_still _ (by rintro (_ | _) _ <;> rfl) _
  have M : Raw.Mean (fun _ => unif _) (fun G => (Env.fixed G).Pr (serving D (X G) B)) ((Env.random (law cap)).Pr (hosted h D (met cap B))) := by
    rw [← run, ← Raw.Proof.pr_game (ex fun _ => by simp [cells, Raw.single]) (fun _ _ => rfl)]
    refine (congrArg (Raw.Mean _ · _) (funext fun G => ?_)).mp ((Raw.Proof.meanAverages _ _ _).1 _)
    rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed]
    refine congrArg (fun l : PMF Prop => (l True).toReal) ((congrArg (fixed G) (run_still (fun | .inl s => call s | .inr o => (host h D o).via r.read)
      (by rintro (_ | _) _; exacts [rfl, via_map ..]) B)).trans (Vrf.Lazy.fixed_via_congr G ?_ B))
    rintro (s | o)
    · rfl
    · have : (fun z => Hop.eval G (r.read z)) = table cap G := funext fun z => (Raw.Proof.eval_read G z).trans (by simp [cells, Raw.single, Raw.pick, table])
      refine (Vrf.Core.Proof.fixed_via G nd _).trans (this ▸ (at' _ _ (hX G) o).symm.trans ?_)
      dsimp only; split <;> rfl
  simp only [w] at m
  refine ⟨a', b', ⟨_, v.trans_le m.1.2, M⟩, _, ?_, M.1.neg, rfl⟩
  refine le_of_eq_of_le ?_ m.2.2
  rw [integral_neg, integral_neg, M.2, v]; rfl
end VrfRefine.RotatableRaw
