import VrfRefine.AsconRingRaw.Proof.Cells
import VrfRefine.Raw.Proof.Tables
import VrfRefine.Raw.Proof.Run
/-! # A game of the model around an attacker on strings is a mean over G -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
open Quantum (Code)
open Vrf.Math hiding val join fixed_seq fixed_via fixed_map
open MeasureTheory
section
variable {P Q Z S I C α : Type} {O : P → Type} {R : Q → Type} {V : Z → Type} {B : S → Type} {RC : C → Type}
  {c : Code I (Two R RC) α Unit R Prop} {g : (z : Q) → R z} {t : (y : P) → O y} (A : I → Prog _ (Two O RC) α)
/-- The law of the game c at the tables g, where the attacker's calls have the answers t. -/
def value (c : Code I (Two R RC) α Unit R Prop) (g : (z : Q) → R z) (t : (y : P) → O y) (A : I → Prog _ (Two O RC) α) : PMF Prop :=
  (fixed g (c.first ())).bind fun y => (lawWith (R := Two O RC) (fun | .inl y, s => .pure (t y, s) | .inr m, s => fixed g (c.host (.inr m) s))
    (A y.1) y.2).bind fun r => fixed g (c.last r.1 r.2)
theorem value_of {v : (z : Z) → V z} {f : Prog Z V (I × c.σ)} {k : (x : P ⊕ C) → c.σ → Prog Z V (Two O RC x × c.σ)} {l : α → c.σ → Prog Z V Prop}
    (e₁ : fixed v f = fixed g (c.first ())) (e₂ : ∀ y s, fixed v (k (.inl y) s) = .pure (t y, s))
    (e₃ : ∀ m s, fixed v (k (.inr m) s) = fixed g (c.host (.inr m) s)) (e₄ : ∀ a s, fixed v (l a s) = fixed g (c.last a s)) :
    fixed v (f >>= fun y => (A y.1).serve k y.2 >>= fun r => l r.1 r.2) = value c g t A := by
  simp only [Vrf.Math.fixed_seq, Common.fixed_serve, e₁, e₄, value]
  congr 1; funext y; congr 2; funext x s
  cases x
  exacts [e₂ .., e₃ ..]
theorem value_lift (pc : Raw.Passes c) {k : (y : P) → Prog Q R (O y)} (hk : ∀ y, fixed g (k y) = .pure (t y)) :
    fixed g (c.run (fun i => (A i).via (lift k)) ()) = value c g t A := by
  simp only [Code.run, serve_via]
  refine value_of A rfl (fun y s => ?_) (fun m s => congrArg _ (serve_call ..)) fun _ _ => rfl
  have : (left (k y)).serve c.host s = (·, s) <$> k y := by
    rw [left, serve_via]
    exact (congrArg ((k y).serve · s) (by funext x s; exact (serve_call ..).trans (pc x s))).trans ((serve_still call _ s).trans (by rw [via_self]))
  exact (congrArg _ this).trans (by rw [Vrf.Math.fixed_map, hk, PMF.pure_map])
variable {h : (z : Q) → Prog P O (R z)} (hh : ∀ z, fixed t (h z) = .pure (g z))
include hh
theorem value_through : fixed t ((Raw.through h c).run A ()) = value c g t A :=
  value_of A (Vrf.Math.fixed_via _ _ _ hh _) (fun _ _ => rfl) (fun _ _ => Vrf.Math.fixed_via _ _ _ hh _) fun _ _ => Vrf.Math.fixed_via _ _ _ hh _
theorem value_frozen (G : (s : S) → B s) (A : I → Prog _ (Two B RC) α) :
    fixed t (Raw.freeze G ((Raw.joint B (Raw.through h c)).run A ())) = value c g G A := by
  have e {γ} (p : Prog Q R γ) : fixed (Vrf.Math.join G t) (right (p.via h)) = fixed g p := (fixed_right ..).trans (Vrf.Math.fixed_via _ _ _ hh _)
  rw [Raw.freeze, Vrf.Math.fixed_via _ _ (Vrf.Math.join G t) (by rintro (_ | _) <;> rfl)]
  exact value_of A (e _) (fun _ _ => rfl) (fun _ _ => e _) fun _ _ => e _
end
variable {κ : Cutter} {L : ℕ} {I C α : Type} {RC : C → Type} (hL : 9624 ≤ L)
theorem fixed_run {ω} (t : Tabs ω) (z) : fixed t (run ω z) = .pure (under t z) := Vrf.Vole.fixed_eq_val _ <| by
  rcases z with (z | z) | a
  exacts [fun _ => trivial, Hop.noDraw_via (Hop.noDraw_via (Hop.noDraw_map _ (Hop.noDraw_each fun _ _ => trivial)) fun _ _ => trivial)
    fun _ _ => trivial, fun _ => trivial]
theorem random_mean {ω} (p : Prog _ (Calls ω) Prop) : (Env.random fun y => unif (Calls ω y)).Pr p = ∫ t, (Env.fixed t).Pr p ∂uniform ω :=
  ((Proof.means _ (Calls ω)).2 (fun y => unif (Calls ω y)) p).2
/-- The model's tables at G, and the attacker with G's values. -/
abbrev at' (κ : Cutter) (G : Bytes → Fin L → Fin 256) (rest) := under ((cells κ L).table G rest)
abbrev reads (G : Bytes → Fin L → Fin 256) (s : Bytes) : Prog _ Hashes (Long L s) := pure (G s)
include hL
theorem game_mean {c : Code I (Two Hashes RC) α Unit Hashes Prop} (pc : Raw.Passes c) (A : I → Prog _ (Two (Long L) RC) α) (f) :
    let v G rest := (Env.fixed (at' κ G rest)).Pr (c.run (fun i => (A i).via (lift (reads G))) ())
    let u := (design.hashes Out).Pr (c.run (fun i => turn ((bridge κ L).turn A i)) ())
    ((∀ G rest, f G = v G rest) → Mean (coins L) f u) ∧ ((∀ G rest, f G ≤ v G rest) → Under (coins L) f u) := by
  intro v u
  have := (Raw.Proof.tables _ _ _ _ _ _ _ _ (singles (κ := κ) hL).1).1 ((Raw.joint (Long L) (Raw.through (run κ.ω) c)).run A ()) f
  have e : (Env.random fun y => unif (Calls κ.ω y)).Pr ((bridge κ L).ideal ((Raw.joint (Long L) (Raw.through (run κ.ω) c)).run A ())) = u := by
    rw [← Raw.Proof.turn_run _ (fun _ _ => rfl), random_mean]
    refine Eq.trans (congrArg _ (funext fun t => ?_)) (mean_turn (keeps_run c (P := fun x i => ((bridge κ L).turn A i).via (lift (backAt x)))
      (fun _ => keeps_turn _) ())).2
    beta_reduce
    rw [fixed_pr, fixed_pr, value_through _ (fixed_run t), value_lift _ pc (fixed_backAt t)]
  simp only [e, fixed_pr, value_frozen (fixed_run _)] at this
  simp only [v, fixed_pr, value_lift A pc (k := reads _) fun _ => rfl]
  exact ⟨this.1, this.2.1⟩
theorem judge_mean (A : Unit → Prog _ (Long L) α) (j : α → Prog _ Hashes Prop) (f)
    (h : ∀ G rest, f G ≤ (Env.fixed (at' κ G rest)).Pr ((A ()).via (reads G) >>= j)) :
    Under (coins L) f ((design.hashes Out).Pr (turned ((bridge κ L).layer.run A) () >>= j)) := by
  have := ((Raw.Proof.tables _ _ _ _ _ _ _ _ (singles (κ := κ) hL).1).1 (left (A ()) >>= fun a => right ((j a).via (run κ.ω))) f).2.1 fun G rest =>
    (h G rest).trans_eq ?_
  · rw [← (Raw.Proof.anyJudge _ _ _ _ _ _ A _).2, random_mean] at this
    refine (mean_turn ((keeps_turned _).after j)).2 ▸ Eq.mp (congrArg _ (congrArg _ (funext fun t => ?_))) this
    simp only [fixed_pr, Vrf.Math.fixed_seq, Vrf.Math.fixed_via _ _ _ (fixed_run t), Vrf.Math.fixed_via _ _ _ (fixed_backAt t)]
  · beta_reduce
    rw [fixed_pr, fixed_pr, Raw.freeze, Vrf.Math.fixed_via _ _ (Vrf.Math.join G ((cells κ L).table G rest)) (by rintro (_ | _) <;> rfl), Vrf.Math.fixed_seq, Vrf.Math.fixed_seq,
      fixed_left, Vrf.Math.fixed_via _ _ G fun _ => rfl]
    congr 3; funext a
    exact ((fixed_right (Vrf.Math.join G ((cells κ L).table G rest)) _).trans
      (Vrf.Math.fixed_via _ _ _ (fixed_run ((cells κ L).table G rest)) _)).symm
end VrfRefine.AsconRingRaw
