import Vrf.Core.Proof.Tables
import Vrf.Qrom.Proof.Normal.Aside
import Vrf.Qrom.Counted
import Vrf.Nizk.Proof.Basic
/-! # One world read through another -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vrf.Core.Proof Function Qrom
open Common hiding beside right
open Quantum (Tabled)
variable {Q Q' Q'' G Z Z' Ω Ω' α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {RG : G → Type} {V : Z → Type}
  {V' : Z' → Type}

theorem steady_of_tabled {E : Env Q R} (hE : Tabled E all) : Math.Steady E := fun _ _ p a c h => linear Finset.univ a p c hE h
/-- Each program has in E the law that it has in E' when h answers its calls. -/
def Via (E : Env Q R) (E' : Env Q' R') (h : (x : Q) → Prog Q' R' (R x)) : Prop :=
  ∀ (α : Type) (p : Prog Q R α), E.law p = E'.law (p.via h)
namespace Via
variable {E : Env Q R} {E' : Env Q' R'} {E'' : Env Q'' R''} {h : (x : Q) → Prog Q' R' (R x)}
theorem pr (u : Via E E' h) (p : Prog Q R Prop) : E.Pr p = E'.Pr (p.via h) := by rw [Env.Pr, u, Env.Pr]
theorem of_law {E E' : Env Q R} (e : ∀ (α : Type) (p : Prog Q R α), E.law p = E'.law p) : Via E E' call :=
  fun _ p => by rw [via_self, e]
theorem refl : Via E E call := of_law fun _ _ => rfl
theorem trans {k : (x : Q') → Prog Q'' R'' (R' x)} (u : Via E E' h) (v : Via E' E'' k) : Via E E'' fun x => (h x).via k :=
  fun _ p => by rw [u, v, via_via]
theorem congr {k} (u : Via E E' h) (e : ∀ x, h x = k x) : Via E E' k := (funext e : h = k) ▸ u
theorem swap : Via (beside E E') (beside E' E) Proof.swap := fun _ => law_swap E E'
/-- A further world that is not read. -/
theorem left : Via E (beside E E') fun x => call (R := Two R R') (.inl x) := fun _ p => (law_left E E' p).symm
theorem right : Via E' (beside E E') fun x => call (R := Two R R') (.inr x) := fun _ p => (law_right E E' p).symm
theorem onLeft (u : Via E E' h) (F : Env G RG) : Via (beside E F) (beside E' F) (Proof.onLeft h) := fun _ p => by
  rw [← law_inline, u, inline_via, law_inline]
def onRight (h : (x : Q) → Prog Q' R' (R x)) : (x : G ⊕ Q) → Prog (G ⊕ Q') (Two RG R') (Two RG R x)
  | .inl x => call (R := Two RG R') (.inl x) | .inr x => Core.right (h x)
theorem onRight' (u : Via E E' h) (F : Env G RG) : Via (beside F E) (beside F E') (onRight h) :=
  ((swap.trans (u.onLeft F)).trans swap).congr fun x => by
    cases x <;> simp only [Proof.swap, via_call, Proof.onLeft, onRight, Core.left, Core.right, via_via]
def assocMap : (x : (Q ⊕ Q') ⊕ Q'') → Prog (Q ⊕ Q' ⊕ Q'') (Two R (Two R' R'')) (Two (Two R R') R'' x)
  | .inl (.inl x) => call (R := Two R (Two R' R'')) (.inl x) | .inl (.inr x) => call (R := Two R (Two R' R'')) (.inr (.inl x))
  | .inr x => call (R := Two R (Two R' R'')) (.inr (.inr x))
theorem assoc : Via (beside (beside E E') E'') (beside E (beside E' E'')) assocMap := fun α p => ext_mean fun φ => by
  rw [mean_beside, mean_beside]
  refine (mean_bind ..).trans (congrArg _ (funext fun s => (mean_map ..).trans (.trans ?_ (mean_bind ..).symm)))
  refine congrArg _ (funext fun t => .trans ?_ (mean_map ..).symm)
  refine congrArg _ (funext fun w => ?_)
  refine .trans ?_ (congrArg (mean · _) (lawWith_via ..).symm)
  have := lawWith_abs (h := both' (beside E E') E'') (fun u : (E.σ × E'.σ) × E''.σ => (u.1.1, u.1.2, u.2))
    (h' := fun x t => lawWith (both' E (beside E' E'')) (assocMap x) t) (fun x u => by
    rcases x with (x | x) | x
    · refine .trans ?_ (lawWith_call (both' E (beside E' E'')) (.inl x) (u.1.1, u.1.2, u.2)).symm
      exact (PMF.map_comp ..).trans (PMF.map_comp ..)
    · refine .trans ?_ (lawWith_call (both' E (beside E' E'')) (.inr (.inl x)) (u.1.1, u.1.2, u.2)).symm
      refine .trans ?_ (PMF.map_comp ..).symm
      exact (PMF.map_comp ..).trans (PMF.map_comp ..)
    · refine .trans ?_ (lawWith_call (both' E (beside E' E'')) (.inr (.inr x)) (u.1.1, u.1.2, u.2)).symm
      refine .trans ?_ (PMF.map_comp ..).symm
      exact PMF.map_comp ..) p ((s, t), w)
  exact .trans (mean_map _ (fun r : α × (E.σ × E'.σ) × E''.σ => (r.1, r.2.1.1, r.2.1.2, r.2.2)) fun r => φ r.1).symm (congrArg (mean · _) this)
def unassocMap : (x : Q ⊕ Q' ⊕ Q'') → Prog ((Q ⊕ Q') ⊕ Q'') (Two (Two R R') R'') (Two R (Two R' R'') x)
  | .inl x => call (R := Two (Two R R') R'') (.inl (.inl x)) | .inr (.inl x) => call (R := Two (Two R R') R'') (.inl (.inr x))
  | .inr (.inr x) => call (R := Two (Two R R') R'') (.inr x)
/-- A reading that is undone by another gives the way back. -/
theorem back {k : (x : Q') → Prog Q R (R' x)} (u : Via E E' h) (e : ∀ x, (k x).via h = call x) : Via E' E k := fun _ p => by
  rw [u, via_via, (funext e : _ = call), via_self]
theorem unassoc : Via (beside E (beside E' E'')) (beside (beside E E') E'') unassocMap :=
  assoc.back fun x => by rcases x with x | x | x <;> exact via_call ..
theorem randomTwo (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) {μ : (z : Z ⊕ Z') → PMF (Two V V' z)}
    (e : ∀ z, μ (.inl z) = ν z) (e' : ∀ z, μ (.inr z) = ν' z) : Via (beside (.random ν) (.random ν')) (.random μ) call :=
  of_law fun _ p => by rw [law_random_two]; congr 2; funext z; cases z; exacts [(e _).symm, (e' _).symm]
theorem rom (ν : (z : Z) → PMF (V z)) : Via (Nizk.rom E ν) (beside E (.random ν)) call :=
  of_law fun _ p => by rw [Nizk.rom_law, Math.law_beside]
theorem tables (ω : PMF Ω) (g : Ω → (x : Q) → R x) (ω' : PMF Ω') (g' : Ω' → (x : Q') → R' x) {t : Ω × Ω' → (x : Q ⊕ Q') → Two R R' x}
    (e : ∀ w x, t w (.inl x) = g w.1 x) (e' : ∀ w x, t w (.inr x) = g' w.2 x) :
    Via (beside (table ω g) (table ω' g')) (table (ω.bind fun u => ω'.map (u, ·)) t) call := of_law fun _ p => by
  refine Nizk.law_abs (E := beside (table ω g) (table ω' g')) (E' := table _ t) id (PMF.map_id _) (fun x s => ?_) p
  cases x
  · exact (PMF.map_comp ..).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, s)) (e ..).symm))
  · exact (PMF.map_comp ..).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, s)) (e' ..).symm))
/-- Random oracles at other names. -/
theorem rename {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} (m : (z : Z) → V' (e z) → V z)
    (he : Injective e) (hm : ∀ z, (ν' (e z)).map (m z) = ν z) : Via (.random ν) (.random ν') fun z => m z <$> call (e z) :=
  fun _ p => (Normal.random_rename ν m he hm p).symm
/-- **Renamed.** The names may be computed from the other oracles. -/
theorem renamed (hE : Tabled E all) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
    {k : (z : Z) → Prog (Q ⊕ Z') (Two R V') (V z)} (hk : ∀ g, ∃ (e : Z → Z') (m : (z : Z) → V' (e z) → V z), Injective e ∧
      (∀ z, (ν' (e z)).map (m z) = ν z) ∧ ∀ z, (k z).via (Math.fill g) = m z <$> call (e z)) :
    Via (beside E (.random ν)) (beside E (.random ν')) fun | .inl x => call (R := Two R V') (.inl x) | .inr z => k z := fun _ p => by
  rw [Math.law_beside, Math.law_beside]
  refine Normal.mix_eq hE fun g => ?_
  obtain ⟨e, m, he, hm, hk⟩ := hk g
  rw [Math.fixed_aside, Math.fixed_aside, rename m he hm, via_via, via_via]
  congr 2; funext x
  cases x
  · rfl
  · exact (via_call ..).trans (hk _).symm
theorem fill (g : (x : Q) → R x) : Via (beside (.fixed g) E') E' (Math.fill g) := fun α p => ext_mean fun φ => by
  rw [mean_beside, Env.mean_law]
  refine (mean_pure ..).trans (congrArg _ (funext fun s => ?_))
  rw [lawWith_via]
  have := lawWith_abs (h := both' (.fixed g) E') Prod.snd (h' := fun x t => lawWith E'.answer (Math.fill g x) t) (fun x u => by
    rcases x with x | x <;> simp only [Math.fill, lawWith_call, lawWith_pure, both', beside, Env.fixed, PMF.map_comp, PMF.pure_map]
    exact PMF.map_id _) p ((), s)
  exact .trans (mean_map _ (fun r : α × Unit × E'.σ => (r.1, r.2.2)) fun r => φ r.1).symm (congrArg (mean · _) this)
end Via

/-- A bound at each table of the second world holds beside it. -/
theorem pr_le_of_fill {E : Env Q R} {E' : Env Q' R'} (hE : Tabled E' all) {p : Prog _ (Two R R') Prop} {c : ℝ}
    (h : ∀ g, E.Pr ((p.via Proof.swap).via (Math.fill g)) ≤ c) : (beside E E').Pr p ≤ c := by
  rw [Via.swap.pr, Env.Pr, ← law_inline]
  refine (steady_of_tabled hE).one fun g => le_of_eq_of_le ?_ (h g)
  rw [Env.Pr, law_inline, Via.fill g, Env.Pr]
/-- Programs that differ at marked calls alone. -/
theorem via_quiet {o : Q → Bool} {p : Prog Q R α} (hp : p.Calls o 0) {h u : (x : Q) → Prog Q' R' (R x)}
    (e : ∀ x, o x = false → h x = u x) : p.via h = p.via u := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b (hp b))
  | ask x k ih =>
    have : o x = false := by have := hp.1; revert this; cases o x <;> simp
    simp only [Prog.via, e x this]
    exact congrArg _ (funext fun r => ih r (by simpa using hp.2 r))
theorem reads_call {a o : Q → Bool} {x : Q} {j : ℕ} (ha : a x) (ho : (o x).toNat ≤ j) : Reads a o (call x : Prog Q R _) j :=
  ⟨ha, ho, fun _ => trivial⟩
theorem reads_of_calls {o : Q → Bool} {p : Prog Q R α} {j} (n : NoDraw p) (c : Law.Calls o p j) : Reads all o p j := by
  induction p generalizing j with
  | ret a => trivial
  | draw => exact n.elim
  | ask x k ih => exact ⟨rfl, c.1, fun r => ih r (n r) (c.2 r)⟩
end Vrf.Symmetric
