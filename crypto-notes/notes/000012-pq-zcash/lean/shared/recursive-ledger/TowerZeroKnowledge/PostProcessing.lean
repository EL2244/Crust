import TowerZeroKnowledge.BuiltNodeHiding
/-! Post-processing: every message of the model may be replaced by any tree (words, coins, aborts) that reads a state and that message; equal laws stay equal.
A tree may end by reading the coin at its last point, which is the model's next coin, so the state can hold all words and coins so far. -/
open Finset Classical
namespace TowerProofs
namespace PT
variable {K L Cell α β σ : Type} (F : σ → List K → PT L Cell σ)
def ins : PT K Cell α → σ → PT L Cell α
  | ret a, _ => ret a
  | abort, _ => abort
  | send m k, s => (F s m).bind (ins k)
  | coin k, s => coin fun y => ins (k y) s
/-- copying each message gives the prover back -/
theorem ins_id (p : PT K Cell α) : ins (fun (_ : Unit) m => send m (ret ())) p () = p := by induction p <;> simp_all [ins, bind]
variable (s0 : σ) (St : List (List L) → Cell)
def upto (h : List (List K)) : Option (List (List L) × σ) := h.foldl (fun o m => o.bind fun x => play St (F x.2 m) x.1) (some ([], s0))
theorem play_ins (p : PT K Cell α) : ∀ h x, upto F s0 St h = some x → play St (ins F p x.2) x.1 =
    (play (fun h => St ((upto F s0 St h).elim [] (·.1))) p h).bind fun o => (upto F s0 St o.1).map fun y => (y.1, o.2) := by
  induction p with
  | ret a => intro h x e; simp [ins, play, e]
  | abort => intro _ _ _; rfl
  | coin k ih => intro h x e; simp only [ins, play, e, Option.elim_some]; exact ih _ _ _ e
  | send m k ih =>
    intro h x e
    have u : upto F s0 St (h ++ [m]) = play St (F x.2 m) x.1 := by unfold upto at e ⊢; rw [List.foldl_append, e]; rfl
    rw [ins, play_bind, play, ← u]
    cases w : upto F s0 St (h ++ [m]) with
    | some y => exact ih _ _ w
    | none =>
      refine (Option.bind_eq_none_iff.mpr fun o a => ?_).symm
      obtain ⟨l, t⟩ := play_pre _ _ _ _ a
      unfold upto at w ⊢; rw [← t, List.foldl_append, w]; clear t
      induction l with | nil => rfl | cons _ _ i => exact i
theorem view_ins (p : PT K Cell α) : view St (ins F p s0) = (view (fun h => St ((upto F s0 St h).elim [] (·.1))) p).bind fun v => (upto F s0 St v).map (·.1) := by
  rw [view, view, play_ins F s0 St p [] ([], s0) rfl]; cases play _ p [] <;> simp [Function.comp_def]
theorem ins_law {Ω Θ : Type} [Fintype Ω] [Fintype Θ] [Nonempty Ω] [Nonempty Θ] {p : Ω → PT K Cell α} {q : Θ → PT K Cell β}
    (law : ∀ S v, (pr fun ω => view S (p ω) = some v) = pr fun τ => view S (q τ) = some v) (φ : Option (List (List L)) → Prop) :
    (pr fun ω => φ (view St (ins F (p ω) s0))) = pr fun τ => φ (view St (ins F (q τ) s0)) := by
  simp only [view_ins]; simp only [CosetLeafHiding.pr_av]
  generalize (fun h => St ((upto F s0 St h).elim [] (·.1))) = S
  exact CosetLeafHiding.av_law (f := fun ω => view S (p ω)) (g := fun τ => view S (q τ)) none (fun v n => by obtain _ | v := v; exacts [(n rfl).elim, law S v]) fun v => if φ (v.bind fun v => (upto F s0 St v).map (·.1)) then 1 else 0
end PT
namespace Mk
open PT
variable {K L σ Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} {A : Clms K} {Z : Mk K Cell P A} {N : Core K Msg Cell S} {dX : S → T3 K} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {ε : ℝ} (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0))
include z h hd
theorem hide_ins {D D'} (B : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D) (B' : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D') (F : σ → List K → PT L Cell σ) (s0 St) (φ : _ → Prop) :
    let pv := fun D (ω : Z.g.Om N (Z.Y N) Fq) => view St (ins F (Z.prover N dX x enc Fq Mc JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2)) s0)
    (pr fun ω => φ (pv D ω)) = pr fun ω => φ (pv D' ω) := ins_law F s0 St (hide z h hd B B') φ
theorem zk_ins {D D'} (B : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D) (B' : Z.g.Bd0 N dX (Z.Y N) x Fq p0 D') (F : σ → List K → PT L Cell σ) (s0 St) (φ : _ → Prop) :
    (pr fun ω : Z.g.Om N (Z.Y N) Fq => φ (view St (ins F (Z.prover N dX x enc Fq Mc JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2)) s0))) =
      pr fun ω : Z.g.Om N (Z.Y N) Fq => φ (view St (ins F (Z.simul N dX x enc Fq Mc Ac JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω) (ex0 ω.2.2)) s0)) := ins_law F s0 St (zk z h hd B B') φ
end Mk
#print axioms PT.view_ins
#print axioms Mk.hide_ins
#print axioms Mk.zk_ins
end TowerProofs
