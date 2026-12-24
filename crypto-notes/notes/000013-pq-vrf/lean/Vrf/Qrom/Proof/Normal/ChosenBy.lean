import Vrf.Qrom.Statement.Digest
import Vrf.Qrom.Proof.Normal.Chosen
/-! # Part (g) with names from an oracle -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Y : Type} {R : Q → Type}
theorem fixed_outerBy {J V : Type} (g : (c : Q ⊕ J × V) → Hash R (J × V) Y c) {j : Prog Q R J} (hj : NoDraw j) (v : Prog Q R (Option V)) :
    fixed g (outer Y j v) = (fixed (fun x => g (.inl x)) v).map (Option.map fun v => g (.inr (Hop.eval (fun x => g (.inl x)) j, v))) := by
  rw [← fixed_outer]
  simp only [outer, fixed_seq]
  congr 1; funext o; cases o
  · rfl
  · simp only [Option.elim, fixed_seq, fixed_left, Hop.fixed_eval _ hj, fixed_pure, PMF.pure_bind]
theorem eval_leaves {α : Type} {P : α → Prop} {p : Prog Q R α} (g) (h : NoDraw p) (l : Leaves P p) : P (Hop.eval g p) := by
  induction p with
  | ret => exact l
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _) (l _)
theorem chosenBy : ChosenBy := fun Q J Y R S code E μ target G A p j q d h hc hE hp share c => by
  rw [Verifier.hits, world, beside_pr]
  refine pr_le_const hE (mul_nonneg (work_nonneg ..) hp) fun g => ?_
  let val (c : S.Claim) : Prog (J × S.Out) (fun _ => Y) _ := (c, ·) <$> (S.verify c.1 c.2.1 c.2.2).via fun x => pure (g x)
  let last (c : S.Claim × Option S.Out) : Prog (J × S.Out) (fun _ => Y) Prop := c.2.elim (pure False) fun v =>
    (· ∈ target c.1.1 c.1.2.1) <$> call (R := fun _ : J × S.Out => Y) (Hop.eval g (code c.1.1 c.1.2.1), v)
  have e : (A () >>= fun c => (S.hashedBy Y code).verify c.1 c.2.1 c.2.2 >>= fun v => pure (∃ y ∈ v, y ∈ target c.1 c.2.1)).via (Math.fill g) =
      ((A ()).via (Math.fill g) >>= val) >>= last := by
    refine (via_bind ..).trans (.trans (congrArg _ (funext fun c => ?_)) (Law.bind_assoc ..).symm)
    simp only [outer, via_bind, left_fill]
    refine (Law.bind_assoc ..).trans (.trans (congrArg _ (funext fun o => ?_)) (Law.map_bind ..).symm)
    simp only [last, ← Prog.bind_eq]
    cases o <;> simp only [Option.elim, via_pure, map_pure, via_map, right_fill, Option.mem_def, reduceCtorEq, via_bind, left_fill,
      via_noDraw g (hc ..).1, pure_bind, false_and, exists_false, Option.some.injEq, exists_eq_left', bind_pure_comp, Functor.map_map]
  have none (p : Prog Q R (Option S.Out)) : Law.Calls all (p.via fun x => (pure (g x) : Prog (J × S.Out) (fun _ => Y) _)) 0 := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ih _
  rw [fixed_aside, e]
  have := lucky _ _ (fun _ : J × S.Out => Y) (fun _ => μ) (fun T z => T z ∈ G z.1) _ last all (j * 1) q d (1 * h + 0) 1 p hp
    ⟨fun _ _ _ => rfl, fun T z => ?_⟩ ((c.via (f := Math.fill g) (k := 1) fun | .inl _ => trivial | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩).bind (f := val)
      fun c => Hop.calls_add (m := 0) (none _) fun _ => trivial) (fun c => ?_) fun T _ c _ r hr w => ?_
  · rw [mul_one, one_mul, Nat.cast_one, add_zero] at this; exact this
  · refine le_trans (mean_ind_mono _ fun v _ h => ?_) ((mean_ind μ (· ∈ G z.1)).trans_le ?_)
    · simpa only [update_self] using h
    · exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) hp).2 (share ..)
  · rcases c with ⟨c, _ | v⟩
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · rcases c with ⟨c, _ | v⟩ <;> obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exacts [w.elim, ⟨_, List.mem_cons_self, eval_leaves g (hc ..).1 (hc ..).2 w⟩]
end Vrf.Qrom.Normal
