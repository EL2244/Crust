import Vrf.Qrom.Proof.Normal.Aside
/-! # Forks, and part (g) -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Y α β γ : Type} {R : Q → Type} {S : Verifier Q R} (μ : PMF Y)

theorem holding_run (f : α → β) (A : Unit → Prog _ (Hash R (Point S) Y) α) :
    (holding μ f).run A () = aside (fun _ => μ) (f <$> A ()) := by
  change aside _ ((A ()).serve (fun x s => (·, s) <$> call x) () >>= fun r => pure (f r.1)) = _
  rw [serve_still (fun x => call x), via_self, bind_map_left]; rfl
theorem pr_holding (E : Env Q R) (f : α → β) (A : Unit → Prog _ (Hash R (Point S) Y) α) (k : β → Prog Q R Prop) :
    E.Pr ((holding μ f).run A () >>= k) = (world E _ μ).Pr (A () >>= fun a => left (k (f a))) := by
  rw [holding_run, aside_bind, world, beside_pr, bind_map_left]
theorem outer_pure {J V : Type} (j : J) (v : Prog Q R (Option V)) : outer Y (pure j) v =
    left v >>= fun o => o.elim (pure none) fun v => some <$> right (call (R := fun _ => Y) (j, v)) := rfl
theorem fixed_outer {J V : Type} (g : (c : Q ⊕ J × V) → Hash R (J × V) Y c) (j : J) (v : Prog Q R (Option V)) :
    fixed g (outer Y (pure j) v) = (fixed (fun x => g (.inl x)) v).map (Option.map fun v => g (.inr (j, v))) := by
  simp only [outer_pure, fixed_seq, fixed_left]
  refine congrArg _ (funext fun o => ?_)
  cases o <;> simp only [Option.elim, fixed_map, fixed_right, fixed_call, fixed_pure, PMF.pure_map] <;> rfl
theorem true_le {p p' : PMF Prop} {l : PMF α} {f f' : α → PMF Prop} (e : p = l.bind f) (e' : p' = l.bind f')
    (h : ∀ a, f a True ≤ f' a True) : p True ≤ p' True := by
  simp only [e, e', ← mean_ind_true, mean_bind] at h ⊢; exact mean_mono _ fun a _ => h a
theorem forks : Forks := fun Q Y R S E μ hE => by
  refine ⟨fun A => ?_, fun T A => ?_⟩
  · rw [Verifier.forks, Verifier.forks, pr_holding]
    refine pr_mono (tabled_beside hE _) fun g => true_le (fixed_seq ..) (fixed_seq ..) fun ⟨c, p⟩ => ?_
    simp only [fixed_seq, fixed_outer, fixed_left, id, ← mean_ind_true, mean_bind, mean_map, fixed_pure, mean_pure]
    refine mean_mono _ fun v _ => mean_mono _ fun w _ => ind_mono fun ⟨a, b, c⟩ => ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  · rw [Verifier.wrong, Verifier.wrong, pr_holding]
    refine pr_mono (tabled_beside hE _) fun g => true_le (fixed_seq ..) (fixed_seq ..) fun l => ?_
    have key (l : List S.Claim) (P : Prop) : mean (fixed g (anyOf l fun c => do
        let v ← (S.hashed Y).verify c.1 c.2.1 c.2.2; let t ← (T.hashed Y).at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)))
        (fun u => ind (P ∨ u)) ≤ mean (fixed (fun x => g (.inl x)) (anyOf l fun c => do
        let v ← S.verify c.1 c.2.1 c.2.2; let t ← T.at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t))) fun u => ind (P ∨ u) := by
      induction l generalizing P with
      | nil => exact le_rfl
      | cons c l ih =>
        simp only [anyOf, List.foldr_cons, Truth.hashed, fixed_seq, fixed_outer, mean_bind, mean_map, fixed_pure, mean_pure,
          ← or_assoc] at ih ⊢
        refine mean_mono _ fun v _ => mean_mono _ fun w _ => (ih _).trans (mean_mono _ fun u _ => ind_mono ?_)
        refine Or.imp_left (Or.imp_right fun ⟨a, b⟩ => ⟨?_, ?_⟩) <;> rintro rfl <;> simp_all
    simpa only [false_or, fixed_left, id, ← mean_ind_true] using key l False
theorem chosen : Chosen := fun Q Y R S E μ target A p j q d h hE hp share c => by
  rw [Verifier.hits, world, beside_pr]
  refine pr_le_const hE (mul_nonneg (work_nonneg ..) hp) fun g => ?_
  let val (c : S.Claim) : Prog (Point S) (fun _ => Y) _ := (c, ·) <$> (S.verify c.1 c.2.1 c.2.2).via fun x => pure (g x)
  let last (c : S.Claim × Option S.Out) : Prog (Point S) (fun _ => Y) Prop := c.2.elim (pure False) fun v =>
    (· ∈ target c.1.1 c.1.2.1) <$> call (R := fun _ : Point S => Y) ((c.1.1, c.1.2.1), v)
  have e : (A () >>= fun c => (S.hashed Y).verify c.1 c.2.1 c.2.2 >>= fun v => pure (∃ y ∈ v, y ∈ target c.1 c.2.1)).via (Math.fill g) =
      ((A ()).via (Math.fill g) >>= val) >>= last := by
    refine (via_bind ..).trans (.trans (congrArg _ (funext fun c => ?_)) (Law.bind_assoc ..).symm)
    simp only [outer_pure, via_bind, left_fill]
    refine (Law.bind_assoc ..).trans (.trans (congrArg _ (funext fun o => ?_)) (Law.map_bind ..).symm)
    simp only [last, ← Prog.bind_eq]
    cases o <;> simp only [Option.elim, via_pure, map_pure, via_map, right_fill, Option.mem_def, reduceCtorEq,
      false_and, exists_false, Option.some.injEq, exists_eq_left', bind_pure_comp, Functor.map_map]
  have none (p : Prog Q R (Option S.Out)) : Law.Calls all (p.via fun x => (pure (g x) : Prog (Point S) (fun _ => Y) _)) 0 := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ih _
  rw [fixed_aside, e]
  have := lucky _ _ (fun _ : Point S => Y) (fun _ => μ) (fun G z => G z ∈ target z.1.1 z.1.2) _ last all (j * 1) q d (1 * h + 0) 1 p hp
    ⟨fun _ _ _ => rfl, fun G z => ?_⟩ ((c.via (f := Math.fill g) (k := 1) fun | .inl _ => trivial | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩).bind (f := val)
      fun c => Hop.calls_add (m := 0) (none _) fun _ => trivial) (fun c => ?_) fun G _ c _ r hr w => ?_
  · rw [mul_one, one_mul, Nat.cast_one, add_zero] at this; exact this
  · refine le_trans (mean_ind_mono _ fun v _ h => ?_) ((mean_ind μ (· ∈ target z.1.1 z.1.2)).trans_le ?_)
    · simpa only [update_self] using h
    · exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) hp).2 (share ..)
  · rcases c with ⟨c, _ | v⟩
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · rcases c with ⟨c, _ | v⟩ <;> obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exacts [w.elim, ⟨_, List.mem_cons_self, w⟩]
end Vrf.Qrom.Normal
