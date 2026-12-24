import Vrf.Core.Proof.PinsBase
import Vrf.Core.Statement.PinsRules
/-! # Pins at every scheme -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Function

theorem tagForm : TagForm := fun _ _ _ _ _ _ _ =>
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => congrArg (_ >>= ·) (funext fun _ => bind_pure_comp ..)⟩
theorem ownerSteps : OwnerSteps := by
  intro Q R T n b pk s i x
  refine ⟨rfl, rfl, rfl, fun q => congrArg (· <$> _) (funext ?_), fun l u l' a e => ?_, fun j a e => ?_, fun _ r => ?_, fun _ _ r => ?_, fun l => ?_⟩
  · rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp
  · simp [e]
  · simp [List.getElem?_eq_none e]
  · simp [Option.isSome_iff_ne_none]
  · rcases r with _ | ⟨_ | _, _⟩ <;> simp
  · exact ⟨fun ⟨j, a, h⟩ => ⟨_, h, rfl, j, a, rfl⟩, by rintro ⟨⟨_, _⟩, h, rfl, j, a, rfl⟩; exact ⟨j, a, h⟩⟩
theorem deskSteps : DeskSteps := by
  intro Q R T l l' k a r x p
  refine ⟨fun _ => rfl, fun _ _ => rfl, rfl, fun w => ?_, fun v => ?_, ?_⟩
  · simp only [Tag.desk, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    refine congrArg (· <$> _) (funext ?_); rintro ⟨_ | _, _⟩ <;> simp
  · simp only [Tag.desk, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    refine congrArg (· <$> _) (funext ?_); rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp
  · simp [Tag.desk]
theorem deskGoals : DeskGoals := by
  intro Q R T E A
  refine ⟨?_, fun t => ?_, fun W => ?_⟩
  · refine congrArg (fun w => E.Pr ((T.judged w).run A ())) (funext fun s => congrArg pure (propext ⟨?_, ?_⟩))
    · rintro ⟨k, x, y, y', a, b, c⟩; exact ⟨_, a, _, b, rfl, rfl, c⟩
    · rintro ⟨⟨k, x, y⟩, a, ⟨_, _, y'⟩, b, rfl, rfl, c⟩; exact ⟨k, x, y, y', a, b, c⟩
  · exact congrArg (fun w => E.Pr ((T.judged w).run A ())) (funext fun s => anyOf_pure ..)
  · refine congrArg (fun w => E.Pr ((T.judged w).run A ())) (funext fun s => congrArg pure (propext ⟨?_, ?_⟩))
    · rintro ⟨c, a, b⟩; exact ⟨_, _, _, b, a⟩
    · rintro ⟨k, x, y, a, b⟩; exact ⟨_, b, a⟩
theorem tagGaps : TagGaps := by
  intro pk k e q w r c f g xs T
  have (xs : List (ℕ × ℕ)) : ∀ s v, xs.foldr (fun x (w : ℕ × ℕ → Option ℕ → Closed Prop) s v => v.elim (pure True) fun v => do
        let o ← T.eval pk k x.1; let p ← T.prove s.1 s.2 x.1 x.2
        p.1.1.elim (pure True) fun u => do
          let z ← T.verify v x.1 u
          if o = none ∨ z.1.1 ≠ o then pure True else w p.2 z.2) (fun _ _ => pure False) s v = pure (¬ Through (e pk k) f g xs s v) := by
    induction xs with
    | nil => simp [Through]
    | cons x l ih =>
      rintro s (_ | v)
      · simp [Through]
      rw [List.foldr_cons]; generalize List.foldr _ _ l = W at ih ⊢
      simp only [ih, T, pure_bind, Option.elim_some, Through]
      cases (f s x.1 x.2).1 <;> cases e pk k x.1 <;> simp
      split_ifs <;> simp [*]
  simp only [T, pure_bind] at this
  simp only [Tag.gapAt, T, pure_bind, this, elim_pure]
  refine sure _ ?_
  cases (r k (q pk)).1 with
  | none => simp
  | some z => cases h : c (w pk) z.1 <;> simp [h]
theorem ringSteps : RingSteps := by
  intro Q R S n c pk k i l x m a
  refine ⟨rfl, rfl, fun h => if_pos h, fun h => if_neg h, rfl, rfl, fun r => ?_, fun r => Option.isSome_iff_ne_none, fun h => ⟨?_, ?_⟩⟩
  · rcases r with _ | ⟨_ | _, _⟩ <;> simp
  · rintro (u | ⟨l, m, a, u⟩); exacts [⟨_, u, rfl, .inl rfl⟩, ⟨_, u, rfl, .inr ⟨l, m, a, rfl⟩⟩]
  · rintro ⟨⟨_, _⟩, u, rfl, rfl | ⟨l, m, a, rfl⟩⟩; exacts [.inl u, .inr ⟨l, m, a, u⟩]
theorem ringGoals : RingGoals := by
  intro Q R S n c pk k h i l x m y v did e
  refine ⟨fun a p t e' e'' => ?_, fun x' p e' => ⟨?_, ?_⟩⟩
  · cases p with
    | none => cases y <;> simp [Ring.gaps, e, e']
    | some u => cases y <;> simp [Ring.gaps, e, e', e'' u rfl]
  · simp only [Ring.forges, Ring.check, e', pure_bind]
    exact congrArg pure (propext (and_congr Option.isSome_iff_ne_none.symm
      ⟨fun u => ⟨fun z a => (u.1 z a).1, fun j => ⟨fun a => (u.1 _ a).2 j rfl, u.2 j⟩⟩,
       fun u => ⟨fun z a => ⟨u.1 z a, fun j b => (u.2 j).1 (b ▸ a)⟩, fun j => (u.2 j).2⟩⟩))
  · simp only [Ring.frames, Ring.check, e, e', pure_bind]
    refine congrArg pure (propext (and_congr Option.isSome_iff_ne_none.symm (and_congr_right fun _ => and_congr_right fun _ => ?_)))
    by_cases u : x = x'
    · subst u; simp [did]
    · simp [u]
theorem blindSteps : BlindSteps := by
  intro Q R S n M μ k t i l x m a
  refine ⟨fun _ => rfl, rfl, fun p e => ?_, fun _ => rfl, rfl, fun z t' => ⟨fun z' f e => ?_, fun z' f e => ?_⟩, fun p e h => ?_,
    fun h => if_neg h, rfl, fun E A => abs_eq_max_neg⟩
  · simp only [Ring.Blind.game, e]; rfl
  · simp only [Ring.Blind.game, e]; rfl
  · simp only [Ring.Blind.game, e]; rfl
  · simp only [Ring.Blind.game, e, if_pos h]; rfl
theorem blindStill : BlindStill := by
  refine fun k => ⟨fun h => ?_, fun hk c s h => ?_⟩
  · obtain ⟨p, pl, e⟩ := h (.inl ()) (fun _ => (), ()) rfl
    cases p with
    | ret _ => cases e
    | draw _ _ => cases e
    | ask x r =>
      obtain ⟨rfl, e⟩ := Prog.ask.inj e
      have e := congrFun (eq_of_heq e) true
      have u := pl.2.2 true
      cases hr : r true <;> rw [hr] at e u
      · cases e
      · cases e
      · have := u.2.1; omega
  · rcases c with x | _
    · exact ⟨.ask (.inl ()) fun a => .ask (.inr (.inl ())) fun b => .ret (xor a b),
        ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩, rfl⟩
    · cases h
open Threshold
theorem memberSteps : MemberSteps := by
  intro Q R n T ρ b st w l bad i m k x
  refine ⟨rfl, Iff.rfl, fun h => if_pos h, fun h => if_neg h, rfl, rfl, rfl, fun h => congrArg pure ((if_pos h).trans (by simp)),
    fun h => congrArg pure (if_neg h), fun _ => ⟨rfl, rfl⟩, fun _ => Option.isSome_iff_ne_none, fun _ => Option.isSome_iff_ne_none,
    fun h c v e e' => iff_of_eq (congrArg₂ ρ.quorum (Set.ext fun j => (e j).symm) (Set.ext fun j => .trans ⟨?_, ?_⟩ (e' j).symm))⟩
  · rintro ⟨y, a, rfl | u⟩; exacts [.inl a, .inr ⟨y, u, a⟩]
  · rintro (a | ⟨y, u, a⟩); exacts [⟨x, a, .inl rfl⟩, ⟨y, a, .inr u⟩]
theorem le_ncard {n t : ℕ} (u : Set (Fin n)) : t ≤ u.ncard ↔ ∃ s : Finset (Fin n), s.card = t ∧ ∀ i ∈ s, i ∈ u := by
  rw [Set.ncard_eq_toFinset_card']
  refine ⟨fun h => ?_, fun ⟨s, e, h⟩ => e ▸ Finset.card_le_card fun i a => Set.mem_toFinset.2 (h i a)⟩
  obtain ⟨s, a, e⟩ := Finset.exists_subset_card_eq h
  exact ⟨s, e, fun i b => Set.mem_toFinset.1 (a b)⟩
theorem budgets : Budgets := by
  intro Q R n T
  refine ⟨fun t c v => ⟨le_ncard _, (le_ncard _).trans (by simp [and_comm])⟩, fun l i => ⟨fun C => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩,
    Nat.not_lt_zero _, fun f j m x => by simp [adaptive]⟩⟩
  · induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨j, rfl⟩ := h a (.head _); obtain ⟨js, rfl⟩ := ih fun b u => h b (.tail _ u); exact ⟨j :: js, rfl⟩
  · rintro ⟨js, rfl⟩ a u; obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; exact ⟨j, rfl⟩
theorem memberGoals : MemberGoals := by
  intro Q R n T ρ b s h i k x y v
  refine ⟨fun due => ?_, ?_, fun due => ⟨fun e => ?_, fun u t st w ok e e' e'' => ?_⟩, fun p p' v' e e' => ?_,
    fun e => ⟨fun p e' => ?_, fun enough u ok p e₁ e₂ e₃ => ?_⟩⟩
  · simp [unkeyed, Option.eq_none_iff_forall_ne_some]
  · simp [differs, Set.Nontrivial]
  · simp [mutes, e]
  · cases u with
    | none => simp [mutes, e, e']
    | some z => simp [mutes, e, e', e'' z rfl]
  · simp [parts, e, e', Option.isSome_iff_ne_none]
  · simp [lies, e, e', Option.isSome_iff_ne_none]
  · have : ∀ j, (u j).elim (pure true) (T.valid (T.board s.world) k j x) = pure ((u j).isSome → ok j : Bool) := fun j => by
      cases h : u j with
      | none => simp
      | some z => simp [e₁ j z h]
    cases p with
    | none => simp [stalls, this, each_pure, e, e₂, Option.isSome_iff_ne_none, or_iff_not_imp_left]
    | some z => cases v <;> simp [stalls, this, each_pure, e, e₂, e₃ z rfl, Option.isSome_iff_ne_none, or_iff_not_imp_left]
set_option maxHeartbeats 2000000 in
theorem once : Once := by
  unfold Once; refine_ands
  all_goals simp [Tag.gapAt, Ring.wrong, Ring.exceeds, Ring.hits, Ring.gaps, Ring.forges, Ring.frames, Ring.check, mutes, stalls, lies, parts,
    State.Held, coin, System.chance, System.game, Code.run, asks, System.acts, each, ← bind_pure_comp, pr_bit, pr_pure, truth, anyOf]
  all_goals norm_num
theorem messages : Messages := (pr_one _ _).2 ⟨⟨(), by simp⟩, by simp⟩
end Vrf.Core.Pins
