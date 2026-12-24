import PrunedLedger.TokenAuthorityGame
import PrunedLedger.ForgeryBound
namespace PrunedLedger.M.ForgeryGame.LinkedTokens
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {U n : Nat} {X Y : Type} [DecidableEq X]
  [DecidableEq Y] {enc : X ⊕ Y → List Nat} {tg : Press → X → Y} {sd : Fin U → Fin n}
theorem raw_win (B : AdvL U X Y) : ∀ u g c l u', u ⊆ u' → (∀ e ∈ u', e.2.2 = .pub ∨ (e ∈ u ∧ ∃ b, e.2.2 = .strip b) ∨
      ∃ r ∈ l, e.2.2 = op T H r ∧ r.R.m = 0 ∧ r.R.key = ((real H enc (sd e.1)).key e.2.1).pair H S) →
    forgesL T H S G enc tg sd B u g c l → forges H S G enc sd (B.raw T H tg) u' g c := by
  induction B with
  | out a x y e j m i =>
    intro u g c l u' s h f
    simp only [forgesL, decide_eq_true_eq] at f
    obtain ⟨f1, f2, f3, f⟩ := f
    have st : (a, x, Op.strip (eo T y)) ∉ u' := fun q => by
      rcases h _ q with q | q | ⟨r, -, q, -⟩; exacts [(nomatch q), f3 q.1, (nomatch q)]
    have lg : ∀ b z, (∀ r ∈ l, r.R.m = 0 ∧ r.R.key = ((real H enc (sd a)).key x).pair H S → z ∉ (op T H r).log b) →
        ∀ e ∈ u', e.1 = a → e.2.1 = x → z ∉ e.2.2.log b := by
      rintro b z k e q rfl rfl
      rcases h e q with q | ⟨-, _, q⟩ | ⟨r, a, q, d⟩ <;> rw [q]; exacts [nofun, nofun, k r a d]
    by_cases q : (T.rowOf y).file = .Eo <;> simp only [Forged, ForgeryGame.Forged, BacksAt, AdvL.raw, eo, q, decide_true, decide_false,
      if_true, if_false, Bool.false_eq_true] at f st ⊢
    · obtain ⟨-, ⟨w, hw, p, v⟩, no⟩ := f
      simp only [List.getD, show _ = some w from hw, Option.getD_some]
      refine decide_eq_true ⟨f1, s f2, st, lg _ _ fun r a k z => no ⟨_, List.mem_map_of_mem a, k.2 ▸ rfl, ?_⟩, ?_⟩
      · by_cases o : (T.rowOf r.R.eff).file = .Eo <;> simp [op, Op.log, eo, o] at z
        rw [k.1, z]
      · rw [← show w.tk = pub H S true _ from congrArg Prod.snd p]; exact v
    · obtain ⟨⟨-, w, hw, p, -, -, -, v⟩, no⟩ := f
      simp only [List.getD, show _ = some w from hw, Option.getD_some]
      refine decide_eq_true ⟨f1, s f2, st, lg _ _ fun r a k z => no ⟨_, List.mem_map_of_mem a, k.2 ▸ rfl, ?_⟩, ?_⟩
      · by_cases o : (T.rowOf r.R.eff).file = .Eo <;> simp [op, Op.log, eo, o] at z
        simp [Press.gives, o, z]
      · rw [← show w.vk = pub H S false _ from congrArg Prod.fst p]; exact v
  | pub a x k ih => exact fun u g c l u' s h => ih _ _ _ _ _ _ (List.cons_subset_cons _ s) (List.forall_mem_cons.2
      ⟨.inl rfl, fun e m => (h e m).imp_right (.imp_left (.imp_left (.tail _)))⟩)
  | strip a x b k ih => exact fun u g c l u' s h => ih _ _ _ _ _ _ (List.cons_subset_cons _ s) (List.forall_mem_cons.2
      ⟨.inr (.inl ⟨.head _, b, rfl⟩), fun e m => (h e m).imp_right (.imp_left (.imp_left (.tail _)))⟩)
  | aux a y k ih => exact fun u g c l u' => ih _ _ _ _ _ _
  | corrupt a k ih => exact fun u g c l u' => ih _ _ _ _ _ _
  | press a x r k ih =>
    intro u g c l u' s h f
    simp only [forgesL, AdvL.raw, forges, Bool.or_eq_true, decide_eq_true_eq] at f ⊢
    refine f.imp_right fun f => ?_
    split at f <;> rename_i q
    · rw [if_pos (by exact q)]
      exact ih _ _ _ _ _ _ (fun _ m => .tail _ (.tail _ (s m))) (List.forall_mem_cons.2 ⟨.inr (.inr ⟨r, .head _, rfl, q.2.1.2, q.2.2⟩),
        List.forall_mem_cons.2 ⟨.inl rfl, fun e m => (h e m).imp_right (.imp_right fun ⟨r, a, b⟩ => ⟨r, .tail _ a, b⟩)⟩⟩) f
    · rw [if_neg (by exact q)]
      exact ih _ _ _ _ _ _ (fun _ m => .tail _ (s m)) (List.forall_mem_cons.2 ⟨.inl rfl, h⟩) f
end PrunedLedger.M.ForgeryGame.LinkedTokens
