import CommitFirst.RelationTest
import LayoutCheckers.GateBitSoundness
/-! relT decides RelF. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks
variable {b : ByteArray} {d : Dp} {W : Nat → K}
theorem xr_filter (p q : Nat → Bool) : ∀ l : List Nat, xr ((l.filter p).map q) = xr (l.map fun i => p i && q i)
  | [] => rfl
  | a :: l => by
    have := xr_filter p q l
    unfold xr at *
    cases e : p a <;> simp only [List.filter_cons, e, List.map_cons, List.foldr_cons, this, if_true, Bool.false_eq_true, if_false, Bool.false_and, Bool.true_and, Bool.false_xor]
theorem memo_nil {α : Type} (y : α) (u) : memo (fun _ => y) #[] u = y := rfl
theorem nv_nil (c) : nv b d (invPI b d) W #[] c = nodeF b d W c := by
    unfold nv; split
    · rw [nodeF, if_pos ‹_›]
    split
    · rw [nodeF, if_neg ‹_›, if_pos ‹_›, bitF]; dsimp only
      rw [invPI, Array.getD_eq_getD_getElem?, bkt_get _ _ _ (by omega), Option.getD_some, xr_filter]
    · exact memo_nil ..
theorem memo_push {α : Type} (f : Nat → α) (a : Array α) (y u) : memo f (a.push y) u = if u = a.size then y else memo f a u := by
  unfold memo; rw [Array.getElem?_push]; by_cases h : u = a.size <;> simp only [h, if_true, if_false]
theorem nodesT_ok {L} (z : ∀ c, nv b d L W #[] c = nodeF b d W c) (n) : (nodesT b d L W n).size = n ∧ ∀ c, nv b d L W (nodesT b d L W n) c = nodeF b d W c := by
  induction n with
  | zero => exact ⟨rfl, z⟩
  | succ n ih =>
    obtain ⟨s, h⟩ := ih
    simp only [nodesT, h]
    refine ⟨by rw [Array.size_push, s], fun c => ?_⟩
    by_cases k : 21249 + n = c
    · rw [k, nodeF.eq_1 b d W c, if_neg (show ¬ c ≤ 4096 by omega), if_neg (show ¬ c ≤ 21248 by omega), nv, if_neg (show ¬ c ≤ 4096 by omega), if_neg (show ¬ c ≤ 21248 by omega), memo_push, if_pos (by omega),
        show d.DG[0]! + c - 21248 = d.DG[0]! + n + 1 by omega]
    · rw [← h c, nv, nv, memo_push]
      by_cases p : c ≤ 21248
      · simp only [p, if_true]
      · rw [if_neg (show ¬ c - 21249 = _ by omega)]
theorem instT_eq : instT b d (invPI b d) W = ((List.range 11584).all fun p => !isRow p || !rowF b d W p, (List.range 8).map (outF b d W)) := by
  have : ∀ n, rowT b d (invPI b d) W (nodesT b d (invPI b d) W n) = rowF b d W := fun n => funext fun p => by simp only [rowT, (nodesT_ok nv_nil _).2, rowF, frm]
  unfold outF instT; dsimp only; rw [this]
theorem memo_eq {α : Type} (f : Nat → α) (n) : memo f ((Array.range n).map f) = f := funext fun u => by
  unfold memo; rw [Array.getElem?_map, Array.getElem?_range]; split <;> simp_all
theorem WF_dI (B : DB) (Cn v) {n I} (h : I < n) : WF { B with d := dI B.d (bkt n (· % 65536) B.d.RF) (bkt n (·.1 % 65536) B.d.CN) I, RB := (bkt n (·[0]!) B.RB).getD I [] } Cn v I = WF B Cn v I := funext fun u => by
  simp only [WF, WB, Wl, dI, Array.getD_eq_getD_getElem?, bkt_get _ _ _ h, Option.getD_some, List.filter_filter]
  congr 5 <;> first | exact List.filter_congr fun x _ => by simp; tauto | (funext x; generalize x[0]! = a; generalize x[1]! = b; by_cases a = I <;> simp [*])
theorem relT_iff {B Cn v x} : relT b B Cn v x = true ↔ RelF b B Cn v x := by
  have e : ∀ n, ((Array.range n).map fun I => instT b B.d (invPI b B.d) (WF { B with d := dI B.d (bkt n (· % 65536) B.d.RF) (bkt n (·.1 % 65536) B.d.CN) I, RB := (bkt n (·[0]!) B.RB).getD I [] } Cn v I)) =
      (Array.range n).map fun I => instT b B.d (invPI b B.d) (WF B Cn v I) := fun n => Array.map_congr_left fun I m => by rw [WF_dI _ _ _ (Array.mem_range.1 m)]
  have w : (fun j => if j < 2 ^ 30 then v j else (instT b B.d (invPI b B.d) (WF B Cn v ((j - 2 ^ 30) / 8))).2.getD ((j - 2 ^ 30) % 8) 0) = extF b B Cn v := funext fun j => by
    simp only [instT_eq, extF, List.getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt (j - 2 ^ 30) (show 0 < 8 by omega)), Option.map_some, Option.getD_some]
  simp only [relT, memo_eq, e, w]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, instT_eq, Bool.or_eq_true, Bool.not_eq_true']
  have g : ∀ I < 2 ^ B.d.NI, instB b B (fun k sl I => ((buckets B.d.kb (132 * 2 ^ B.d.NI) B.d.rows).getD (key B.d.kb k sl I) []).flatMap (atF B.d.kb k sl I)) I = instB b B (G B.d) I := fun I a => instB_congr fun k p s q => lookF _ a p q
  refine ⟨fun ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ => ⟨a1, a2, fun I l p r => (a3 I l p (of_decide_eq_true r).1).resolve_left (by simp [r]), fun I l => g I l ▸ a4 I l, a5⟩,
    fun R => ⟨⟨⟨⟨R.one, R.bits⟩, fun I l p _ => ?_⟩, fun I l => g I l ▸ R.glue I l⟩, R.pub⟩⟩
  cases r : isRow p; exacts [.inl rfl, .inr (R.gates I l p r)]
end CommitFirst
#print axioms CommitFirst.relT_iff
