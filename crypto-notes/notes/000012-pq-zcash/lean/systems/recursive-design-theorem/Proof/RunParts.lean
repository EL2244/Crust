import Proof.RunInterface
import Proof.NodeInterfaces
import Proof.InnerInterfaces
/-! What a run gives; sizes; the parts of mkR. -/
set_option linter.deprecated false
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows CompiledCircuits CompiledCircuits.Cfg List
theorem par_all {α} {f : α → Bool} {l : List α} : (LedgerRules.BackendDecider.par f l.toArray).all id = true ↔ ∀ x ∈ l, f x = true := by simp [LedgerRules.BackendDecider.par, Task.spawn]
variable {c : Cfg} {κ : W}
attribute [local irreducible] nodeR checkBlock LedgerRules.BackendDecider.hsh in
theorem ran : ∀ (bs : List (List Str)) {s}, bs.foldlM (block c κ) ⟨(genesis (opsR c) (dial c).P (hsR c), (lane0 (dial c).P).init), [], []⟩ = some s → Ran c κ bs s := fun bs => by
  induction bs using reverseRecOn with
  | nil => rintro _ ⟨⟩; exact ⟨.nil, fun _ _ u => (nomatch eq_nil_of_suffix_nil u), nofun, rfl⟩
  | append_singleton bs b ih =>
    intro s h; rw [foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨t, h, k⟩ := h; have i := ih h
    simp only [foldlM_cons, foldlM_nil, bind_pure] at k; obtain ⟨⟨s', p, ms⟩, e, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨⟨l, -, -, g⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
    have x : ∀ {ε α} {x : Except ε α} {y}, x.toOption = some y → x = .ok y := fun {_ _ x _} => by cases x <;> simp [Except.toOption]
    refine ⟨i.node.cons (check_evs ((checkBlock_ok ..).1 (x e)).1).1, fun _ r u => (suffix_cons_iff.1 u).elim (fun e y m => ?_) fun u y m => (i.all _ r u y m).imp fun _ => mem_append_left _,
      forall_mem_append.2 ⟨fun q m => (i.each q m).imp_left fun ⟨l, r, u, v⟩ => ⟨l, r, u.trans (suffix_cons ..), v⟩, forall_mem_map.2 fun q m => ⟨⟨_, _, suffix_refl _, rfl, (of_mem_zip m).1⟩, (Bool.and_eq_true_iff.1 (all_eq_true.1 g q m)).2⟩⟩, ?_⟩
    · cases e; obtain ⟨j, u, rfl⟩ := getElem_of_mem m; exact ⟨(b.drop 3)[j]'(l ▸ u), mem_append_right _ (mem_map_of_mem (mem_iff_getElem.2 ⟨j, by rw [length_zip, l, Nat.min_self]; exact u, getElem_zip ..⟩))⟩
    · rw [map_append, i.proofs, map_map, flatMap_append, flatMap_singleton]; exact congrArg _ (map_snd_zip l.le)
attribute [local irreducible] dec keyOf adv ldB msgs spell rootOk callsN rootH root limbs Led.Ok cutB block
theorem run_sp {pk c fl ad bs r} (h : r ∈ runR pk c fl ad bs) : (cutB fl = true ∧ ∃ A ∈ adv (dec fl) ad, ldB pk c (keyOf fl) (dec fl) A = true) ∧ r ∈ chain pk c (keyOf fl) (dec fl) bs := by
  simpa only [runR, Option.mem_def, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.any_eq_true] using h
theorem runOk : RunOk := fun pk c fl ad bs r h => by
  obtain ⟨⟨a, A, b, d⟩, h⟩ := run_sp h; obtain ⟨s, e, k⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨⟨o, g, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; have i := ran bs e
  refine ⟨a, A, b, d, s, i, o, fun q m => ⟨par_all.1 g _ (mem_map_of_mem m), fun _ u => mem_append_left _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, u⟩),
    fun _ u => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨_, m, u⟩))⟩, ?_, fun _ u => mem_append_right _ (mem_append_right _ u), rfl⟩
  rw [← i.proofs, zipWith_map, zipWith_self]; rfl
theorem fun_arr (v : List U) : (v.toArray.getD · 0) = (v.getD · 0) := funext fun i => by simp
variable (pk : W)
attribute [local irreducible] kidsN kidsI moreI moreN rowsN rowsI lanesI accN accI codeN codeI passN passI
theorem coded : Coded (mkR pk) := fun _ h => ⟨if_pos h, if_pos h⟩
theorem noded (k : CodeK) : Noded (mkR pk) := ⟨fun _ _ _ _ h => if_pos h, fun _ _ h => if_pos h, fun _ _ _ a b => Bool.and_eq_true_iff.2 ⟨decide_eq_true a, decide_eq_true b⟩,
  fun fl ad i v A a h => by simp only [mkR, Option.mem_def.1 a, Option.elim, h, if_true, fun_arr]; exact subset_append_left ..,
  fun i m s => (k i m s).trans_eq (by have : (kd i).1 < 192 := by clear s; revert i; decide
                                      simp only [mkR, this, if_true])⟩
theorem inned : Inned pk (mkR pk) := ⟨fun _ _ _ _ h => if_neg h, rfl, fun i h => ⟨if_neg h.not_gt, fun _ => if_neg h.not_gt,
  fun _ _ _ => by simp only [mkR, show ¬ i.1 < 66 by omega, if_false, fun_arr], fun _ e => if_neg (e ▸ h.not_gt)⟩⟩
theorem shortLists (n : ShortListsN) (b : ShortListsI pk) : ShortLists (mkR pk) := ⟨fun c fl ad bs r h => by
  obtain ⟨s, -, k⟩ := Option.bind_eq_some_iff.1 (run_sp h).2; obtain ⟨⟨-, -, g⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
  exact ⟨forall_mem_map.2 fun _ _ => by unfold root; exact le_refl 16, g⟩, fun fl ad i v => by
  have x := fun A => n (dec fl) A i (v.toArray.getD · 0); have y := fun A => b A i i (v.toArray.getD · 0); obtain ⟨A, a⟩ : ∃ A, adv (dec fl) ad = some A := by unfold adv; exact ⟨_, rfl⟩
  have x := x A; have y := y A; simp only [mkR, a, Option.elim]
  refine ⟨?_, ?_, length_take_le .., y.2.2.1, ?_⟩ <;> split <;> simp only [flatten_append, length_append, flatten_nil, length_nil, x.2.2, y.2.2.2] <;> omega⟩
end ReadStatement
