import NextBlock.Code.HeldItems
import Acceptance.AcceptanceProofs.HonestFront
import NextBlock.Proofs.MaskedGroupStrings
/-! Held items; the sites of a list. -/
set_option linter.deprecated false
namespace ByteValidator
open SealFront
/-- Item i is made on the files of its step, and h is what the prover holds of it. -/
def HeldAs (f0 : Files Lib) (i : Item) (h : Held) : Prop := (i.st.step ≤ f0.x.two.toNat ∧ (f0.on i.st.step).Full) ∧ (h.x = i.st ∧ h.co = i.co) ∧
  ∃ e, MadeByStrings (f0.on i.st.step) i h.b e ∧ (i.pair → h.y = e.reply (apPlaces (i.ac.drop 1232)))
attribute [local irreducible] SealFront.covers Files.W Prog.wf Tables.okW
theorem SealFront.sites_sum {ι : Type} (zs : List (Prog × Array ι)) {N} (h : ∀ z ∈ zs, 0 < z.2.size → z.1.P.ncall ≤ 64 * N) : sites (groups zs) ≤ 64 * N * (zs.map (·.2.size)).sum := by
  have a : ((List.map (fun z => (⟨z.1, z.2, 0⟩ : Grp ι)) (zs.filter (0 < ·.2.size))).map (·.len)).sum ≤ 64 * N * (zs.map (·.2.size)).sum := by
    induction zs with
    | nil => exact le_rfl
    | cons z l i =>
      have := i fun z m => h z (.tail _ m)
      rw [List.filter_cons, List.map_cons, List.sum_cons, Nat.mul_add]
      split
      · have := h z (.head _) (of_decide_eq_true ‹_›)
        have : (⟨z.1, z.2, 0⟩ : Grp ι).len ≤ 64 * N * z.2.size := (Nat.mul_le_mul_left _ (by unfold Grp.s; dsimp only; split <;> omega)).trans_eq (Nat.mul_comm _ _)
        rw [List.map_cons, List.map_cons, List.sum_cons]; omega
      · omega
  refine le_trans ?_ a
  unfold groups
  dsimp only
  generalize List.map _ (zs.filter _) = x
  have t : ∀ x : List (Grp ι), ((x.filter (·.bat == true)).map (·.len)).sum + ((x.filter (·.bat == false)).map (·.len)).sum = (x.map (·.len)).sum := fun x => by
    induction x with
    | nil => rfl
    | cons g l i => cases e : g.bat <;> simp only [List.filter_cons, e, List.map_cons, List.sum_cons, ← i] <;> simp <;> omega
  refine maxL_le (List.forall_mem_map.2 (List.forall_mem_map.2 fun ⟨g, k⟩ m => ?_))
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 m)
  have s : (((x.take k).filter (·.bat == x[k].bat)).map (·.len)).sum + x[k].len ≤ ((x.filter (·.bat == x[k].bat)).map (·.len)).sum :=
    le_trans (by rw [List.take_succ_eq_append_getElem l, List.filter_append, List.map_append, List.sum_append]; simp)
      ((((List.take_sublist (k + 1) x).filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _)
  have := t x
  change _ + x[k].len ≤ _
  cases e : x[k].bat <;> simp only [e, if_true, Bool.false_eq_true, if_false] at s ⊢ <;> omega
/-- A list takes at most 4,096 sites an item. -/
theorem sites_le {f0 : Files Lib} {l : List Item} (h : ∀ i ∈ l, (f0.on i.st.step).Full) : sites (f0.groups l) ≤ 4096 * l.length := by
  refine (sites_sum _ (N := 64) fun z m n => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · obtain ⟨s, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨i, v⟩ := Array.exists_mem_of_size_pos n
    have v : i ∈ l.filter (·.st.step = s) := by rcases List.mem_pair.1 m with rfl | rfl <;> exact (List.mem_filter.1 (List.mem_toArray.1 v)).1
    have x := (of_decide_eq_true (List.mem_filter.1 v).2 ▸ h i (List.mem_filter.1 v).1 : (f0.on s).Full).1.2
    simp only [Files.fixedCoins, PFile.fixedLaid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, if_true, Bool.false_eq_true, if_false] at x
    rcases List.mem_pair.1 m with rfl | rfl <;> dsimp only <;> omega
  · clear h
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.size_toArray]
    induction l with
    | nil => exact le_rfl
    | cons i l k => by_cases i.st.step = 0 <;> by_cases i.st.step = 1 <;> cases e : i.pair <;> simp only [List.filter_cons, *] <;> simp [e] at k ⊢ <;> omega
end ByteValidator
#print axioms ByteValidator.sites_le
