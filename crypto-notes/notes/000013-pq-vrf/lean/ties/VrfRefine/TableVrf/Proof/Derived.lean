import VrfRefine.TableVrf.Statement.Derived
import VrfRefine.TableVrf.Proof.LotteryOwner
/-! Comparisons and copies. -/
namespace VrfRefine.TableVrf
open Classical Aeneas Aeneas.Std Result Rust table_vrf lottery
variable {T : Type}
/-- The answer to whether p holds. -/
noncomputable def whether (p : Prop) : Result Bool := ok (decide p)
theorem whether_of {p q : Prop} [Decidable p] (h : p ↔ q) : ok (decide p) = whether q := congrArg ok (decide_eq_decide.2 h)
theorem whether_and {p q r : Prop} {c : Result Bool} (h : c = whether q) (e : p ∧ q ↔ r) :
    (whether p >>= fun b => if b then c else ok false) = whether r := by
  by_cases u : p <;> simp [whether, h, u, ← e]
theorem compares_of {I : core.cmp.PartialEq T T} {R : T → T → Prop} (h : ∀ a b, I.eq a b = whether (R a b))
    (n : ∀ a b, I.ne a b = core.cmp.PartialEq.ne.trait_default I a b := by exact fun _ _ => rfl) : Compares I R := fun a b => by
  rw [n, ne_of_eq _ (h a b), h]; simp [whether]
theorem all_eq (f : T → T → Result Bool) (h : ∀ a b, f a b = whether (a = b)) (l m : List T) (e : l.length = m.length) :
    List.allM (fun (x, y) => f x y) (l.zip m) = whether (l = m) := by
  induction l generalizing m with
  | nil => cases m; exacts [by simp [whether]; rfl, by simp at e]
  | cons a l ih =>
    cases m with
    | nil => simp at e
    | cons b m =>
      rw [List.zip_cons_cons, List.allM, ih m (by simpa using e)]
      by_cases c : a = b
      · simp [h, c, whether]
      · simp [h, c, whether]; rfl
theorem array_eq {n : Usize} (I : core.cmp.PartialEq T T) (h : ∀ a b, I.ne a b = whether (a ≠ b)) (a b : Array T n) :
    core.array.equality.PartialEqArray.eq I a b = whether (a = b) := by
  have := all_eq (fun x y => do let b ← I.ne x y; ok (¬ b)) (fun x y => by simp [h, whether]) a.val b.val (by simp)
  rw [core.array.equality.PartialEqArray.eq, if_pos (by simp), this]
  exact congrArg whether (propext ⟨Aeneas.Std.Array.ext _ _, fun e => by rw [e]⟩)
theorem words_eq {n : Usize} (a b : Words n) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = whether (a = b) :=
  array_eq core.cmp.PartialEqU32 (fun x y => by simp [whether]) a b
theorem node_same (a b : node.Node U32) :
    node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 a b = whether (a = b) := words_eq a b
theorem path_eq (a b : merkle.Path) : merkle.Path.Insts.CoreCmpPartialEqPath.eq a b = whether (a = b) := by
  have v : a.val = b.val ↔ a = b := ⟨alloc.vec.Vec.ext _ _, fun e => by rw [e]⟩
  rw [merkle.Path.Insts.CoreCmpPartialEqPath.eq, alloc.vec.partial_eq.PartialEqVec.eq]
  split
  · rename_i e
    exact (all_eq _ node_same a.val b.val e).trans (congrArg whether (propext v))
  · rename_i e
    exact whether_of (p := False) ⟨False.elim, fun u => e (by rw [u])⟩
theorem opening_eq (a b : chains.Opening) : chains.Opening.Insts.CoreCmpPartialEqOpening.eq a b = whether (a = b) := by
  rw [chains.Opening.Insts.CoreCmpPartialEqOpening.eq, node_same]
  exact whether_and (path_eq ..) (by cases a; cases b; simp)
theorem layout_eq (a b) : chain_tree.Layout.Insts.CoreCmpPartialEqLayout.eq a b = whether (a = b) := by
  cases a <;> cases b <;> exact whether_of (by simp [read_discriminant, chain_tree.Layout.read_discriminant])
theorem account_eq (a b) : draw.Account.Insts.CoreCmpPartialEqAccount.eq a b = whether (a = b) :=
  array_eq core.cmp.PartialEqU8 (fun x y => by simp [whether]) a b
theorem shape_eq (a b) : terms.Shape.Insts.CoreCmpPartialEqShape.eq a b = whether (a = b) := by
  cases a; cases b
  simp only [terms.Shape.Insts.CoreCmpPartialEqShape.eq, terms.Shape.mk.injEq, whether]
  split_ifs <;> simp_all
theorem rate_eq (a b) : terms.Rate.Insts.CoreCmpPartialEqRate.eq a b = whether (SameRate a b) := by
  obtain ⟨⟨x, y⟩, e, hx, hy⟩ := WP.spec_imp_exists (Lottery.divide_spec a b)
  rw [terms.Rate.Insts.CoreCmpPartialEqRate.eq, e, bind_tc_ok]
  exact whether_of (by rw [SameRate, ← hx, ← hy, UScalar.eq_equiv])
theorem terms_eq (a b) : terms.Terms.Insts.CoreCmpPartialEqTerms.eq a b = whether (SameTerms a b) := by
  rw [terms.Terms.Insts.CoreCmpPartialEqTerms.eq, shape_eq]
  exact whether_and (rate_eq ..) .rfl
theorem equalities : Equalities := by
  refine ⟨compares_of fun a b => whether_of .rfl, compares_of node_same, compares_of fun a b => ?_, compares_of fun a b => ?_,
    compares_of layout_eq, compares_of fun a b => ?_, compares_of opening_eq, compares_of account_eq, compares_of shape_eq,
    compares_of opening_eq, compares_of rate_eq, compares_of terms_eq, compares_of fun a b => ?_, fun a b => ⟨rfl, bind_tc_ok ..⟩⟩
  · show table.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq a b = _
    rw [table.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq, words_eq]
    exact whether_and (node_same ..) (by cases a; cases b; simp)
  · show table.Proof.Insts.CoreCmpPartialEqProof.eq a b = _
    rw [table.Proof.Insts.CoreCmpPartialEqProof.eq, words_eq]
    exact whether_and (path_eq ..) (by cases a; cases b; simp)
  · show chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq a b = _
    rw [chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq, node_same]
    exact whether_and (layout_eq ..) (by cases a; cases b; simp)
  · show verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq a b = _
    rw [verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq, node_same, terms_eq]
    exact whether_and (whether_and (account_eq ..) .rfl) .rfl
theorem clones : Clones := by
  have o (p) : chains.Opening.Insts.CoreCloneClone.clone p = ok p :=
    (then_ok _).symm.trans (Lottery.ticket_clone p)
  have w {n} (x : Words n) : core.array.CloneArray.clone core.clone.CloneU32 x = ok x := by
    obtain ⟨a', e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 x fun _ _ => rfl)
    exact e
  have p (x) : merkle.Path.Insts.CoreCloneClone.clone x = ok x := by
    have := o ⟨.repeat 8#usize 0#u32, x⟩
    simp only [chains.Opening.Insts.CoreCloneClone.clone, node.Node.Insts.CoreCloneClone.clone, w, bind_tc_ok] at this
    cases e : merkle.Path.Insts.CoreCloneClone.clone x <;> simp_all
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a => ?_, fun _ => rfl, fun _ => rfl, fun a => ?_, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, Lottery.ticket_clone, fun a => ?_⟩
  · simp [table.Proof.Insts.CoreCloneClone.clone, w, p]
  · simp [chain_tree.Proof.Insts.CoreCloneClone.clone, o]
  · simp [owner.Candidate.Insts.CoreCloneClone.clone, Lottery.ticket_clone, terms.Terms.Insts.CoreCloneClone.clone,
      types.Slot.Insts.CoreCloneClone.clone, types.Output.Insts.CoreCloneClone.clone]
end VrfRefine.TableVrf
