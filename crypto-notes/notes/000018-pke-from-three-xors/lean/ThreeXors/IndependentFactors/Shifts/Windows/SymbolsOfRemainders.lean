import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.OccurringSymbols
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderWindowsAndClasses

/-! # The vertices in a remainder

Two claims of Lemma 26.63. Expanding the roots of items down to the leaves turns preliminary triples into reduced ones
(`toLeaves_reduced`). And the next pass admits all the vertices that the remainder of a batch reads
(`remainder_admitted`), because their roots either belong to the batch or were admitted before. The second claim is
checked for one gadget after another. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Ledger
variable {S : Ledger} {u : Use S.toSetting} {r : Root S.toSetting}

/-- The leaves of the trees of the items of this pass have next-pass classes. -/
theorem nextCl_of_below_item (inp : u.chain = .inp) (le : u.pass ≤ S.R) {a} {c : S.Cl}
    (h : NodeClass.Below (.item u.pass a, []) S.d₀ c) : S.NextCl u c := by
  obtain ⟨_, β⟩ := c
  obtain ⟨rfl, -, len⟩ : _ = _ ∧ _ ∧ β.length = _ := h
  refine ⟨fun _ => u.pass.lt_succ_self, fun lt => Owner.holderColor_cls_eq_some.2 ⟨le, ?_⟩, fun _ => nofun⟩
  have := S.p.le_R
  refine getElem?_colorsFrom_append.2 (.inr ⟨?_, getElem?_colorsFrom_eq_some.2 ⟨?_, Prod.ext inp ?_⟩⟩) <;>
    simp only [len, List.length_nil, Setting.d₀, Setting.R, Setting.p] at * <;> omega

/-- A next-pass class in the tree of an item is not above the leaves, so the expansion leaves it alone. -/
theorem NextCl.d₀_le {c : S.Cl} (h : S.NextCl u c) (stage : IsStage u.chain u.level) (lt : u.pass < S.R) {i a}
    (item : c.1 = .item i a) : S.d₀ ≤ c.2.length :=
  le_length_of_classColor (Owner.holderColor_cls_eq_some.1 (h.col lt)).2 item stage.ne_item

/-- Lemma 26.24(c): an admitted root is still admitted at the next pass. -/
theorem Admits.next (h : S.Admits u r) : S.Admits u.next r := by
  cases r <;> simp only [Admits, Use.next] at h ⊢ <;> grind

/-- A root that can be created only in the pass `n` exists when the pass `n + 1` begins. -/
theorem IsRoot.before_succ (h : S.IsRoot r) {n : ℕ} (pass : ∀ G i, S.IsNew G i r → i = n) : S.Before (n + 1) r := by
  obtain base | ⟨i, -, new⟩ := before_iff.1 h
  · exact base.before _
  · obtain rfl := pass _ i new
    exact .inr new

end Ledger

namespace Engine
variable {S : Engine} {u : S.Us}

/-- Expanding down to the leaves turns preliminary triples into reduced ones. It keeps the windows and the regular
multidegrees, and turns a rooted multidegree into at most 2^(d₀+1) next-pass classes. -/
theorem toLeaves_reduced {f : S.P} (h : f ∈ S.F.symbols.span (S.Preliminary u.1)) :
    S.toLeaves f ∈ S.F.symbols.span (S.ReducedTriple u.1) := by
  refine Symbols.span_induction h (by simp) (fun _ _ h h' => by simpa using add_mem h h') ?_
  rintro F G t ⟨win, cls⟩ f hf
  -- A class c is expanded by d c steps, and the windows stay the same.
  let d (c : S.Cl) : ℕ := match c.1 with | .item .. => S.d₀ - c.2.length | _ => 0
  have le (c) : d c ≤ S.d₀ := by
    unfold d
    split <;> omega
  have expand {e} (he : ∀ c ∈ t, d c ≤ e) := S.F.expandAll_mem (d := d) (T := {t})
    (fun _ e => e ▸ cls.elim (·.antichain) (·.antichain)) (fun _ e => e ▸ he) hf
  -- After the last pass nothing is asked of the multidegrees.
  obtain ge | lt := le_or_gt S.R u.1.pass
  · exact Symbols.Mon_le_span (fun _ _ => ⟨win, fun lt => absurd lt ge.not_gt⟩) (expand fun c _ => le c)
  -- Next-pass classes are not expanded, so a regular multidegree stays regular.
  have zero {c} (h : S.NextCl u.1 c) : d c = 0 := by
    unfold d
    split
    exacts [Nat.sub_eq_zero_of_le (h.d₀_le u.2.stage lt ‹_›), rfl]
  have keep {c c'} (h : S.NextCl u.1 c) (b : c.Below (d c) c') : S.NextCl u.1 c' := (zero h ▸ b).eq_of_zero ▸ h
  have ne {t' : Multiset S.Cl} (h : t.card ≤ t'.card) : t' ≠ 0 :=
    Multiset.card_pos.1 ((Multiset.card_pos.2 (cls.elim (·.ne_zero) (·.ne_zero))).trans_le h)
  obtain tidy | rooted := cls
  · refine Symbols.Mon_le_span ?_ (expand fun c hc => (zero (tidy.next c hc)).le)
    rintro t' ⟨anti, _, rfl, lo, hi, below⟩
    refine ⟨win, fun _ => ⟨ne lo, anti, hi.trans (by simpa using tidy.card_le), fun c' hc' => ?_⟩⟩
    obtain ⟨c, hc, b⟩ := below c' hc'
    exact keep (tidy.next c hc) b
  -- In a rooted multidegree, the root of an item becomes at most 2^d₀ leaves.
  · refine Symbols.Mon_le_span ?_ (expand fun c _ => le c)
    rintro t' ⟨anti, _, rfl, lo, hi, below⟩
    refine ⟨win, fun _ => ⟨ne lo, anti, ?_, fun c' hc' => ?_⟩⟩
    · calc t'.card ≤ 2 ^ (S.d₀ + 1) := hi.trans (Nat.mul_le_mul_left _ rooted.card_le)
        _ ≤ 2 ^ (S.R + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (Nat.sub_le ..))
        _ ≤ S.sN (u.1.pass + 1) := S.good.graded.sN_zero.trans (S.good.graded.sN_mono (Nat.zero_le _))
    · obtain ⟨c, hc, b⟩ := below c' hc'
      obtain next | ⟨inp, a, rfl⟩ := rooted.next c hc
      exacts [keep next b, Ledger.nextCl_of_below_item inp lt.le b]

variable (S u) in
/-- The vertices that the pass after the batch admits. -/
abbrev NextNodes : Set S.F.Node := {ν | S.Before (u.1.pass + 1) ν.1.1 ∧ S.Admits u.1.next ν.1.1}

/-- The symbol of a raw vertex reads at most that vertex. It is zero if the root is not valid. -/
theorem sym_mem_supported {ν : Node S.toSetting} {A : Set S.F.Node} (h : ∀ e : S.IsRoot ν.1, (⟨ν.1, e⟩, ν.2) ∈ A) :
    S.sym ν ∈ supported S.Tb A := by
  unfold Ledger.sym
  split_ifs with e
  exacts [X_mem_supported.2 (h e), zero_mem _]

/-- A renaming reads children of open vertices, which were admitted already, and children of its own roots. -/
theorem line_subset_nextNodes (j κ n) : (S.ren u j).Line κ n ⊆ S.NextNodes u := by
  rintro _ ⟨c, rfl | ⟨st, k, -, rfl⟩⟩
  · obtain ⟨d, e⟩ := κ.2
    obtain ⟨before, admits, -⟩ := d.2.1.node _ (List.mem_of_getElem? e)
    rw [d.2.2] at before admits
    exact ⟨before.mono (Nat.le_succ _), admits.next⟩
  · exact ⟨(S.isRoot_ren u j κ st k.1 k.2).before_succ fun _ _ e => e.1.symm, rfl, Nat.lt_succ_self _⟩

theorem lines_subset_nextNodes : (S.norm u).Lines ⊆ S.NextNodes u :=
  Set.iUnion₂_subset fun j κ => line_subset_nextNodes j κ _

/-- The roots of the normal form belong to the batch. -/
theorem pads_subset_nextNodes (y) : (S.norm u).Pads y ⊆ S.NextNodes u := by
  rintro _ ⟨⟨o, h⟩, c, -, rfl⟩
  have pass : o.1.1.1.use.pass = u.1.pass := by rw [o.1.2.2]
  have stage : (o.1.1.1.use.chain, o.1.1.1.use.level) = (u.1.chain, u.1.level) := by rw [o.1.2.2]
  exact ⟨(S.isRoot_nrm u o h).before_succ fun _ _ e => e.1.symm.trans pass, stage, Nat.lt_succ_of_le pass.le⟩

theorem pads_union_linesOf_subset_nextNodes (y) : (S.norm u).Pads y ∪ (S.norm u).LinesOf y ⊆ S.NextNodes u :=
  Set.union_subset (pads_subset_nextNodes y) fun _ ⟨_, j, _, _, h⟩ => line_subset_nextNodes j _ _ h

theorem left_mem_nextNodes (y ty) : (S.norm u).left y ty ∈ supported S.Tb (S.NextNodes u) :=
  supported_mono (pads_union_linesOf_subset_nextNodes y) (Forest.Norm.left_mem_supported y ty)

theorem right_mem_nextNodes (y ty) : (S.norm u).right y ty ∈ supported S.Tb (S.NextNodes u) :=
  supported_mono (pads_subset_nextNodes y) (Forest.Norm.right_mem_supported y ty)

/-- The planted roots belong to the batch. -/
theorem keys_mem_nextNodes (ty e a y) : S.keys u ty e a y ∈ supported S.Tb (S.NextNodes u) :=
  sum_mem fun _ _ => sym_mem_supported fun h => ⟨h.before_succ nofun, .inl ⟨rfl, Nat.lt_succ_self _⟩⟩

theorem cross_mem_nextNodes (π) : S.cross u π ∈ supported S.Tb (S.NextNodes u) := by
  refine sum_mem fun ty _ => sum_mem fun y _ => sum_mem fun y' _ => ?_
  have keys (e e') := mul_mem (keys_mem_nextNodes ty e false y) (keys_mem_nextNodes ty e' true y')
  unfold crossAt
  split
  · exact ite_mem.2 ⟨fun _ => keys 0 0, fun _ => zero_mem _⟩
  · exact sum_mem fun e _ => sum_mem fun e' _ => ite_mem.2 ⟨fun _ => keys e e', fun _ => zero_mem _⟩
  · exact zero_mem _

/-- The data were admitted already. -/
theorem dataOf_mem_nextNodes {A : S.Ent → S.P} (hA : ∀ x, A x ∈ S.Sp x) (d) :
    S.dataOf A u d ∈ supported S.Tb (S.NextNodes u) := by
  have : S.dataOf A u d ∈ S.admitted d.1.1.use := (Submodule.mem_inf.1 (hA (.inl ⟨d.1, d.2.1⟩))).1
  rw [d.2.2] at this
  exact supported_mono (t := S.NextNodes u) (fun _ h => ⟨h.1.mono (Nat.le_succ _), h.2.next⟩) this

/-- The roots of the posts of the shares belong to the batch. -/
theorem cp_mem_nextNodes (u : S.In) (ty o c β) : (S.cp u ty o c, β) ∈ S.NextNodes u.1 :=
  ⟨(S.isRoot_cp u ty o.1 o.2 c).before_succ nofun, rfl, Nat.lt_succ_self _⟩

end Engine

namespace Print
open Engine
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey)

/-- The roots of the sharing belong to the batch. -/
theorem put_mem_nextNodes (u : S.In) (ty y f) : put u ty y f ∈ supported S.Tb (S.NextNodes u.1) := by
  refine aeval_mem_supported_of_forall (fun _ => sym_mem_supported fun h => ?_) f
  exact ⟨h.before_succ nofun, rfl, Nat.lt_succ_self _⟩

theorem shRest_mem_nextNodes (u : S.In) (ty y) : μ.shRest κ u ty y ∈ supported S.Tb (S.NextNodes u.1) :=
  have letter : ∀ l, μ.shLetter κ u ty l ∈ supported S.Tb (S.NextNodes u.1) :=
    Sharing.post_mem (left_mem_nextNodes · ty) (right_mem_nextNodes · ty) (fun _ => put_mem_nextNodes u ty _ _)
      (fun _ _ => put_mem_nextNodes u ty _ _) fun _ _ => put_mem_nextNodes u ty _ _
  add_mem (add_mem (add_mem (mul_mem (left_mem_nextNodes y ty) (right_mem_nextNodes y ty))
    (sum_mem fun _ _ => mul_mem (put_mem_nextNodes u ty _ _) (C_mem_supported _)))
    (mul_mem (letter _) (right_mem_nextNodes y ty))) (sum_mem fun _ _ => mul_mem (letter _) (C_mem_supported _))

theorem inRest_mem_nextNodes (u : S.In) (y) : μ.inRest κ u y ∈ supported S.Tb (S.NextNodes u.1) := by
  refine add_mem (sum_mem fun ty _ => add_mem (μ.shRest_mem_nextNodes κ u ty y) (sum_mem fun j _ =>
    mul_mem (Post.foreign_mem_supported (fun o => add_mem (put_mem_nextNodes u ty _ _) ?_) _) (C_mem_supported _)))
    (sum_mem fun e _ => Forest.openRest_mem_supported (fun _ _ _ => cp_mem_nextNodes ..) fun _ _ => C_mem_supported _)
  refine supported_mono ?_ (S.F.rootsOpened_mem_supported _)
  rintro _ ⟨c, _, rfl⟩
  exact cp_mem_nextNodes ..

theorem out_mem_nextNodes (u : S.Us) (ty e a y) : μ.out κ u ty e a y ∈ supported S.Tb (S.NextNodes u) := by
  unfold out
  split_ifs with inp
  · cases a
    exacts [Forest.openLeft_mem_supported (fun _ _ _ => cp_mem_nextNodes ⟨u, inp⟩ ..) (fun _ _ => C_mem_supported _) ty,
      Forest.openRight_mem_supported (fun _ _ _ => cp_mem_nextNodes ⟨u, inp⟩ ..) ty]
  · cases a
    exacts [left_mem_nextNodes y ty, right_mem_nextNodes y ty]
  · exact zero_mem _

theorem tgRest_mem_nextNodes (u : S.Us) (y) : μ.tgRest κ u y ∈ supported S.Tb (S.NextNodes u) := by
  refine add_mem (add_mem
    (supported_mono (pads_union_linesOf_subset_nextNodes y) (Forest.Norm.restOpen_mem_supported y)) ?_)
    (sum_mem fun ty _ => sum_mem fun e _ => Rekey.rest_mem_supported (μ.out_mem_nextNodes κ u ty e false)
      (μ.out_mem_nextNodes κ u ty e true) (keys_mem_nextNodes ty e false) (keys_mem_nextNodes ty e true) y)
  split_ifs with inp
  exacts [μ.inRest_mem_nextNodes κ ⟨u, inp⟩ y, zero_mem _]

/-- **Lemma 26.63, admitted roots.** The remainder of a batch is admitted at the next pass. -/
theorem remainder_admitted (u : S.Us) {A : S.Ent → S.P} (hA : ∀ x, A x ∈ S.Sp x) (π) :
    μ.rest κ u (S.dataOf A u) π ∈ S.admitted u.1.next :=
  S.F.expandAll_mem_supported _ (p := fun r => S.Before (u.1.pass + 1) r.1 ∧ S.Admits u.1.next r.1) <|
    add_mem (add_mem (sum_mem fun d _ => supported_mono
      (Set.union_subset (Set.union_subset subset_rfl lines_subset_nextNodes) (Set.iUnion_subset pads_subset_nextNodes))
      (Forest.Norm.rest_mem_supported (fun d _ => dataOf_mem_nextNodes hA d) d))
      (sum_mem fun y _ => μ.tgRest_mem_nextNodes κ u y)) (cross_mem_nextNodes π)

end Print

end Pke.IndependentFactors.Shift
