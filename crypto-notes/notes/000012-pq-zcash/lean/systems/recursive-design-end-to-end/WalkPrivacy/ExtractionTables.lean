import WalkPrivacy.ExtractionTableDefs
import WalkPrivacy.StrayFormLemma
/-! In abstract form: from the extraction condition and Rw, table by table, to Ext.R, the premise of stray_forms. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open WalkPrivacy
open PrunedLedger (Params Scheme Pair Form WForm Hash)
variable {U : ℕ} (P : Params) (S : Scheme ℕ) (H : Hash ℕ) {Tau Td Bk Pb Tbl Op Ev Brk C Hd : Type}

theorem down_ends {c : TableRule U Tau Td Bk Pb Tbl Op Ev Brk} {Fn chk} (r : c.Rw P S H Fn chk) (τ i) (l : List Tbl) :
    ∀ k, c.Later τ l → (∃ t ∈ l, c.Sat τ k.1.1 t) → c.Opens τ k.1.1 k.1.2 → c.Has k.1.2 i k.2 →
      c.Ends P S H Fn τ i (c.down τ i l k) := by
  induction l with
  | nil => rintro k - ⟨t, m, -⟩; cases m
  | cons t l ih =>
    intro k g ⟨t', m, s⟩ o a
    rw [TableRule.down]
    split_ifs with x y
    · have := r.app τ _ t i k.2 x (y ▸ a)
      rcases e : c.step t i k.2 with k' | z <;> rw [e] at this
      exacts [ih k' g.2 (g.1 _ this.1) (r.kids τ _ t x _ this.1) this.2, this]
    · exact (r.bind τ _ _ _ (r.own τ _ t x) o).resolve_left y
    · exact ih k g.2 ⟨t', (List.mem_cons.1 m).resolve_left fun e => x (e ▸ s), s⟩ o a

variable {Q : ℕ} {Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type} (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
/-- From the extraction condition and Rw: witnesses for all cells, a break or a preimage of τ -/
theorem descent_extract (c : TableRule U Tau Td Bk Pb Tbl Op Ev Brk) (r : c.Rw P S H w.Fn w.chk)
    (e : C → (Fin U → ℕ × ℕ) → List (Option ℕ) → List Tbl) : (c.ext P H e).R P S H w := by
  intro τ m o l Y g k y n
  have d := fun i a => have x := r.check τ m o Y k y n
    down_ends P S H r τ i l (_, _) g.2 g.1 x.1 (x.2 i a)
  simp only [TableRule.ext, TableRule.dec]
  rcases f : (itemsOf P H Y).findSome? _ with _ | z
  · have f := fun j (hj : j < Y.eff.c) i (a : i ∈ [itemV P Y j, itemS H Y j]) =>
      have b := List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, a⟩
      And.intro (d i b) (List.findSome?_eq_none_iff.1 f i b)
    refine ⟨rfl, fun j hj => ?_, fun j hj => ?_⟩
    · have := f j hj _ (.head _)
      simp only [PrunedLedger.WForm.v, List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
      generalize c.down τ _ l _ = z at this
      rcases z with (z | z) | z
      exacts [this.1, this.1.elim, nomatch this.2]
    · have := f j hj _ (.tail _ (.head _))
      simp only [PrunedLedger.WForm.s, List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
      generalize c.down τ _ l _ = z at this
      rcases z with (z | z) | z
      exacts [this.1.elim, this.1, nomatch this.2]
  · obtain ⟨i, a, b⟩ := List.exists_of_findSome?_eq_some f
    have := d i a
    rw [Sum.getRight?_eq_some_iff.1 b] at this
    cases z <;> exact this

variable (G : List Item → Hd) (Fn : Td → Tau)
/-- the toy cycle meets Rw for every header hash, and a form of one cell with witnesses has a list as Good asks,
whose first member has two slots; such forms exist -/
theorem rec_instance (chk) : let c := toyTableRule (U := U) (Bk := Bk) P S H G Fn
    c.Rw P S H Fn chk ∧ (∀ τ o p ℓ fee (W : WForm), W.eff.c = 1 → Wits P S H W →
      let a := itemV P W.toForm 0; let b := itemS H W.toForm 0
      c.Good τ (.release p [[W.toForm]] ℓ fee) o W.toForm
        [.join false [a] false [b], .leaf b (.inr (W.s 0)), .leaf a (.inl (W.v 0))]) ∧
    ∃ W : WForm, W.eff.c = 1 ∧ W.pairs ≠ [] ∧ Wits PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S PrunedLedger.ToySizeRuns.H W := by
  refine ⟨⟨fun _ _ _ => And.left, ?_, fun _ _ _ _ a b => or_iff_not_imp_left.2 fun n => ⟨n, a.symm.trans b⟩, ?_,
    fun _ _ _ Y _ y _ => ⟨rfl, fun i a => List.mem_flatMap.2 ⟨Y, y, a⟩⟩⟩, fun τ o p ℓ fee W n v => ?_,
    _, ?_, ?_, (stray_form_tests false).1.v.2 trivial, (stray_form_tests false).1.sg.2 trivial⟩
  · rintro τ p (_ | _ | _) - k m <;> simp only [toyTableRule, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> rfl
  · rintro τ p (_ | _ | ⟨a, o, a', o'⟩) i e s m
    · cases List.mem_singleton.1 m; exact s.2.2
    · exact s.2.2
    · simp only [toyTableRule, Sum.elim_inl]
      split_ifs with x
      exacts [⟨.head _, x⟩, ⟨.tail _ (.head _), (List.mem_append.1 m).resolve_left x⟩]
  · refine ⟨⟨_, .head _, congrArg G ?_, rfl⟩, List.forall_mem_cons.2
      ⟨⟨_, .tail _ (.head _), rfl, rfl, v.1 0 (by omega)⟩, List.forall_mem_singleton.2
        ⟨_, .head _, rfl, rfl, v.2 0 (by omega)⟩⟩, nofun, nofun, trivial⟩
    simp [allItems, PrunedLedger.Pair.chains, itemsOf, n, Tt.out]
  · decide +kernel
  · exact ((stray_form_tests false).1.st.2 trivial).1

/-- "Later" is needed.  Two tables that name themselves meet all of Good but the order, for any move; while for a form
whose fee exceeds M, with no collision and no preimage, no list meets Good. -/
theorem later_needed (τ) (m : Pair U) (o : Bk) (Y) : let c := toyTableRule P S H G w.Fn
    (let l := [Tt.join true (allItems P H m) true [], .join true [] true []]
      ∀ k ∈ c.stamp τ m o Y :: l.flatMap c.slots, ∃ t ∈ l, c.Sat τ k.1 t) ∧
    (G.Injective → (∀ td, w.Fn td ≠ τ) → w.chk τ m o → Y ∈ m.chains.flatten.flatten → Y.pairs ≠ [] → 0 < Y.eff.c →
      P.M < Y.fee → ∀ l, ¬ c.Good τ m o Y l) := by
  refine ⟨by simp [toyTableRule, Tt.out], fun g n k y p a b l q => ?_⟩
  have := descent_extract P S H w _ (rec_instance P S H G w.Fn w.chk).1 (fun (_ : Unit) _ _ => l) τ m o l Y q k y p
  split at this
  · obtain ⟨rfl, v, -⟩ := this
    have := (v _ (Nat.sub_lt a one_pos)).2.2.2.1.2.2 (_, _) (if_pos (by omega))
    omega
  · exact this.1 (g this.2)
  · exact n _ this
end WalkPrivacy.WalkResults
