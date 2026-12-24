import Join.BlockTests
/-! Trees: join, merge (given the merger's proof), cut. Statements are never changed. These results do not cover the verifier's other tests, or that the merger's proof exists. -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Gb : Type} {tb tb' : Table S.Qry S.Ans Gb}
/-- The node with record rc over the trees ks c. -/
def nest (rc : S.Rec) (ks : S.Sl → Option (List S.Occ)) : S.Occ :=
  .mk rc (fun c => (ks c).map (·.length)) fun c j => ((ks c).getD []).getD j (.mk rc (fun _ => none) fun _ => Fin.elim0)
theorem nest_kid {rc : S.Rec} {ks c l} (e : ks c = some l) : (nest rc ks).content c = some (l.map (·.rc)) ∧
    ∀ o ∈ l, ∀ t p, Placed t (nest rc ks) p → ∃ p, Placed t o p := by
  refine ⟨?_, fun o ho t p h => ?_⟩
  · simp only [nest, Occ.content]
    rw [show List.ofFn _ = l.map (·.rc) from List.ext_getElem (by simp [e]) fun i _ h => by simp [e], e]; rfl
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    have := Placed.kid c ⟨j, by simpa [e]⟩ h
    simp only [e, Option.getD_some, List.getD_eq_getElem _ _ hj] at this
    exact ⟨_, this⟩
theorem placed_of {t t' : List (S.Occ × S.Body)} (h : ∀ z ∈ t, ∃ p, Placed t' z.1 p) {o p} (a : Placed t o p) : ∃ p, Placed t' o p := by
  induction a with
  | top m => exact h _ m
  | kid c j _ ih => exact ih.elim fun _ x => ⟨_, .kid c j x⟩
theorem AccT.mono (le : ∀ q a, tb q = some a → tb' q = some a) {o : S.Occ} (h : AccT tb o) : AccT tb' o :=
  h.imp fun _ x => ⟨fun e he => le _ _ (x.1 e he), x.2⟩
theorem accT_all (t : List S.Occ) (h : ∀ o ∈ t, AccT tb o) :
    ∃ L : List (S.Ask × S.Ans), (∀ e ∈ L, tb e.1.1 = some (none, e.2)) ∧ ∀ o ∈ t, Acc L o := by
  induction t with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons o t ih =>
    obtain ⟨L, a, b⟩ := ih fun o m => h o (List.mem_cons_of_mem _ m)
    obtain ⟨L', a', b'⟩ := h o List.mem_cons_self
    exact ⟨L' ++ L, List.forall_mem_append.mpr ⟨a', a⟩, List.forall_mem_cons.mpr ⟨acc_mono (fun _ m _ x => ⟨m, by simp [x]⟩) _ b',
      fun o m => acc_mono (fun _ m _ x => ⟨m, by simp [x]⟩) _ (b o m)⟩⟩
section
variable (keep : List S.Rec → Prop)
/-- A kept content stands at or below o. -/
def Has : S.Occ → Prop
  | .mk rc cnt kid => ∃ c, (∃ R, (Occ.mk rc cnt kid).content c = some R ∧ keep R) ∨ ∃ j, Has (kid c j)
/-- Cut every node slot that neither holds a kept content nor has one below. -/
noncomputable def prune : S.Occ → S.Occ
  | .mk rc cnt kid => .mk rc (fun c => if S.leaf rc.id ∨ (∃ R, (Occ.mk rc cnt kid).content c = some R ∧ keep R) ∨ ∃ j, Has keep (kid c j)
      then cnt c else none) fun c j => prune (kid c (j.castLE (by split_ifs <;> simp)))
theorem prune_cut (o : S.Occ) : Cut o (prune keep o) := by
  induction o with
  | mk rc cnt kid ih =>
    refine .mk (fun c => ?_) fun c j j' e => ?_
    · split_ifs with h; exacts [.inl rfl, .inr ⟨rfl, fun l => h (.inl l)⟩]
    · obtain rfl : j = j'.castLE (by split_ifs <;> simp) := Fin.ext e
      exact ih _ _
variable {keep}
theorem prune_keeps {o : S.Occ} {c R} (e : o.content c = some R) (k : keep R) : (prune keep o).content c = some R := by
  obtain ⟨rc, cnt, kid⟩ := o
  have same : ∀ {cnt' kid'}, Cut (.mk rc cnt kid) (.mk rc cnt' kid') → cnt' c = cnt c → (Occ.mk rc cnt' kid').content c = some R := by
    rintro cnt' kid' ⟨-, h2⟩ x
    have : (List.ofFn fun j => (kid' c j).rc) = List.ofFn fun j => (kid c j).rc :=
      List.ext_getElem (by simp [x]) fun i _ _ => by simp only [List.getElem_ofFn]; exact (h2 c _ _ (by rfl)).rc
    simp only [← e, Occ.content, this]
    exact congrArg (Option.map _) x
  exact same (prune_cut keep _) (if_pos (.inr (.inl ⟨R, e, k⟩)))
theorem prune_placed {t : List (S.Occ × S.Body)} {o p} (a : Placed t o p) (h : Has keep o) : ∃ z ∈ t, Has keep z.1 ∧
    (∃ p, Placed [z] o p) ∧ ∃ p, Placed [(prune keep z.1, z.2)] (prune keep o) p := by
  induction a with
  | top m => exact ⟨_, m, h, ⟨_, .top List.mem_cons_self⟩, _, .top List.mem_cons_self⟩
  | kid c j _ ih =>
    obtain ⟨z, m, hz, ⟨_, x⟩, _, y⟩ := ih ⟨c, .inr ⟨j, h⟩⟩
    exact ⟨z, m, hz, ⟨_, .kid c j x⟩, _, .kid c ⟨j, by rw [if_pos (.inr (.inr ⟨j, h⟩))]; exact j.2⟩ y⟩
end

/-- What stays of an item that a node takes in: a full item leaves its head. -/
def Ent.up : Ent F → Option (Ent F)
  | .full z _ => some (.head z.1.rc (F.hd z.1.rc.id z.2.y z.2.rt))
  | .head r η => some (.head r η)
  | .top _ => none
/-- An item after a cut. -/
noncomputable def Ent.cut (keep : List S.Rec → Prop) : Ent F → Option (Ent F)
  | .full z a => if keep [z.1.rc] ∨ ∃ y ∈ z :: a.toList, Has keep y.1 then some (.full z a) else none
  | .head r η => if keep [r] then some (.head r η) else none
  | .top z => if Has keep z.1 then some (.top (prune keep z.1, z.2)) else none
namespace Reads
variable (Z : Reads (F.heads is) P)
/-- The items cover the statements xs and pass their tests. -/
def Pass (tb : Table S.Qry S.Ans Gb) (es : List (Ent F)) (xs : List P.Stmt) : Prop :=
  Z.Covers tb ⟨[], [], es, true⟩ xs ∧ ∀ e ∈ es, Z.Passes e
variable {Z} {es es' : List (Ent F)} {xs xs' : List P.Stmt}
/-- With the other tests passed, any block with these items meets the tests of Covers. -/
theorem Pass.block (h : Z.Pass tb es xs) (fs ms) : Z.Covers tb ⟨fs, ms, es, true⟩ xs := h.1
theorem Pass.join (h : Z.Pass tb es xs) (h' : Z.Pass tb es' xs') : Z.Pass tb (es ++ es') (xs ++ xs') := by
  have k : ∀ {e x}, Z.Pass tb e x → e ⊆ es ++ es' → ∀ y ∈ x, _ := fun {e x} h s y hy g hg => (h.1.2.2 y hy g hg).imp
    (fun ⟨z, a, m, d⟩ => (⟨z, a, s m, d⟩ : ∃ z a, Ent.full z a ∈ es ++ es' ∧ Z.Derives y g z.1.rc (a.map fun x : S.Occ × S.Body => x.1.rc)))
    fun ⟨r, η, a, m, d, o, p, c, pl, x⟩ => (⟨r, η, a, s m, d, o, p, c, placed_mono (fun z hz => List.mem_flatMap.mpr
      (((List.mem_flatMap (f := Ent.shown) (l := e)).mp hz).imp fun _ => And.imp_left fun u => s u)) pl, x⟩ : ∃ r η a, Ent.head r η ∈ es ++ es' ∧ Z.Derives y g r a ∧
      ∃ o p c, Placed ((es ++ es').flatMap Ent.shown) o p ∧ ¬ S.leaf o.rc.id ∧ o.content c = some (r :: a.toList))
  refine ⟨⟨rfl, fun z hz => ?_, List.forall_mem_append.mpr ⟨k h (by simp), k h' (by simp)⟩⟩, List.forall_mem_append.mpr ⟨h.2, h'.2⟩⟩
  rw [Blk.shown, List.flatMap_append] at hz
  exact (List.mem_append.mp hz).elim (h.1.2.1 z) (h'.1.2.1 z)
/-- Slot c takes in the item ab c of es. The merger's record meets V's tests at the new node on a later table, and its body
passes Check (node completeness; its premises are Pass.checks and Passes). -/
theorem Pass.merge (h : Z.Pass tb (es ++ es') xs) (le : ∀ q a, tb q = some a → tb' q = some a) (ab : S.Sl → Option (Ent F))
    (all : ∀ e, e ∈ es ↔ ∃ c, ab c = some e) {rc : S.Rec} {b : S.Body} (n : ¬ S.leaf rc.id) (ck : S.Check rc b) {L}
    (hL : ∀ e ∈ L, tb' e.1.1 = some (none, e.2)) (lo : S.Local L (nest rc fun c => (ab c).map (·.shown.map (·.1)))) :
    Z.Pass tb' (.top (nest rc fun c => (ab c).map (·.shown.map (·.1)), b) :: (es.filterMap (·.up) ++ es')) xs := by
  set o := nest rc fun c => (ab c).map (·.shown.map (·.1)) with ho
  set t := (Ent.top (o, b) :: (es.filterMap (·.up) ++ es')).flatMap (·.shown) with ht
  have top : Placed t o (.inl b) := .top List.mem_cons_self
  have ac : ∀ e ∈ es ++ es', ∀ z ∈ e.shown, AccT tb' z.1 := fun e he z hz => (h.1.2.1 z (List.mem_flatMap.mpr ⟨e, he, hz⟩)).mono le
  refine ⟨⟨rfl, List.forall_mem_cons.mpr ⟨?_, fun z hz => ?_⟩, fun x hx g hg => ?_⟩, List.forall_mem_cons.mpr ⟨ck,
    List.forall_mem_append.mpr ⟨fun e he => ?_, fun e he => h.2 e (by simp [he])⟩⟩⟩
  · obtain ⟨L', a, k⟩ := accT_all ((es.flatMap (·.shown)).map (·.1)) (List.forall_mem_map.mpr fun z hz =>
      (List.mem_flatMap.mp hz).elim fun e u => ac e (by simp [u.1]) z u.2)
    obtain ⟨⟨a0, a1⟩, a2, a3, a4⟩ := lo
    refine ⟨L ++ L', List.forall_mem_append.mpr ⟨hL, a⟩, ⟨⟨a0, fun i hi => (a1 i hi).imp fun _ => List.mem_append_left _⟩, a2, a3,
      fun c R e => (a4 c R e).imp_right fun u v => (u v).imp_right (.imp_left (.imp fun _ => .imp fun _ => List.mem_append_left _))⟩,
      fun c j => acc_mono (fun _ m _ x => ⟨m, List.mem_append_right _ x⟩) _ (k _ ?_)⟩
    obtain ⟨j, hj⟩ := j
    cases e : ab c <;> simp only [e, Option.map_none, Option.map_some, Option.getD_some, Option.getD_none] at hj ⊢
    · omega
    · rw [List.getD_eq_getElem _ _ hj]
      obtain ⟨z, m, u⟩ := List.mem_map.mp (List.getElem_mem hj)
      exact List.mem_map.mpr ⟨z, List.mem_flatMap.mpr ⟨_, (all _).mpr ⟨c, e⟩, m⟩, u⟩
  · obtain ⟨e, he, m⟩ := List.mem_flatMap.mp hz
    rcases List.mem_append.mp he with he | he
    · obtain ⟨_ | _ | _, -, ⟨⟩⟩ := List.mem_filterMap.mp he <;> cases m
    · exact ac e (by simp [he]) z m
  · rcases h.1.2.2 x hx g hg with ⟨z, a, m, d⟩ | ⟨r, η, a, m, d, o', p, c, pl, u⟩
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨c, e⟩ := (all _).mp m
        refine .inr ⟨_, _, _, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, rfl⟩)), d, o, _, c, top, n,
          (nest_kid (by rw [e]; rfl)).1.trans ?_⟩
        cases a <;> rfl
      · exact .inl ⟨z, a, by simp [m], d⟩
    · obtain ⟨p, pl⟩ := placed_of (t' := t) (fun z hz => by
        obtain ⟨e, he, m⟩ := List.mem_flatMap.mp hz
        rcases List.mem_append.mp he with he | he
        · obtain ⟨c, e⟩ := (all _).mp he
          exact (nest_kid (c := c) (by rw [e]; rfl)).2 _ (List.mem_map_of_mem m) _ _ top
        · exact ⟨_, .top (List.mem_flatMap.mpr ⟨e, by simp [he], m⟩)⟩) pl
      exact .inr ⟨r, η, a, List.mem_cons_of_mem _ (List.mem_append.mpr ((List.mem_append.mp m).imp_left
        fun m => List.mem_filterMap.mpr ⟨_, m, rfl⟩)), d, o', p, c, pl, u⟩
  · obtain ⟨e', m, u⟩ := List.mem_filterMap.mp he
    have := h.2 e' (by simp [m])
    rcases e' with _ | _ | _ <;> cases u
    exacts [⟨F.honest_head is this.1, this.2.1⟩, this]
variable (Z xs') in
/-- Contents whose first record is a group of a statement in xs'. -/
def Kept (R : List S.Rec) : Prop := ∃ r ∈ R.head?, S.leaf r.id ∧ Z.stm r.hd ∈ xs'
/-- Cut all groups of the forms outside xs', and nodes left empty. Records, so weights and names, and bodies stay. -/
theorem Pass.cut (h : Z.Pass tb es xs) (sub : xs' ⊆ xs) : Z.Pass tb (es.filterMap (·.cut (Z.Kept xs'))) xs' := by
  have k : ∀ e' ∈ es.filterMap (·.cut (Z.Kept xs')), e' ∈ es ∨ ∃ z, Ent.top z ∈ es ∧ e' = .top (prune (Z.Kept xs') z.1, z.2) := fun e' he => by
    obtain ⟨_ | _ | z, m, u⟩ := List.mem_filterMap.mp he <;> simp only [Ent.cut] at u <;> split_ifs at u <;> cases u
    exacts [.inl m, .inl m, .inr ⟨z, m, rfl⟩]
  refine ⟨⟨rfl, fun z hz => ?_, fun x hx g hg => ?_⟩, fun e he => ?_⟩
  · obtain ⟨e, he, m⟩ := List.mem_flatMap.mp hz
    rcases k e he with u | ⟨y, u, rfl⟩
    · exact h.1.2.1 z (List.mem_flatMap.mpr ⟨e, u, m⟩)
    · obtain rfl := List.mem_singleton.mp m
      exact (h.1.2.1 y (List.mem_flatMap.mpr ⟨_, u, List.mem_cons_self⟩)).imp fun _ x => ⟨x.1, (prune_cut _ _).acc _ x.2⟩
  · have kp : ∀ {r a}, Z.Derives x g r a → ∀ l, Z.Kept xs' (r :: l) := fun d _ => ⟨_, rfl, d.2.2.1, d.1 ▸ hx⟩
    rcases h.1.2.2 x (sub hx) g hg with ⟨z, a, m, d⟩ | ⟨r, η, a, m, d, o, p, c, pl, n, u⟩
    · exact .inl ⟨z, a, List.mem_filterMap.mpr ⟨_, m, if_pos (.inl (kp d _))⟩, d⟩
    refine .inr ⟨r, η, a, List.mem_filterMap.mpr ⟨_, m, if_pos (kp d _)⟩, d, ?_⟩
    obtain ⟨z, hz, hs, ⟨p1, a1⟩, p2, a2⟩ := prune_placed (keep := Z.Kept xs') pl (by cases o; exact ⟨c, .inl ⟨_, u, kp d _⟩⟩)
    obtain ⟨_ | _ | y, he, m⟩ := List.mem_flatMap.mp hz
    · exact ⟨o, p1, c, placed_mono (List.cons_subset.mpr ⟨List.mem_flatMap.mpr ⟨_, List.mem_filterMap.mpr
        ⟨_, he, if_pos (.inr ⟨z, m, hs⟩)⟩, m⟩, List.nil_subset _⟩) a1, n, u⟩
    · cases m
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨prune _ o, p2, c, placed_mono (List.cons_subset.mpr ⟨(List.mem_flatMap (f := Ent.shown)).mpr ⟨.top _, List.mem_filterMap.mpr
        ⟨_, he, if_pos hs⟩, List.mem_cons_self⟩, List.nil_subset _⟩) a2, (prune_cut _ o).rc ▸ n, prune_keeps u (kp d _)⟩
  · rcases k e he with u | ⟨y, u, rfl⟩
    exacts [h.2 e u, (congrArg (S.Check · y.2) (prune_cut (Z.Kept xs') y.1).rc).mpr (h.2 _ u)]
end Reads
end LoggedLedger
