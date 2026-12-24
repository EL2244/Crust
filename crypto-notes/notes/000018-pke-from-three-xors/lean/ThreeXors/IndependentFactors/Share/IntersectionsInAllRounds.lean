import ThreeXors.IndependentFactors.Share.CountingAggregatesAndRows
import ThreeXors.IndependentFactors.Share.IntersectionsInOneRound

/-! # The windows of the sharing are large

Most of Theorem 20.26(b) to (g). The windows that the descent creates contain the set of a term with at most 15
literals, possibly only within one right window of the given products (`covered_fall`). The bound does not grow with the
number of stages, because each stage passes on windows that are large outright (`inside_next`), whatever it started
from. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Fall

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Fall σ)
  {b l : ℕ} {P : Pairs X} (N : P.Names C.Chunk l) {Cl : Type} [Fintype Cl] (cls : P.O → Cl)

/-- The claim that the induction carries, as in Section 20.5. The window is large outright with `c + 7` literals, or it
is large with `c` literals in a set β ∩ (α ∪ `low b`), for windows α and β of one origin. -/
private def Precovered (b : ℕ) (P : Pairs X) (own : Lit Nd C → Prop) (c : ℕ) (W : Finset X) : Prop :=
  Inside σ own (c + 7) univ W ∨ ∃ i j, P.orgA i = P.orgB j ∧ Inside σ own c (P.β j ∩ (P.α i ∪ F.Λ.low b)) W

variable {F} {nm : F.Name b P → C.Area → C.Chunk} {own own' : Lit Nd C → Prop} {c c' : ℕ} {W : Finset X}

/-- (Same-stage) A window that is large in a core of the stage is precovered. -/
private theorem Precovered.of_core {x : F.Comp P} (h : Inside σ own c (F.core b P x) W) (e : own ≤ own') (hc : c ≤ c') :
    F.Precovered (b + 1) P own' c' W :=
  .inr ⟨_, _, x.2, h.mono e hc subset_rfl subset_rfl⟩

/-- (Lift) A window that is precovered for the stage below is large outright, by (T8), and so it is precovered for this
stage. -/
private theorem Precovered.of_next (hd : F.Distinct (b + 1)) (h : F.Precovered b (F.next b P nm) own c W)
    (below : own ≤ F.OwnBelow b) (e : own ≤ own') (e' : F.Signed rightSign {i | i.1 = b} ≤ own') :
    F.Precovered (b + 1) P own' c W := by
  rcases h with h | ⟨i, j, hij, h⟩
  · exact .inl (h.mono e le_rfl subset_rfl subset_rfl)
  · refine .inl (((inside_next hd i j hij).trans h (.mono (hd.apart (S := {i | i.1 = b}) (S' := {i | i.1 < b})
      (fun _ hi => hi.trans_lt b.lt_succ_self) (fun _ hi => hi.trans b.lt_succ_self) ?_) signed_le_own below)).mono
        (sup_le e' e) (add_comm ..).le subset_rfl subset_rfl)
    exact Set.disjoint_left.2 fun _ hi hi' => hi'.ne hi

omit [Fintype Nd] in
/-- The pool of stage `b` is part of the pool of the stages below `b + 1`. -/
private theorem own_succ : F.Own {i | i.1 = b} ≤ F.OwnBelow (b + 1) := Own.mono fun _ hi => hi.trans_lt b.lt_succ_self

omit [Fintype Nd] in
/-- The literals of stage `b` with a sign pattern are among those of the stages below `b + 1`. -/
private theorem signed_succ {sg} : F.Signed sg {i | i.1 = b} ≤ F.Signed sg {i | i.1 < b + 1} :=
  Signed.mono (fun _ hi => hi.trans_lt b.lt_succ_self) fun _ _ => rfl

omit [Fintype Nd] in
/-- The pool of a sign pattern grows with the number of stages. -/
private theorem signed_below {sg} : F.Signed sg {i | i.1 < b} ≤ F.Signed sg {i | i.1 < b + 1} :=
  Signed.mono (fun _ hi => hi.trans b.lt_succ_self) fun _ _ => rfl

/-- The cross terms within the classes of the stage below lie on precovered windows, by (T3) and (T7). -/
private theorem precovered_next_cross (hd : F.Distinct (b + 1)) (inj : Function.Injective nm) (o) :
    (F.next b P nm).cross (F.nextClass b P) o ≤ span (F.Precovered (b + 1) P (F.OwnBelow (b + 1)) 8) := by
  refine iSup₂_le fun ⟨z', m⟩ ne => iSup₂_le fun eq z => iSup_le fun h => Bl_le_span ?_
  subst h
  rcases z' with g | z' <;> rcases z with x | z
  · exact .of_core ((inside_shrunk_inter_right hd inj fun e => ne (congrArg Sum.inl e)).mono le_rfl le_rfl subset_rfl
      (inter_subset_inter_right (shrunk_subset_next g m))) own_succ (by omega)
  · cases eq
  · cases eq
  · refine .of_core ((inside_cross hd inj (z := z) (z' := z') (fun e => ne (congrArg Sum.inr e.symm))
      (congrArg Prod.fst (Option.some.inj eq).symm)).mono le_rfl le_rfl subset_rfl ?_) own_succ le_rfl
    exact inter_subset_inter (win_subset_next z' m) (next_β z).ge

/-- The left windows passed to the stage below are precovered, with the left pattern of their class, by (T1) and
(T5). -/
private theorem precovered_next_left (hd : F.Distinct (b + 1)) (i : (F.next b P nm).A) :
    F.Precovered (b + 1) P (F.Signed (leftSign (b, F.nextClass b P ((F.next b P nm).orgA i))) {i | i.1 < b + 1}) 5
      ((F.next b P nm).α i) := by
  obtain ⟨g | z, m⟩ := i
  · exact .of_core ((inside_shrunk hd g.1).mono le_rfl le_rfl subset_rfl (shrunk_subset_next g m)) signed_succ
      (by omega)
  · exact .of_core ((inside_win_zero hd z).mono le_rfl le_rfl subset_rfl (win_subset_next z m)) signed_succ le_rfl

/-- The right windows passed to the stage below are large, by (T2) and (T6). -/
private theorem next_rightSpace_le (hd : F.Distinct (b + 1)) (o) :
    (F.next b P nm).rightSpace o ≤ span (Inside σ (F.Signed rightSign {i | i.1 < b + 1}) 5 univ) := by
  refine iSup₂_le fun z _ => Bl_le_span ?_
  rcases z with x | z
  · exact (inside_right hd x).mono signed_succ (by omega) subset_rfl subset_rfl
  · exact (inside_win_one hd z).mono signed_succ le_rfl subset_rfl (next_β z).ge

/-- The step of the induction: if the windows of the sharing `τ` of the lower stages are precovered, then so are those
of stage `b` over `τ`. -/
private theorem covered_stage (hd : F.Distinct (b + 1)) (inj : Function.Injective nm)
    {τ : Listed (F.next b P nm) (Option (Fin 3 × Bool)) C.Chunk (F.width b (F.grow l))}
    (kind : ∀ j, (τ.kind j).1 < b) (mark : ∀ t κ, τ.mark t = .inr κ → κ.1 < b)
    (h : τ.Covered (F.nextClass b P) (F.Precovered b (F.next b P nm) (F.OwnBelow b) 8)
      (Inside σ (F.Signed rightSign {i | i.1 < b}) 5 univ)
      fun κ => F.Precovered b (F.next b P nm) (F.Signed (leftSign κ) {i | i.1 < b}) 5) :
    (F.stage b N nm τ cls).Covered cls (F.Precovered (b + 1) P (F.OwnBelow (b + 1)) 8)
      (Inside σ (F.Signed rightSign {i | i.1 < b + 1}) 5 univ)
      fun κ => F.Precovered (b + 1) P (F.Signed (leftSign κ) {i | i.1 < b + 1}) 5 := by
  -- Each of the three conditions on the windows of `τ` lifts to this stage.
  have up (W) (hW : F.Precovered b (F.next b P nm) (F.OwnBelow b) 8 W) :
      F.Precovered (b + 1) P (F.OwnBelow (b + 1)) 8 W :=
    hW.of_next hd le_rfl (Own.mono fun _ hi => hi.trans b.lt_succ_self) (signed_le_own.trans own_succ)
  have up₁ (W) (hW : Inside σ (F.Signed rightSign {i | i.1 < b}) 5 univ W) :=
    hW.mono signed_below le_rfl subset_rfl subset_rfl
  have up₀ {κ W} (hκ : κ.1 < b) (hW : F.Precovered b (F.next b P nm) (F.Signed (leftSign κ) {i | i.1 < b}) 5 W) :
      F.Precovered (b + 1) P (F.Signed (leftSign κ) {i | i.1 < b + 1}) 5 W :=
    hW.of_next hd signed_le_own signed_below (Signed.mono (fun _ hi => hi.trans_lt b.lt_succ_self)
      fun i hi => (ite_eq_right (hi.trans_ne hκ.ne')).symm)
  constructor
  -- The remainders come from the masks of the reset, the cross terms of the step, the branches, and `τ`.
  · refine fun o => sup_le (sup_le_sup_left (iSup₂_le fun i hi => iSup₂_le fun f j => iSup_le fun hj =>
      Bl_le_span ?_) _) (le_sup_of_le_right (iSup₂_le fun x _ => sup_le (sup_le ?_ ?_) (iSup₂_le fun o' _ => ?_)))
    · refine .inr ⟨i, j, hi.trans hj.symm, ((Inside.self _).node f.1).mono le_rfl (by omega) subset_rfl ?_⟩
      have := la_subset_leaf f
      grind
    · refine iSup₂_le fun y ne => iSup₂_le fun _ x' => iSup_le fun hx => Bl_le_span ?_
      exact .of_core (inside_shrunk_inter_right hd inj fun e => ne (e.trans hx)) own_succ (by omega)
    · exact iSup₂_le fun g _ => iSup₂_le fun e w => iSup_le fun f =>
        Bl_le_span (.of_core (inside_col_inter_leaf hd g e w f) own_succ (by omega))
    · exact (h.rest o').trans (sup_le (precovered_next_cross hd inj o') (span_mono up))
  -- Two shares of the same stage are both new or both belong to `τ`.
  · rintro (z | j) (z' | j') ne h₁ h₂
    · rw [show (F.stage b N nm τ cls).win = (F.share b P nm τ.toShare cls).win from rfl, share_win_inl, share_win_inl]
      exact .of_core (inside_cross hd inj (fun e => ne (congrArg Sum.inl e)) h₂) own_succ le_rfl
    · exact absurd h₁ (kind j').ne'
    · exact absurd h₁ (kind j).ne
    · exact up _ (h.cross j j' (fun e => ne (congrArg Sum.inr e)) h₁ h₂)
  -- The cofactors of the classes of `P`.
  · rintro o (c | t) _ ht <;> cases ht
    by_cases hc : c = cls o
    exacts [(ite_eq_left hc).le, (ite_eq_right hc).trans_le bot_le]
  -- The cofactors of the step and of the aggregates of `τ`.
  · rintro o (c | _ | t) κ ht
    · cases ht
    · refine iSup₂_le fun x _ => le_of_eq_of_le (ite_eq_left rfl) (iSup₂_le fun x' _ => Bl_le_span ?_)
      exact (inside_right hd x').mono signed_succ (by omega) subset_rfl subset_rfl
    · refine iSup₂_le fun x _ => iSup₂_le fun o' _ => ?_
      rcases e : τ.mark t with c | κ'
      exacts [(h.cof_class o' t c e).trans (next_rightSpace_le hd o'), (h.cof o' t κ' e).trans (span_mono up₁)]
  -- The right windows of the shares.
  · rintro (z | j)
    · rw [show (F.stage b N nm τ cls).win = (F.share b P nm τ.toShare cls).win from rfl, share_win_inl]
      exact (inside_win_one hd z).mono signed_succ le_rfl subset_rfl subset_rfl
    · exact up₁ _ (h.win_one j)
  -- The left windows of the shares.
  · rintro (z | j)
    · rw [show (F.stage b N nm τ cls).win = (F.share b P nm τ.toShare cls).win from rfl, share_win_inl]
      exact .of_core (inside_win_zero hd z) signed_succ le_rfl
    · exact up₀ (kind j) (h.win_zero j)
  -- The posts of the classes of `P`.
  · rintro (i | _ | q) _ hq <;> cases hq
    exact ⟨i, rfl, rfl⟩
  -- The posts of the step and of `τ`.
  · rintro (i | x | q) κ hq <;> cases hq
    · exact .of_core (inside_shrunk hd x) signed_succ (by omega)
    · change F.Precovered _ _ (F.Signed (leftSign ((τ.mark (τ.letter q)).elim (b, ·) id)) _) _ (τ.postWin q)
      rcases e : τ.mark (τ.letter q) with c | κ'
      · obtain ⟨i, rfl, hi⟩ := h.post_class q c e
        exact hi ▸ precovered_next_left hd i
      · exact up₀ (mark _ _ e) (h.post q κ' e)

variable (F)

/-- The windows of the descent are precovered. At the bottom `low 0` is empty, so this holds for the remainders of the
trivial sharing. -/
private theorem precovered_fall (hd : F.Distinct b) (short : F.width b l ≤ F.k) :
    (F.fall b N cls).Covered cls (F.Precovered b P (F.OwnBelow b) 8)
      (Inside σ (F.Signed rightSign {i | i.1 < b}) 5 univ)
      fun κ => F.Precovered b P (F.Signed (leftSign κ) {i | i.1 < b}) 5 := by
  induction b generalizing P l Cl with
  | zero =>
    refine ⟨fun o => le_sup_of_le_right (iSup₂_le fun i hi => iSup₂_le fun j hj => Bl_le_span ?_), nofun,
      fun _ => nofun, fun _ => nofun, nofun, nofun, nofun, nofun⟩
    exact .inr ⟨i, j, hi.trans hj.symm, (Inside.self _).mono le_rfl (by omega) subset_rfl
      (by rw [F.Λ.low_zero, union_empty, inter_comm])⟩
  | succ b ih =>
    exact covered_stage N cls hd (Naming.toName_injective _ _ _ ((F.grow_le b l).trans short))
      (F.kind_fall_lt _ _) (fun _ _ => F.mark_fall_lt _ _)
      (ih _ _ (hd.mono b.le_succ) (((Nat.le_add_right ..).trans (F.width_grow b l)).trans short))

/-- **Theorem 20.26(d) to (g).** If the descent starts at the top of the filtration, then its windows are large,
outright or within a right window of `P`. One label satisfies the terms of all its new cofactors and right factors, and
one label satisfies those of all the posts and left factors with the same mark or kind. -/
theorem covered_fall (top : F.Λ.B = b + 1) (distinct : F.Distinct b) (short : F.width b l ≤ F.k) :
    (F.fall b N cls).Covered cls
      (fun W => Inside σ (F.OwnBelow b) 15 univ W ∨ ∃ j, Inside σ (F.OwnBelow b) 9 (P.β j) W)
      (Inside σ (F.Held b rightSign) 5 univ)
      fun κ W => Inside σ (F.Held b (leftSign κ)) 12 univ W ∨ ∃ j, Inside σ (F.Held b (leftSign κ)) 6 (P.β j) W := by
  -- The descent starts so high that `low b` contains the set of the root.
  have root : σ.la σ.root ⊆ F.Λ.low b := by
    simpa [← top, F.Λ.low_top] using F.Λ.start b σ.root (by rw [← top, F.Λ.dep_top, σ.depth_root])
  -- So one more literal, the root, makes a precovered window large in a whole right window.
  have near {own own' : Lit Nd C → Prop} {c W} (e : own ≤ own') (h : F.Precovered b P own c W) :
      Inside σ own' (c + 7) univ W ∨ ∃ j, Inside σ own' (c + 1) (P.β j) W := by
    refine h.imp (·.mono e le_rfl subset_rfl subset_rfl) fun ⟨i, j, _, L, hL, sub⟩ =>
      ⟨j, _, (hL.mono e le_rfl).insert_node σ.root, ?_⟩
    rw [System.meet_insert, System.real_node]
    grind
  exact (F.precovered_fall N cls distinct short).mono (fun _ => near le_rfl)
    (fun _ h => h.mono distinct.signed_le_held le_rfl subset_rfl subset_rfl) fun _ _ => near distinct.signed_le_held

omit [Fintype X] [DecidableEq X] in
/-- The fiber of `Sum.map f g` over a point on the left is the fiber of `f`. -/
private theorem iSup_map_inl {α β γ δ : Type} (f : α → γ) (g : β → δ) (c : γ) (V : α ⊕ β → Keys.Sub X) :
    ⨆ (q) (_ : Sum.map f g q = .inl c), V q = ⨆ (a) (_ : f a = c), V (.inl a) := by simp [iSup_sum]

omit [Fintype X] [DecidableEq X] in
/-- The fiber of `Sum.map f g` over a point on the right is the fiber of `g`. -/
private theorem iSup_map_inr {α β γ δ : Type} (f : α → γ) (g : β → δ) (d : δ) (V : α ⊕ β → Keys.Sub X) :
    ⨆ (q) (_ : Sum.map f g q = .inr d), V q = ⨆ (a) (_ : g a = d), V (.inr a) := by simp [iSup_sum]

/-- The space of an aggregate is the sum of the spaces of its posts (Theorem 20.26(b)). -/
theorem space_fall (t : (F.fall b N cls).L) :
    (F.fall b N cls).space t =
      ⨆ (q) (_ : (F.fall b N cls).letter q = t), Bl ((F.fall b N cls).postWin q) := by
  induction b generalizing P l Cl with
  | zero => exact t.elim
  | succ b ih =>
    let τ := F.fall b (F.nextNames b N (F.name b N)) (F.nextClass b P)
    let lower : F.Comp P ⊕ τ.Post → Unit ⊕ τ.L := Sum.map (fun _ => ()) τ.letter
    let V (q : P.A ⊕ F.Comp P ⊕ τ.Post) := Bl ((F.fall (b + 1) N cls).postWin q)
    have top := iSup_map_inr (fun i => cls (P.orgA i)) lower (V := V)
    rcases t with c | _ | t
    · exact (iSup_map_inl (fun i => cls (P.orgA i)) lower c V).symm
    · exact ((top _).trans (iSup_map_inl (fun _ => ()) τ.letter () fun q => V (.inr q))).symm
    · exact (ih _ _ t).trans ((top _).trans (iSup_map_inr (fun _ => ()) τ.letter t fun q => V (.inr q))).symm

/-- **Theorem 20.26(c).** A set that lies in all the windows of an origin lies in both windows of each of its shares. -/
theorem subset_win_fall (Y : P.O → Finset X) (hα : ∀ i, Y (P.orgA i) ⊆ P.α i) (hβ : ∀ j, Y (P.orgB j) ⊆ P.β j)
    (j : (F.fall b N cls).J) (a : Fin 2) : Y ((F.fall b N cls).org j) ⊆ (F.fall b N cls).win j a := by
  induction b generalizing P l Cl with
  | zero => exact j.elim
  | succ b ih =>
    -- The set lies in the bases of the row schemes, and hence in the windows of the new shares.
    have base (c : F.Comp P) : Y (P.orgA c.1.1.1) ⊆ F.base b P (F.name b N) c := subset_inter
      (subset_inter ((hα _).trans subset_union_left) (c.2 ▸ hβ _)) ((hα _).trans subset_union_left)
    have win (z a) : Y (P.orgA (F.comp b P z).1.1.1) ⊆ F.win b P (F.name b N) z a :=
      (base _).trans (base_subset_win z a)
    rcases j with (z | z) | j
    · exact win (.inl z) a
    · exact win (.inr z) a
    -- It also lies in all windows of the products that are left over, so the induction applies to the other shares.
    refine ih (F.nextNames b N (F.name b N)) (F.nextClass b P)
      (fun o => Y (P.orgA ((F.arrays b P (F.name b N)).parent o).1)) ?_ ?_ j
    · rintro ⟨g | z, m⟩
      · exact (base g.1).trans (subset_union_left.trans (shrunk_subset_next g m))
      · refine .trans ?_ ((win z 0).trans (win_subset_next z m))
        rcases z with z | z <;> rfl
    · rintro (x | z)
      · exact (hα _).trans subset_union_left
      · refine .trans ?_ ((win z 1).trans (next_β z).ge)
        rcases z with z | z <;> rfl

end Pke.IndependentFactors.Fall
