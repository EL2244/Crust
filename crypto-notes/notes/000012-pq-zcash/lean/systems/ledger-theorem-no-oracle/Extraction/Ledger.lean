import Extraction.Merkle
/-! The example ledger: the ledger lemma and the deterministic parts of the supply bound and the key bound. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

/-- The tagged uses h^1 .. h^8. -/
inductive Call (Hash Key Nk Rc : Type) where
  | c1 (sk : Key)
  | c2 (z : Hash × ℕ × Rc)
  | c3 (ak : Hash) (nk : Nk)
  | c4 (nk : Nk) (cm : Hash) (ι : ℕ)
  | c5 (ak α : Hash)
  | c6 (y : Hash)
  | c7 (kids : Hash × Hash)
  | c8

/-- The ledger's parameters: h on tagged tuples, the cut to σ' bits, the depth of the tree. -/
structure Ledger (Hash : Type) where
  (Key Nk Rc Nf Memo : Type)
  h : Call Hash Key Nk Rc → Hash
  cut : Hash → Nf
  depth : ℕ

/-- List the calls and look for equal outputs. -/
noncomputable def search {A B : Type} (h : A → B) (l : List A) : Option (A × A) :=
  (l ×ˢ l).find? fun x => Coll h x
def NoColl {A B : Type} (h : A → B) (l : List A) : Prop := ∀ a ∈ l, ∀ b ∈ l, h a = h b → a = b
theorem search_spec {A B : Type} (h : A → B) (l : List A) (hn : ¬ NoColl h l) :
    ∃ x, search h l = some x ∧ Coll h x := by
  unfold NoColl at hn; push Not at hn
  obtain ⟨a, ha, b, hb, e, ne⟩ := hn
  cases hs : search h l with
  | none => exact absurd (List.find?_eq_none.mp hs (a, b) (List.mem_product.mpr ⟨ha, hb⟩)) (by simpa using ⟨ne, e⟩)
  | some x => exact ⟨x, rfl, by simpa using List.find?_some hs⟩

namespace Ledger
variable {Hash : Type} (L : Ledger Hash)
abbrev Cl := Call Hash L.Key L.Nk L.Rc
structure Note where
  ak : Hash
  nk : L.Nk
  v : ℕ
  rc : L.Rc
  ι : ℕ
structure Tx where
  rt : Hash
  nfs : List L.Nf
  cms : List Hash
  vstar : ℤ
  memo : L.Memo
/-- A spend witness: input notes with paths, and preimages (·, v', ·) of the output commitments. -/
structure SpendWit where
  ins : List (L.Note × List Hash)
  outs : List (Hash × ℕ × L.Rc)
/-- A transaction with a witness for its spend proof. -/
structure Entry where
  tx : L.Tx
  w : L.SpendWit
variable {L}
def Note.cm (o : L.Note) : Hash := L.h (.c2 (L.h (.c3 o.ak o.nk), o.v, o.rc))
def Note.α (o : L.Note) : Hash := L.h (.c4 o.nk o.cm o.ι)
def Note.y (o : L.Note) : Hash := L.h (.c5 o.ak o.α)
def Note.nf (o : L.Note) : L.Nf := L.cut (L.h (.c6 o.y))

/-- A sum of amounts, over the integers. -/
def total (l : List ℕ) : ℤ := (l.sum : ℕ)
/-- The spend relation. The index is below 2^depth, so the path reads all its bits. -/
def Spend (tx : L.Tx) (w : L.SpendWit) : Prop :=
  tx.nfs = w.ins.map (·.1.nf) ∧
  (∀ e ∈ w.ins, e.1.ι < 2 ^ L.depth ∧ e.2.length = L.depth ∧ climb L.h .c7 e.1.cm e.1.ι e.2 = tx.rt) ∧
  tx.cms = w.outs.map (fun z => L.h (.c2 z)) ∧
  total (w.ins.map (·.1.v)) = total (w.outs.map (·.2.1)) + tx.vstar
/-- The approval relation. -/
def Approval (y : Hash) (w : L.Key × Hash) : Prop := y = L.h (.c5 (L.h (.c1 w.1)) w.2)
/-- Tie for approval i with port y. -/
def Tie (tx : L.Tx) (i : ℕ) (y : Hash) : Prop := tx.nfs[i]? = some (L.cut (L.h (.c6 y)))

variable (L) in
/-- Node at height d and index p of the tree over the leaves lv. -/
def tnode (lv : List Hash) : ℕ → ℕ → Hash
  | 0, p => lv[p]?.getD (L.h .c8)
  | d+1, p => L.h (.c7 (tnode lv d (2 * p), tnode lv d (2 * p + 1)))
def leaves (txs : List L.Tx) : List Hash := txs.flatMap (·.cms)
def filed (txs : List L.Tx) : List L.Nf := txs.flatMap (·.nfs)
def pool (txs : List L.Tx) : ℤ := - (txs.map (·.vstar)).sum
/-- The validator's native rules. snaps holds the leaf lists at the ends of blocks, the empty one first. -/
inductive Accepted : List L.Tx → List (List Hash) → Prop
  | init : Accepted [] [[]]
  | tx {txs snaps} (t : L.Tx) : Accepted txs snaps → (∃ lv ∈ snaps, t.rt = L.tnode lv L.depth 0) → t ∉ txs →
      (filed txs ++ t.nfs).Nodup → (leaves txs ++ t.cms).length ≤ 2 ^ L.depth → Accepted (txs ++ [t]) snaps
  | block {txs snaps} : Accepted txs snaps → Accepted txs (leaves txs :: snaps)
/-- Valid claims: distinct indices, cm(o) the leaf at ι, nf(o) unfiled. -/
def Claims (txs : List L.Tx) (cl : List L.Note) : Prop :=
  (cl.map (·.ι)).Nodup ∧ ∀ o ∈ cl, (leaves txs)[o.ι]? = some o.cm ∧ o.nf ∉ filed txs
/-- The event Sup. -/
def Sup (txs : List L.Tx) (snaps : List (List Hash)) (cl : List L.Note) : Prop :=
  Accepted txs snaps ∧ Claims txs cl ∧ pool txs < total (cl.map (·.v))

/-! The calls of h made by the validator, a note, a path, a witness. -/
variable (L) in
def treeCalls (lv : List Hash) : ℕ → ℕ → List L.Cl
  | 0, _ => [.c8]
  | d+1, p => .c7 (L.tnode lv d (2 * p), L.tnode lv d (2 * p + 1)) ::
      (treeCalls lv d (2 * p) ++ treeCalls lv d (2 * p + 1))
def Note.calls (o : L.Note) : List L.Cl :=
  [.c3 o.ak o.nk, .c2 (L.h (.c3 o.ak o.nk), o.v, o.rc), .c4 o.nk o.cm o.ι, .c5 o.ak o.α, .c6 o.y]
variable (L) in
def pathCalls : Hash → ℕ → List Hash → List L.Cl
  | _, _, [] => []
  | x, p, y :: ys => .c7 (kids p x y) :: pathCalls (L.h (.c7 (kids p x y))) (p / 2) ys
def SpendWit.calls (w : L.SpendWit) : List L.Cl :=
  w.ins.flatMap (fun e => e.1.calls ++ L.pathCalls e.1.cm e.1.ι e.2) ++ w.outs.map .c2
def calls (snaps : List (List Hash)) (cl : List L.Note) (ws : List L.SpendWit) : List L.Cl :=
  snaps.flatMap (fun lv => L.treeCalls lv L.depth 0) ++ cl.flatMap Note.calls ++ ws.flatMap SpendWit.calls
def inputs (es : List L.Entry) : List L.Note := es.flatMap fun e => e.w.ins.map (·.1)
def outputs (es : List L.Entry) : List (Hash × ℕ × L.Rc) := es.flatMap (·.w.outs)

theorem Accepted.inv {txs : List L.Tx} {snaps} (h : Accepted txs snaps) : (∀ lv ∈ snaps, lv <+: leaves txs) ∧
    (∀ t ∈ txs, ∃ lv ∈ snaps, t.rt = L.tnode lv L.depth 0) ∧ (filed txs).Nodup ∧ txs.Nodup := by
  induction h with
  | init => simp [leaves, filed]
  | tx t _ h1 h2 h3 _ ih =>
    refine ⟨fun lv h => (ih.1 lv h).trans (by simp [leaves]), fun t' h => ?_, by simpa [filed] using h3, ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact ih.2.1 t' h
      · rw [List.mem_singleton.mp h]; exact h1
    · exact List.nodup_append.mpr ⟨ih.2.2.2, by simp, fun a ha b hb e => h2 (by rw [← List.mem_singleton.mp hb, ← e]; exact ha)⟩
  | block _ ih =>
    refine ⟨fun lv h => ?_, fun t h => ?_, ih.2.2⟩
    · rcases List.mem_cons.mp h with rfl | h
      exacts [List.prefix_rfl, ih.1 lv h]
    · obtain ⟨lv, h1, h2⟩ := ih.2.1 t h; exact ⟨lv, List.mem_cons_of_mem _ h1, h2⟩

theorem descend {C : List L.Cl} (hC : NoColl L.h C) (lv : List Hash) (ys : List Hash) : ∀ d x p,
    climb L.h .c7 x p ys = L.tnode lv (d + ys.length) (p / 2 ^ ys.length) → L.pathCalls x p ys ⊆ C →
    L.treeCalls lv (d + ys.length) (p / 2 ^ ys.length) ⊆ C → x = L.tnode lv d p ∧ L.treeCalls lv d p ⊆ C := by
  induction ys with
  | nil => intro d x p h _ h2; simpa [climb] using And.intro h h2
  | cons y ys ih =>
    intro d x p h h1 h2
    have e1 : d + (y :: ys).length = d + 1 + ys.length := by simp; omega
    have e2 : p / 2 ^ (y :: ys).length = p / 2 / 2 ^ ys.length := by
      rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
    rw [e1, e2] at h h2
    simp only [pathCalls, List.cons_subset] at h1
    obtain ⟨h3, h4⟩ := ih (d + 1) _ _ h h1.2 h2
    simp only [treeCalls, List.cons_subset, List.append_subset] at h4
    have h5 := Call.c7.inj (hC _ h1.1 _ h4.1 h3)
    unfold kids at h5
    split_ifs at h5 with hp
    · rw [show 2 * (p / 2) = p by omega] at h4 h5; exact ⟨(Prod.mk.inj h5).1, h4.2.1⟩
    · rw [show 2 * (p / 2) + 1 = p by omega] at h4 h5; exact ⟨(Prod.mk.inj h5).2, h4.2.2⟩

theorem note_eq {C : List L.Cl} (hC : NoColl L.h C) {o o' : L.Note} (h : o.calls ⊆ C) (h' : o'.calls ⊆ C)
    (e : o.cm = o'.cm) (eι : o.ι = o'.ι) : o = o' := by
  simp only [Note.calls, List.cons_subset] at h h'
  have h2 := Call.c2.inj (hC _ h.2.1 _ h'.2.1 e)
  simp only [Prod.mk.injEq] at h2
  have h3 := Call.c3.inj (hC _ h.1 _ h'.1 h2.1)
  cases o; cases o'; simp_all

theorem sum_index {A : Type} (l : List A) (f : A → ℕ) : ∑ i ∈ range l.length, l[i]?.elim 0 f = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [sum_range_succ', ih, add_comm]

theorem totals (es : List L.Entry) (hw : ∀ e ∈ es, Spend e.tx e.w) :
    leaves (es.map (·.tx)) = (outputs es).map (fun z => L.h (.c2 z)) ∧ filed (es.map (·.tx)) = (inputs es).map (·.nf) ∧
    pool (es.map (·.tx)) = total ((outputs es).map (·.2.1)) - total ((inputs es).map (·.v)) := by
  induction es with
  | nil => simp [leaves, filed, pool, inputs, outputs, total]
  | cons e es ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun e h => hw e (List.mem_cons_of_mem _ h)
    obtain ⟨s1, -, s3, s4⟩ := hw e List.mem_cons_self
    simp only [leaves, filed, pool, inputs, outputs, total, List.map_cons, List.flatMap_cons, List.map_append,
      List.sum_cons, List.sum_append, List.map_map, Nat.cast_add] at *
    refine ⟨by rw [s3, h1], by rw [s1, h2]; rfl, ?_⟩
    simp only [Function.comp_def] at *
    linarith

/-- The ledger lemma: its four parts, and the pool covers the claims. -/
theorem ledger_lemma (es : List L.Entry) (snaps : List (List Hash)) (cl : List L.Note)
    (hw : ∀ e ∈ es, Spend e.tx e.w)
    (hacc : Accepted (es.map (·.tx)) snaps) (hcl : Claims (es.map (·.tx)) cl)
    (hC : NoColl L.h (calls snaps cl (es.map (·.w)))) :
    (∀ o ∈ inputs es, (leaves (es.map (·.tx)))[o.ι]? = some o.cm) ∧
    (∀ o ∈ inputs es, ∃ z, (outputs es)[o.ι]? = some z ∧ z.2.1 = o.v) ∧
    ((inputs es).map (·.ι)).Nodup ∧
    (∀ o ∈ cl, o.ι ∉ (inputs es).map (·.ι) ∧ ∃ z, (outputs es)[o.ι]? = some z ∧ z.2.1 = o.v) ∧
    total (cl.map (·.v)) ≤ pool (es.map (·.tx)) := by
  obtain ⟨t1, t2, t3⟩ := totals es hw
  obtain ⟨i1, i2, i3, -⟩ := hacc.inv
  set C := calls snaps cl (es.map (·.w)) with hCdef
  have wsub : ∀ e ∈ es, e.w.calls ⊆ C := fun e he c hc =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem he, hc⟩)
  have csub : ∀ o ∈ cl, o.calls ⊆ C := fun o ho c hc =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o, ho, hc⟩))
  have a : ∀ o ∈ inputs es, o.calls ⊆ C ∧ (leaves (es.map (·.tx)))[o.ι]? = some o.cm := by
    intro o ho
    obtain ⟨e, he, ho⟩ := List.mem_flatMap.mp ho
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ho
    have sub : z.1.calls ++ L.pathCalls z.1.cm z.1.ι z.2 ⊆ C := fun c hc =>
      wsub e he (List.mem_append_left _ (List.mem_flatMap.mpr ⟨z, hz, hc⟩))
    rw [List.append_subset] at sub
    obtain ⟨p1, p2, p3⟩ := (hw e he).2.1 z hz
    obtain ⟨lv, hlv, r⟩ := i2 _ (List.mem_map_of_mem he)
    have := descend hC lv z.2 0 z.1.cm z.1.ι
    rw [zero_add, p2, Nat.div_eq_of_lt p1] at this
    obtain ⟨h1, h2⟩ := this (p3.trans r) sub.2 fun c hc =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨lv, hlv, hc⟩))
    refine ⟨sub.1, ?_⟩
    obtain ⟨rest, hr⟩ := i1 lv hlv
    simp only [tnode] at h1
    cases hl : lv[z.1.ι]? with
    | none =>
      rw [hl] at h1
      have := hC _ (sub.1 (List.mem_cons_of_mem _ List.mem_cons_self)) _ (h2 List.mem_cons_self) h1
      cases this
    | some x =>
      rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1, hl, h1, hl]; rfl
  have b : ∀ o : L.Note, o.calls ⊆ C → (leaves (es.map (·.tx)))[o.ι]? = some o.cm →
      ∃ z, (outputs es)[o.ι]? = some z ∧ z.2.1 = o.v := by
    intro o h1 h2
    rw [t1, List.getElem?_map, Option.map_eq_some_iff] at h2
    obtain ⟨z, hz, e⟩ := h2
    obtain ⟨en, he, hz'⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hz)
    have := Call.c2.inj (hC _ (wsub en he (List.mem_append_right _ (List.mem_map_of_mem hz'))) _
      (h1 (List.mem_cons_of_mem _ List.mem_cons_self)) e)
    exact ⟨z, hz, by rw [this]⟩
  have same : ∀ o ∈ inputs es, ∀ o' : L.Note, o'.calls ⊆ C → (leaves (es.map (·.tx)))[o'.ι]? = some o'.cm →
      o.ι = o'.ι → o = o' := fun o ho o' h1 h2 e =>
    note_eq hC (a o ho).1 h1 (Option.some.inj ((a o ho).2.symm.trans (e ▸ h2))) e
  have c : ((inputs es).map (·.ι)).Nodup :=
    (List.Nodup.of_map _ (t2 ▸ i3)).map_on fun o ho o' ho' e => same o ho o' (a o' ho').1 (a o' ho').2 e
  have d : ∀ o ∈ cl, o.ι ∉ (inputs es).map (·.ι) := by
    intro o ho hm
    obtain ⟨o', ho', e⟩ := List.mem_map.mp hm
    obtain rfl := same o' ho' o (csub o ho) (hcl.2 o ho).1 e
    exact (hcl.2 _ ho).2 (t2 ▸ List.mem_map_of_mem ho')
  refine ⟨fun o ho => (a o ho).2, fun o ho => b o (a o ho).1 (a o ho).2, c,
    fun o ho => ⟨d o ho, b o (csub o ho) (hcl.2 o ho).1⟩, ?_⟩
  have all : ∀ o ∈ inputs es ++ cl, ∃ z, (outputs es)[o.ι]? = some z ∧ z.2.1 = o.v := fun o ho =>
    (List.mem_append.mp ho).elim (fun ho => b o (a o ho).1 (a o ho).2) fun ho => b o (csub o ho) (hcl.2 o ho).1
  have nd : ((inputs es ++ cl).map (·.ι)).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨c, hcl.1, fun i hi j hj e => ?_⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hj
    exact d o ho (e ▸ hi)
  have le : ((inputs es ++ cl).map (·.v)).sum ≤ ((outputs es).map (·.2.1)).sum := by
    rw [← sum_index (outputs es)]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (s := ((inputs es ++ cl).map (·.ι)).toFinset) fun i hi => ?_)
    · rw [List.sum_toFinset _ nd, List.map_map]
      refine congrArg _ (List.map_congr_left fun o ho => ?_)
      obtain ⟨z, hz, e⟩ := all o ho
      simp [hz, e]
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      obtain ⟨z, hz, -⟩ := all o ho
      exact mem_range.mpr (List.getElem?_eq_some_iff.mp hz).1
  rw [List.map_append, List.sum_append] at le
  rw [t3]; unfold total; omega

/-! ### Key bound, deterministic parts -/
/-- Another port under the same nullifier collides under the cut hash. -/
theorem clear_port (tx : L.Tx) (i : ℕ) (y' : Hash) (o : L.Note) (t : Tie tx i y')
    (hn : tx.nfs[i]? = some o.nf) (ne : y' ≠ o.y) : Coll (fun c => L.cut (L.h c)) (.c6 y', .c6 o.y) :=
  ⟨fun e => ne (Call.c6.inj e), Option.some.inj (Eq.trans (Eq.symm t) hn)⟩
theorem y_inj {C : List L.Cl} (hC : NoColl L.h C) {o o0 : L.Note} (h : o.calls ⊆ C) (h0 : o0.calls ⊆ C)
    (e : o0.y = o.y) : o0 = o := by
  have e5 := Call.c5.inj (hC (.c5 o0.ak o0.α) (h0 (by simp [Note.calls])) (.c5 o.ak o.α) (h (by simp [Note.calls])) e)
  have e4 := Call.c4.inj (hC (.c4 o0.nk o0.cm o0.ι) (h0 (by simp [Note.calls])) (.c4 o.nk o.cm o.ι)
    (h (by simp [Note.calls])) e5.2)
  exact note_eq hC h0 h e4.2.1 e4.2.2
theorem key_eq {C : List L.Cl} (hC : NoColl L.h C) {sk : L.Key} {o : L.Note} {w : L.Key × Hash}
    (h : [.c5 o.ak o.α, .c5 (L.h (.c1 w.1)) w.2, .c1 w.1, .c1 sk] ⊆ C) (hak : o.ak = L.h (.c1 sk))
    (hw : Approval o.y w) : w.1 = sk := by
  have e5 := Call.c5.inj (hC (.c5 o.ak o.α) (h (by simp)) (.c5 (L.h (.c1 w.1)) w.2) (h (by simp)) hw)
  exact Call.c1.inj (hC _ (h (by simp)) _ (h (by simp)) (e5.1.symm.trans hak))
end Ledger
end TapeTheorems
