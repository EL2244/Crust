import Proof.RunParts
import Proof.AcceptanceForm
import RecursiveGate.RowsTest
import LedgerRules.ChildHonestInstance
import ServiceChild.HonestLogTest
/-! The hypothesis of End, decided on provers' tables. -/
set_option linter.deprecated false
namespace ReadStatement
open List
section
variable (V : Validator) (fl : List ByteArray) (ad : ByteArray)
/-- y is accepted, and is a true fold or has its table in l -/
def Serves (l : List (Fin 512 × Table)) (y : Item) : Prop := ∃ z ∈ V.acc real (keyOf fl) (lits :: fl) y,
  if z.ds = [] then V.sat fl ⟨y, z.kind, []⟩ else ∃ v, (z.kind, v) ∈ l ∧ v.length = (V.code z.kind 0).k ∧ V.sat fl ⟨y, z.kind, v⟩
def Below : List (Fin 512 × Table) → Prop
  | [] => True
  | o :: l => (∀ y ∈ V.kids fl ad o.1 o.2, Serves V fl l y) ∧ Below l
variable {V fl ad}
theorem Owed.mono {C l L L'} (h : Owed V C fl l L) (s : L ⊆ L') : Owed V C fl l L' := fun y m z a => by
  have := h y m z a; split at this <;> simp only [*, if_true, if_false]; exact this.imp fun _ x => ⟨s x.1, x.2⟩
open Classical in
theorem Below.ext : ∀ {l}, Below V fl ad l → ∀ Y : List Item, ∃ L, Ext V fl ad L ∧ (∀ e ∈ L, (e.kind, e.v) ∈ l) ∧ ∀ C, Owed V C fl (Y.filter (Serves V fl l)) L
  | [], _, Y => ⟨[], trivial, nofun, fun C y m z a => by
    obtain ⟨_, e, s⟩ := of_decide_eq_true (mem_filter.1 m).2; cases e.symm.trans (a.1 _ fun _ _ => rfl); split at s <;> simp_all⟩
  | o :: l, h, Y => by
    obtain ⟨L, e, t, w⟩ := h.2.ext (Y ++ V.kids fl ad o.1 o.2)
    have k : ∀ A : List Item, (∀ y ∈ A, V.sat fl ⟨y, o.1, o.2⟩) → Ext V fl ad (A.map (⟨·, o.1, o.2⟩) ++ L) := fun A => A.rec (fun _ => e) fun y A i s => ⟨s y (.head _),
      fun u m => (w _).mono (subset_append_right ..) u (mem_filter.2 ⟨mem_append_right _ m, decide_eq_true (h.1 u m)⟩), i fun u m => s u (.tail _ m)⟩
    refine ⟨_, k (Y.filter fun y => V.sat fl ⟨y, o.1, o.2⟩) fun y m => of_decide_eq_true (mem_filter.1 m).2, forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => .head _, fun e m => .tail _ (t e m)⟩, fun C y m z a => ?_⟩
    obtain ⟨j, p⟩ := mem_filter.1 m; obtain ⟨_, u, s⟩ := of_decide_eq_true p; cases u.symm.trans (a.1 _ fun _ _ => rfl)
    split at s; · rwa [if_pos ‹_›]
    obtain ⟨v, x, n, q⟩ := s; obtain rfl | x := mem_cons.1 x
    · rw [if_neg ‹_›]; exact ⟨_, mem_append_left _ (mem_map_of_mem (mem_filter.2 ⟨j, decide_eq_true q⟩)), n⟩
    · exact (w C).mono (subset_append_right ..) y (mem_filter.2 ⟨mem_append_left _ j, decide_eq_true ⟨z, u, by rw [if_neg ‹_›]; exact ⟨v, x, n, q⟩⟩⟩) z a
end
/-- A table in the files: outer ones are blocks of st words, inner ones (st = 0) are limbs. -/
structure Ob where (kind : Fin 512) (st : ℕ) (w : ByteArray)
variable (pk κ : W) (F : Fl) (A : Adv)
def Ob.k (o : Ob) : ℕ := ((mkR 0).code o.kind 0).k
def Ob.t (o : Ob) (i : ℕ) : U := if o.st = 0 then RecursiveGate.wu o.w i else RecursiveGate.wt o.st o.w i
def Ob.tab (o : Ob) : Fin 512 × Table := (o.kind, (range o.k).map o.t)
def Ob.x (o : Ob) : List TowerField.K := (range 8).map fun j => RecursiveGate.asg o.st o.w (168 + j)
/-- the table fits, and an outer one meets its rows -/
def Ob.ok (o : Ob) : Bool := let i := o.kind.1; let G := F.rg 0; if o.st = 0 then 192 ≤ i ∧ o.w.size / 8 ≤ o.k else
  (i ∈ CompiledCircuits.DerivationTables.ids ∧ o.w.size / 8 ≤ o.st * capR i ∧ 256 * capR i ≤ o.k) && RecursiveGate.rowsB o.st o.w (G.C i) G.k (G.sh i).isRight (G.s i).nb o.x
def Ob.sat (o : Ob) (y : Item) : Bool := if o.st ≠ 0 then NodeTexts.stm (y.getD · 0) = o.x else (range 8).all (fun j => y.getD (54 + 6 * j) 0 ≤ 1) &&
  if o.kind.1 < 256 then CompiledCircuits.ServiceLog.hold ⟨4096, ServiceProof.T o.t, fun j => y.getD (43 + j) 0, toW pk, LedgerRules.ChainCircuits.QuadByteHash.p12⟩ else CompiledCircuits.HistoryLog.hold ⟨16384, HistoryProof.T o.t, fun j => y.getD (43 + j) 0, toW pk, LedgerRules.ChainCircuits.QuadByteHash.p12⟩
/-- the claims of each distinct slot are true -/
def satF (i : ℕ) (y : Item) : Bool := let a := y.toArray
  (LedgerRules.BackendDecider.par (fun b : Array U => let j := (b.getD 0 0).toNat % 32; (((F.rg 0).s j).nb ≤ 56 ∧ (F.rg 0).np j ≤ 500) && (range 3).all fun t => NodeTexts.res F j (b.getD · 0) t = 0) ((range (CompiledCircuits.DerivationTables.kids (S := shpR) i).length).map fun j => a.extract (16 + 1536 * j) (1552 + 1536 * j)).eraseDups.toArray).all id
def serves (l : List Ob) (y : Item) : Bool := (if y.headD 0 < 3 then NodeTexts.acc lits F real κ y else accI pk real y).any fun z =>
  if z.ds = [] then let i := NodeTexts.num y 1; (z.kind = kd (66 + i) ∧ i ∈ CompiledCircuits.DerivationTables.ids) && satF F i y else l.any fun o => o.kind = z.kind && o.sat pk y
def Ob.kids (o : Ob) : List Item := if o.kind.1 < 66 then kidsN F A o.kind o.t ++ kidsI pk A o.kind o.t else []
def all (l : List Ob) (Y : List Item) : Bool := (LedgerRules.BackendDecider.par (serves pk κ F l) Y.toArray).all id
def below : List Ob → Bool
  | [] => true
  | o :: l => o.ok F && all pk κ F l (o.kids pk F A) && below l
variable {pk κ F A} {fl : List ByteArray} {ad : ByteArray} {o : Ob}
theorem res_congr {G : RecursiveGate.Rg} {j b b'} (h : ∀ c < 1536, b c = b' c) (l : (G.s j).nb ≤ 56 ∧ G.np j ≤ 500) (t) : NodeTexts.resG G j b t = NodeTexts.resG G j b' t := by
  have e : ∀ o n, o + 3 * n ≤ 1536 → NodeTexts.el3 b o n = NodeTexts.el3 b' o n := fun o n u => Array.map_congr_left fun i m => by have := Array.mem_range.1 m; rw [h, h, h] <;> omega
  simp (disch := omega) only [NodeTexts.resG, e]
attribute [local irreducible] RecursiveGate.rowsB capR codeN codeI dec keyOf adv NodeTexts.resG Ob.k NodeTexts.acc accI kidsN kidsI CompiledCircuits.HistoryLog.hold CompiledCircuits.ServiceLog.hold NodeTexts.ok chain real lits
theorem Ob.far {i} (s : o.st ≠ 0) {n} (h : o.w.size / 8 ≤ o.st * n) (l : 256 * n ≤ i) : o.t i = 0 := by
  rw [Ob.t, if_neg s, RecursiveGate.wt, RecursiveGate.wu]; split; swap; rfl
  exact if_neg (by have := Nat.mul_le_mul_left o.st (show n ≤ i / 256 by omega); omega)
theorem Ob.get (h : o.ok F = true) : (o.tab.2.getD · 0) = o.t := funext fun i => by
  by_cases l : i < o.k; · simp [Ob.tab, l]
  rw [getD_eq_default _ _ (by simpa [Ob.tab] using l)]; unfold Ob.ok at h; split_ifs at h with s
  · rw [Ob.t, if_pos s, RecursiveGate.wu, if_neg (by have := of_decide_eq_true h; omega)]
  · have := of_decide_eq_true (Bool.and_eq_true_iff.1 h).1; exact (Ob.far s this.2.1 (by omega)).symm
theorem kids_eq {i v t} (e : A ∈ adv (dec fl) ad) (g : (v.getD · 0) = t) : (mkR pk).kids fl ad i v = if i.1 < 66 then kidsN (dec fl) A i t ++ kidsI pk A i t else [] := by
  simp only [mkR, Option.mem_def.1 e, Option.elim, fun_arr, g]
variable (k : CodeK) (m : InMet pk (mkR pk)) (a : NodeTexts.ok (dec fl) = true)
include k m a
theorem Ob.sat_ok {y} (h : o.ok (dec fl) = true) (s : o.sat pk y = true) : (mkR pk).sat fl ⟨y, o.kind, o.tab.2⟩ := by
  have g := Ob.get h; unfold Ob.ok at h; unfold Ob.sat at s; by_cases z : o.st = 0
  · rw [if_pos z] at h; rw [if_neg (not_not.2 z), Bool.and_eq_true, all_eq_true, ← g] at s; have := of_decide_eq_true h
    refine m _ _ _ _ (fun j u => of_decide_eq_true (s.1 j (mem_range.2 u))) ?_; split_ifs at s
    exacts [.inr ⟨this.1, ‹_›, CompiledCircuits.ServiceLog.hold_ok s.2⟩, .inl ⟨by omega, CompiledCircuits.HistoryLog.hold_ok s.2⟩]
  · rw [if_neg z, Bool.and_eq_true, decide_eq_true_eq] at h; rw [if_pos z, decide_eq_true_eq] at s
    rw [show o.kind = kd o.kind from Fin.ext (NodeTexts.kd_v o.kind.2).symm]; refine (NodeTexts.sat_rows (noded pk k) a h.1.1 0).2 ?_
    rw [g, s, show tabA o.kind o.t = RecursiveGate.asg o.st o.w from funext fun i => ?_]; exact RecursiveGate.rowsB_ok _ _ h.2
    have : (o.t i).toBitVec = RecursiveGate.asg o.st o.w i := by rw [Ob.t, if_neg z]; rfl
    rw [tabA, ← this]; split; rfl; rw [Ob.far z h.1.2.1 (by omega)]; rfl
theorem all_ok {l Y} (b : ∀ o ∈ l, Ob.ok (dec fl) o = true) (h : all pk (keyOf fl) (dec fl) l Y = true) : ∀ y ∈ Y, Serves (mkR pk) fl (l.map Ob.tab) y := fun y u => by
  obtain ⟨z, e, s⟩ := Option.any_eq_true _ _ |>.1 (par_all.1 h y u); refine ⟨z, by simpa only [mkR, accN, okA, tail_cons, headD_cons, Option.mem_def, a, if_true] using e, ?_⟩
  split_ifs at s ⊢
  · simp only [satF, Bool.and_eq_true, decide_eq_true_eq, par_all, mem_eraseDups, forall_mem_map, all_eq_true, mem_range] at s
    rw [s.1.1, NodeTexts.sat_fold (noded pk k) a s.1.2]; intro p v b _ t w; have := s.2 p.2 (snd_lt_of_mem_zipIdx v)
    have q : ∀ c < 1536, b c = (y.toArray.extract (16 + 1536 * p.2) (1552 + 1536 * p.2)).getD c 0 := fun c l => by simp [b, show c < 1552 + 1536 * p.2 - (16 + 1536 * p.2) by omega]
    rw [q 0 (by omega)]; exact (res_congr q this.1 t).trans (this.2 t w)
  · obtain ⟨o, v, s⟩ := any_eq_true.1 s; rw [Bool.and_eq_true, decide_eq_true_eq] at s
    exact s.1 ▸ ⟨_, mem_map_of_mem v, (length_map _).trans (length_range.trans (by unfold Ob.k; rfl)), Ob.sat_ok k m a (b o v) s.2⟩
theorem below_ok (e : A ∈ adv (dec fl) ad) : ∀ {l}, below pk (keyOf fl) (dec fl) A l = true → (∀ o ∈ l, Ob.ok (dec fl) o = true) ∧ Below (mkR pk) fl ad (l.map Ob.tab)
  | [], _ => ⟨nofun, trivial⟩
  | o :: l, h => by
    simp only [below, Bool.and_eq_true] at h; have i := below_ok e h.2
    exact ⟨forall_mem_cons.2 ⟨h.1.1, i.1⟩, (kids_eq e (Ob.get h.1.1)).symm ▸ all_ok k m a i.1 h.1.2, i.2⟩
end ReadStatement
