import Proof.DistinctValues
import Proof.NodeInterfaces
import Validator.OuterHashes
/-! Unless there is a Pair, listed messages have distinct nonzero hashes. The other cases are two headers with one digest, and a preimage for the simulation trapdoor. -/
set_option linter.deprecated false
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables CompiledCircuits.FrameRows List
attribute [-instance] shpBuilt
attribute [local instance] shpR
variable {S : Set Call} {Λ : List (List U)}
/-- a is listed: as a lane, or short and spelled in calls -/
def Li (S : Set Call) (Λ : List (List U)) (a : Ca) : Prop := if 64 ≤ a.1 ∧ a.1 ≤ 66 then lanesQuad (dial c0).chid a.1 a.2 ∈ Λ else
  (0 < a.2.length ∧ a.2.length ≤ 30) ∧ (∀ u ∈ (Msg.run c0 (a.1, a.2.map ofW)).1, u ∈ S) ∧ (a.1 = 1044 → stepC a.2 ∈ S)
theorem li_spell {l} (a : ∀ u ∈ (spell c0 l).1, u ∈ S) (b : (spell c0 l).2 ⊆ Λ) {x} (m : x ∈ l) (s : 0 < x.2.length ∧ x.2.length ≤ 30) (k : x.1 = 1044 → stepC x.2 ∈ S) : Li S Λ x := by
  unfold Li; split
  · exact b (mem_map_of_mem (mem_filter.2 ⟨m, decide_eq_true ‹_›⟩))
  · exact ⟨s, fun u v => a u (mem_flatMap.2 ⟨x, mem_filter.2 ⟨m, by simp; omega⟩, v⟩), k⟩
theorem casc_start (c : CompiledCircuits.Cfg) (o') : let o := opsQuadK c.nt c.chid c.chid QuadByteHash.p12; o.H 1043 [zero o] = casc o' (cE c 9) [] := by rw [casc, cE, if_pos rfl]
variable (re : RealEq) (ke : KecEq) (he : HEq) (p : (dial c0).chid = toW c0.chid) (n : ¬ Pair hS (In' S Λ))
include he p in
theorem li_tag {a} (d : a.1 < 64 ∨ 68 < a.1) (l : Li S Λ a) : ∃ u, Sp S u (wds a) ∧ toW (real u).1 = I0R.o.H a.1 a.2 := by
  rw [Li, if_neg (by omega)] at l; obtain ⟨u, x, y⟩ := sp_msg l.2.1
  refine ⟨u, x, ?_⟩; rw [y, he _ _ _ (by simpa [← length_pos_iff] using l.1.1) (by simpa using l.1.2), ← p, map_map]; erw [map_id]; exact (opsQuad_other _ _ _ _ d _).symm
include re ke he p n
theorem nc_li (z : Li S Λ (1043, [zero I0R.o])) (D) (h : ∀ a ∈ D, domD a ∧ Li S Λ a) : NC I0R.o.H (zero I0R.o) D ∧ NC I0R.x.o.H (zero I0R.o) (rt I0R.x.o (cE (dial c0) 9) D) := by
  have r : ∀ a ∈ D, ∃ x, In' S Λ x ∧ Cd S (dial c0).chid x a ∧ toW (hS x) = I0R.o.H a.1 a.2 := fun a m => by
    obtain ⟨d | d, l⟩ := h a m; obtain ⟨u, x, y⟩ := li_tag he p d.1 l; exact ⟨.inl u, x.1, .tag d.2 x, y⟩
    have e : (64 ≤ a.1 ∧ a.1 ≤ 66) ∧ (lanesQuad (dial c0).chid a.1 a.2).length = 21 := by obtain ⟨_, _⟩ := a; cases d <;> exact ⟨by simp, rfl⟩
    exact ⟨.inr _, ⟨(if_pos e.1).mp l, e.2⟩, .ln d rfl, (ke _ e.2).trans ((LedgerRules.Safe.readsQuad ..).g a d).symm⟩
  have nw : ∀ w, (LedgerRules.ChainCircuits.val I0R.x.o).n w = ⟨w, 0, 0, 0⟩ := fun w => n2_quad 0 .z .z QuadByteHash.p12 w 0
  have v : ∀ l, toW (real (stepC l)).1 = I0R.x.o.H 1044 l := fun l => by simp only [Inst.x, ite_true]; rw [← re]; rfl
  have t : ∀ l, cascC I0R.x.o (cE (dial c0) 9) l ⊆ D → ∃ u, Tied S u ∧ toW (real u).1 = casc I0R.x.o (cE (dial c0) 9) l ∧ ∀ x r, l = x :: r → u = stepC (CachedHistory.dg I0R.x.o (casc I0R.x.o (cE (dial c0) 9) r) x.1 x.2).2 := fun l s => by
    induction l with
    | nil => obtain ⟨u, x, y⟩ := li_tag he p (.inr (by decide)) z; exact ⟨u, x.1, y.trans (casc_start (dial c0) _), nofun⟩
    | cons x l i => obtain ⟨u, a, b, -⟩ := i (cons_subset.1 s).2; exact ⟨_, .next (((if_neg (by decide : ¬ (64 ≤ 1044 ∧ 1044 ≤ 66))).mp (h _ (cons_subset.1 s).1).2).2.2 rfl) a (congrArg ofW b.symm), v _, by rintro _ _ ⟨⟩; rfl⟩
  refine ⟨nc_of n r, nc_of (pk := (dial c0).chid) n fun a m => ?_⟩
  by_cases e : a.1 = 1044; swap; rw [x_other _ e]; exact r a (rt_sub m)
  obtain ⟨x, l, s, rfl⟩ := rt_key m e; obtain ⟨u, a, -, b⟩ := t _ s; cases b _ _ rfl
  exact ⟨.inl _, a, by rw [CachedHistory.dg, nw]; exact .key rfl, v _⟩
omit ke he p n
theorem kh_cut (k n m) : kh (fV realC) 0 n (((range n).map m).getD · 0) k = kh (fV realC) 0 n m k := by
  have q : FrameRows.q4 0 n (((range n).map m).getD · 0) = FrameRows.q4 0 n m := by
    have : (fun i => if i < n then ((range n).map m).getD i 0 else 0) = fun i => if i < n then m i else (0 : TowerField.K) := funext fun i => by split <;> simp [*]
    unfold FrameRows.q4; rw [this]
  have g : ∀ c i s, FrameRows.go (fV realC) 0 n (((range n).map m).getD · 0) i c s = FrameRows.go (fV realC) 0 n m i c s := fun c => by induction c <;> simp only [FrameRows.go, implies_true, *]
  simp only [kh, g]
/-- listed headers with one digest agree -/
theorem hd_same (c : Cl S) (k : kA = toD (dk "pq shielded testagg")) {a b : ℕ × Asg} (s : ∀ x ∈ [a, b], (128 < x.1 ∧ x.1 ≤ 256) ∧ ∀ u ∈ hdC x.1 x.2, u ∈ S)
    (e : kh (fV realC) 0 a.1 a.2 kA = kh (fV realC) 0 b.1 b.2 kA) {i} (l : i < a.1 ∧ i < b.1) : a.2 i = b.2 i := by
  simp only [forall_mem_cons, hdC, forall_mem_map, k] at s e
  have := head_inj (m := (range a.1).map a.2) (m' := (range b.1).map b.2) rfl c (by simp; omega) (by rw [re, RecursiveGate.xof_kh _ _ _ (by simpa using s.1.1), RecursiveGate.xof_kh _ _ _ (by simpa using s.2.1.1)]; simpa only [length_map, length_range, kh_cut re] using e)
    (by simp only [forall_mem_cons]; exact ⟨s.1.2, s.2.1.2, nofun⟩)
  simpa [l] using congrArg (·.getD i 0) this
attribute [local irreducible] CompiledCircuits.check tableC kT trap real shOk txOk trapW dk in
/-- a table that opens the trapdoor shows the call -/
theorem pre_trap {A : Adv} {b ca i w q} {C : List Call} (o : okE c0 A = true) (k : kT = toD (dk "pq shielded testtd")) (m : i ∈ ids) (t : oneOk (dial c0) b A.d ca i = true) (r : Rows b A.d.xb i w)
    (s : ∀ u, GenericNodeText.On (RecursiveGate.Blk (capR i) w) u → ofCu u ∈ C) (h : FrameRows.Pre kT (trap (dial c0).nt (dial c0).chid 0) (trap (dial c0).nt (dial c0).chid 4) (ob (dial c0) b A.d.f q (i, w))) : ∃ u ∈ C, Trap c0 u := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, List.isEmpty_iff] at o
  rw [FrameRows.Pre, ← re, k, ← o.2.1, ← o.2.2.1] at h
  generalize e : Leaf.d4 _ 308 = y at h; replace h : real (trapC (ofD y)) = (w4 (trapW c0) 0, w4 (trapW c0) 4) := Prod.ext (toD_inj (congrArg Prod.fst h)) (toD_inj (congrArg Prod.snd h))
  by_cases j : i ∈ [65, 16, 17, 18]
  · have := o.1 i j; simp only [forall_mem_cons] at this
    obtain rfl : toD 0 = y := by rw [← e]; simp only [Leaf.d4, Ob.σ, DerivationTables.ob, Nat.zero_add, Nat.reduceAdd, this]; rfl
    exact (o.2.2.2 (congrArg Prod.fst h)).elim
  have u : wide i = false ∧ (fr (dial c0) i).tp = true := (by decide : ∀ i ∈ ids, i ∉ [65, 16, 17, 18] → wide i = false ∧ decide (i ≠ 65 ∧ !wide i) = true) i m j
  simp only [oneOk, DerivationTables.Rows, u.1, Bool.false_eq_true, ite_false, Bool.and_eq_true] at t r
  have z : ∀ x ∈ (FrameRows.stm (fr (dial c0) i)).zs, GenericNodeText.Cov (RecursiveGate.Blk (capR i) w) ((A.d.f i).2.env w realC fun _ _ => []) x := by
    have f := t.2.1; unfold frOk at f; split at f <;> exact (GenericNodeText.check_on (fun _ _ _ _ _ _ _ x => real_graph _ _ _ _ _ _ _ x.1) _ r.1 (RecursiveGate.blk_bk r.2.1) f (tableC_holds r.2.2) :)
  simp only [FrameRows.stm, u.2, ite_true] at z
  have := (z _ (.tail _ (.tail _ (.tail _ (mem_append_left _ (mem_append_right _ (.head _))))))).1.1.1.1.2 rfl
  exact ⟨trapC (ofD y), by have := s _ this; rw [show (fr (dial c0) i).kt = _ from k] at this; subst e; exact this, rfl, by unfold trapW at h; exact h⟩
end ReadStatement
