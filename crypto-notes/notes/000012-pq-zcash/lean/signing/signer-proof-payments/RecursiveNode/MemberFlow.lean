import RecursiveNode.HeadConverse
import LedgerRules.LiveBridge
/-! No lock on values: ANY max(t, 1) distinct members, in any order, are paid g a step and give fin; a single is linked in one step with no record. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (d g : Nat) (k : W4) (R : W → Prop) (p : Quo W) (al : Nat → W) (f u : W) (c : U)
/-- heads on the label f, each opening the state word of the one before; R: the u of each paid record -/
def Flow : Option W → List (CompiledCircuits.Vars W U Bool) → W → Prop
  | x, [], y => x = some y
  | x, v :: l, y => (v.b 0 = x.isSome ∧ v.b 2 = false ∧ v.w 0 = f) ∧ (∀ c ∈ headU (val o) v d g k (x.getD (zero o)), c.2.ok = true) ∧ (∀ a ∈ psU d g, v.b a → R (uU (val o) v a)) ∧ Flow (some (stU (val o) v d g k)) l y
def uOf (i : Nat) : W := o.H 202 [al i, (p.ks.getD i (f, f)).2]
/-- link j is the member at s j, if any -/
def vOf (on cl : Bool) (n : U) (m : List Bool) (s : Nat → Option Nat) : CompiledCircuits.Vars W U Bool := let i := fun j => (s ((j - (5 + 2 ^ d)) / (3 + d))).getD 0; let r := fun j => (j - (5 + 2 ^ d)) % (3 + d); let q := fun j => (pathOf o DomainTagNumber.kn d (p.lv o) (i j)).getD (r j - 3) (false, f)
  ⟨fun j => if j < 5 + 2 ^ d then [f, root o DomainTagNumber.kn d (p.lv o), p.hv, (raL o ((range g).map fun a => ((f, uOf o p al f ((s a).getD 0)), (s a).isSome))).1].getD j u else let y := p.ks.getD (i j) (f, f); [y.2, al (i j), y.1].getD (r j) (q j).2,
    fun j => [n, (val o).bits m, p.t].getD j c, fun j => if j < 5 + 2 ^ d then [on, false, false, cl, false].getD j (m.getD (j - 5) false) else if r j = 0 then (s ((j - (5 + 2 ^ d)) / (3 + d))).isSome else (q j).1⟩
variable {o d g k R p al f u c}
theorem bits0 (n) : (val o).bits (replicate n false) = 0 := congrArg UInt64.ofNat (by induction n with | zero => rfl | succ n i => exact congrArg (2 * · + 0) i : _ = 0)
theorem step_full {on cl n m s x} (l : m.length = 2 ^ d) (kl : p.ks.length ≤ 2 ^ d) : let v := vOf o d g p al f u c on cl n m s; let z := (range (g + 1)).filterMap s; let e := if on then n.toNat else max p.t.toNat 1
    (on → x = o.H 1074 [(val o).n2 n ((val o).bits m), p.au o d, f]) → (on = false → (val o).bits m = 0) → (∀ i ∈ s g, u = uOf o p al f i) → z.Nodup → z.length ≤ e → (cl → z.length = e) → (∀ i ∈ z, i < p.ks.length ∧ m.getD i false = false) →
    (∀ c ∈ headU (val o) v d g k x, c.2.ok = true) ∧ (∀ a ∈ psU d g, v.b a → ∃ i ∈ (range g).filterMap s, uU (val o) v a = uOf o p al f i) ∧ ∃ n' m', n'.toNat + ((range g).filterMap s).length = e ∧ m'.length = 2 ^ d ∧ (∀ i, m'.getD i false = true → m.getD i false = true ∨ i ∈ z) ∧
      stU (val o) v d g k = if cl then o.H 1072 [p.au o d, o.H 1071 [u, f, (val o).n c, kU (val o) k]] else o.H 1074 [(val o).n2 n' ((val o).bits m'), p.au o d, f] := by
  intro v z e a1 a2 a3 nd le cl' h
  have ix : ∀ j r, r < 3 + d → ¬ lkU d j + r < 5 + 2 ^ d ∧ (lkU d j + r - (5 + 2 ^ d)) / (3 + d) = j ∧ (lkU d j + r - (5 + 2 ^ d)) % (3 + d) = r := fun j r q => by
    rw [lkU, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt q, Nat.mod_eq_of_lt q]; omega
  have hd : ∀ j < 5, j < 5 + 2 ^ d := fun _ => Nat.lt_add_right _
  have b0 : ∀ j, v.b (lkU d j) = (s j).isSome := fun j => by have := ix j 0 (by omega); simp only [Nat.add_zero] at this; simp only [v, vOf, this, ite_true, ite_false]
  have w0 : ∀ j, v.w (lkU d j) = (p.ks.getD ((s j).getD 0) (f, f)).2 := fun j => by have := ix j 0 (by omega); simp only [Nat.add_zero] at this; simp only [v, vOf, this, ite_false]; rfl
  have uu : ∀ j, uU (val o) v (lkU d j) = uOf o p al f ((s j).getD 0) := fun j => by rw [uU, w0]; simp only [v, vOf, ix j 1 (by omega), ite_false]; rfl
  have pa : ∀ j, pth v (lkU d j + 3) d = pathOf o DomainTagNumber.kn d (p.lv o) ((s j).getD 0) := fun j => ext_getElem (by simp [pth]) fun i a b => by
    simp only [pathOf_length] at b; simp [pth, v, vOf, Nat.add_assoc, ix j (3 + i) (by omega), b]
  have mk : mkU v d = m := ext_getElem (by simp [mkU, l]) fun i a b => by simp [mkU, v, vOf, ← l, b]
  have fl : ∀ n ≤ g + 1, ((psU d n).filter v.b).map (plc v d) = (range n).filterMap s := fun n q => by
    rw [psU, filter_map, map_map, ← filterMap_eq_map, filterMap_filter]; refine filterMap_congr fun j m => ?_
    cases y : s j <;> simp [b0, y, plc, pa]
    exact bits_pathOf _ _ _ _ _ (Nat.lt_of_lt_of_le (h _ (mem_filterMap.2 ⟨j, mem_range.2 (Nat.lt_of_lt_of_le (mem_range.1 m) q), y⟩)).1 kl)
  have ln := fun n q => (length_map _).symm.trans (congrArg length (fl n q))
  have ⟨e0, e2, e3, e4, e5, e6⟩ : v.b 0 = on ∧ v.b 2 = false ∧ v.b 3 = cl ∧ v.w 0 = f ∧ v.w 4 = u ∧ auU (val o) v d = p.au o d := by simp [v, vOf, hd, auU, Quo.au]
  obtain ⟨y1, y2, y3, y4⟩ := head_full (o := o) (v := v) (d := d) (g := g) (k := k) (x := x) (by rw [e0, okU, e4, e6]; exact a1) (by rw [e0, mk]; cases on; exact a2 rfl; rfl)
    (by rw [chU_val (h := ⟨⟨on, f, [], []⟩, d, g, g, k, v, []⟩)]; simp only [psU, map_map, Function.comp_def, uu, b0, e4]; simp [v, vOf, hd, raL, Function.comp_def]) (by rw [b0, uu, e5]; cases y : s g; nofun; exact fun _ => a3 _ y) (by rw [e2]; nofun)
    (fl _ (Nat.le_refl _) ▸ nd) (by rw [ln _ (Nat.le_refl _), e0]; exact le) (by rw [ln _ (Nat.le_refl _), e0, e3]; exact cl') fun a q => by
      have r := h _ (fl _ (Nat.le_refl _) ▸ mem_map_of_mem q); refine ⟨?_, mk ▸ r.2⟩
      obtain ⟨j, t, rfl⟩ := mem_map.1 (mem_filter.1 q).1; obtain ⟨i, y⟩ := Option.isSome_iff_exists.1 (b0 j ▸ (mem_filter.1 q).2); have r := (h i (mem_filterMap.2 ⟨j, t, y⟩)).1
      have := climb_pathOf o DomainTagNumber.kn d (p.lv o) i (by simpa [Quo.lv]) (Nat.lt_of_lt_of_le r kl)
      rw [Climbs, pa, w0]; simpa [v, vOf, hd, ix j 2 (by omega), y, Quo.lv, r] using this
  rw [ln _ (Nat.le_succ _), e0] at y2; rw [fl _ (Nat.le_succ _), mk] at y4
  have sb : (range g).filterMap s ⊆ z := filterMap_subset _ (range_subset.2 (Nat.le_succ _))
  refine ⟨y1, forall_mem_map.2 fun j q b => ?_, _, _, y2, y3, fun i w => (y4 i w).imp_right (sb ·), by simp only [stU, hdU, finU, vU, okU, e2, e3, e4, e5, e6]; rfl⟩
  obtain ⟨i, y⟩ := Option.isSome_iff_exists.1 (b0 j ▸ b); exact ⟨i, mem_filterMap.2 ⟨j, q, y⟩, by rw [uu, y]; rfl⟩
variable (kl : p.ks.length ≤ 2 ^ d)
include kl
theorem flow_go (g0 : 0 < g) : ∀ j (s : List Nat) (x : Option W) n m, s.length ≤ g * (j + 1) → s.Nodup → m.length = 2 ^ d → (∀ i ∈ s, (i < p.ks.length ∧ m.getD i false = false) ∧ R (uOf o p al f i)) →
    x.elim (s.length = max p.t.toNat 1 ∧ (val o).bits m = 0) (fun x => s.length = n.toNat ∧ x = o.H 1074 [(val o).n2 n ((val o).bits m), p.au o d, f]) →
    ∃ l, l.length = j + 1 ∧ Flow o d g k R f x l (o.H 1072 [p.au o d, o.H 1071 [u, f, (val o).n c, kU (val o) k]]) := fun j s x n m a b e h w => by
  have z : ∀ n ≥ g, (range n).filterMap ((s.take g)[·]?) = s.take g := fun n q => by
    have : ∀ (l : List Nat) n, (range n).filterMap (l[·]?) = l.take n := fun l n => by induction n with | zero => rfl | succ n i => rw [range_succ, filterMap_append, i, take_add_one]; cases y : l[n]? <;> simp [y]
    rw [this, take_of_length_le (by simp; omega)]
  have q : s.length = if x.isSome then n.toNat else max p.t.toNat 1 := by cases x <;> exact w.1
  obtain ⟨y1, y2, n', m', y3, y4, y5, y6⟩ := step_full (o := o) (g := g) (k := k) (al := al) (u := u) (c := c) (on := x.isSome) (cl := j == 0) (n := n) (s := ((s.take g)[·]?)) (x := x.getD (zero o)) e kl (by cases x; nofun; exact fun _ => w.2)
    (by cases x; exact fun _ => w.2; nofun) (by rw [getElem?_eq_none (length_take_le ..)]; nofun) (by rw [z _ (Nat.le_succ _)]; exact b.sublist (take_sublist ..)) (by rw [z _ (Nat.le_succ _), ← q]; simp; omega) (by rw [z _ (Nat.le_succ _), ← q]; simp; rintro rfl; omega)
    (by rw [z _ (Nat.le_succ _)]; exact fun i y => (h i (mem_of_mem_take y)).1)
  rw [z _ (Nat.le_succ _)] at y5; rw [z _ (Nat.le_refl _)] at y2 y3; rw [← q] at y3
  suffices ∃ l, l.length = j ∧ Flow o d g k R f (some _) l _ from this.elim fun l y => ⟨_ :: l, congrArg (· + 1) y.1, by simp [vOf, Nat.lt_add_right], y1, fun a i b => (y2 a i b).elim fun i y => y.2 ▸ (h i (mem_of_mem_take y.1)).2, y.2⟩
  cases j with
  | zero => exact ⟨[], rfl, congrArg some y6⟩
  | succ j => exact flow_go g0 j (s.drop g) _ n' m' (by simp [Nat.mul_succ] at a ⊢; omega) (b.sublist (drop_sublist ..)) y4 (fun i y => (h i (mem_of_mem_drop y)).imp_left (.imp_right fun v => Bool.eq_false_iff.2 fun w =>
      (y5 i w).elim (Bool.eq_false_iff.1 v) fun w => disjoint_take_drop b (Nat.le_refl _) w y)) ⟨by simp at y3 ⊢; omega, y6⟩
/-- a list: j + 1 steps pay up to g (j + 1) members s; u is free -/
theorem flow_full (g0 : 0 < g) {j} {s : List Nat} (a : s.length ≤ g * (j + 1)) (b : s.Nodup) (t : s.length = max p.t.toNat 1) (h : ∀ i ∈ s, i < p.ks.length ∧ R (uOf o p al f i)) :
    ∃ l, l.length = j + 1 ∧ Flow o d g k R f none l (o.H 1072 [p.au o d, o.H 1071 [u, f, (val o).n c, kU (val o) k]]) :=
  flow_go kl g0 j s none 0 (replicate (2 ^ d) false) a b (by simp) (fun i m => ⟨⟨(h i m).1, by simp [getD, getElem?_replicate]; split <;> rfl⟩, (h i m).2⟩) ⟨t, bits0 _⟩
/-- a single: one step, no record -/
theorem single_full {i} (t : p.t.toNat ≤ 1) (h : i < p.ks.length) : ∃ v, Flow o d g k (fun _ => False) f none [v] (o.H 1072 [p.au o d, o.H 1071 [uOf o p al f i, f, (val o).n c, kU (val o) k]]) := by
  have z : (range g).filterMap (fun j => if j = g then some i else none) = [] := filterMap_eq_nil_iff.2 fun j m => ite_eq_right (Nat.ne_of_lt (mem_range.1 m))
  obtain ⟨y1, y2, _, _, -, -, -, y6⟩ := step_full (o := o) (g := g) (k := k) (al := al) (f := f) (u := uOf o p al f i) (c := c) (on := false) (cl := true) (n := 0) (m := replicate (2 ^ d) false) (s := fun j => if j = g then some i else none) (x := zero o) (by simp) kl nofun
    (fun _ => bits0 _) (by simp) (by simp [range_succ, z]) (by simp [range_succ, z]; omega) (by simp [range_succ, z]; omega) (by simp [range_succ, z, h, getElem?_replicate]; split <;> rfl)
  exact ⟨_, by simp [vOf, Nat.lt_add_right], y1, fun a m b => by simpa [z] using y2 a m b, congrArg some y6⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.flow_full
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.single_full
