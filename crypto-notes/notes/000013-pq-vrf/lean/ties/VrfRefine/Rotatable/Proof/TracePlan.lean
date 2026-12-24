import VrfRefine.Rotatable.Proof.TraceWires
/-! # The plan of the trace: no live wire shares its register -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At
variable {c : list.circuit.Circuit} {rows keys top e : ℕ} {x : Built} {t : list.trace.Trace} {V : ℕ → ℕ → K}

deriving instance Inhabited for list.trace.Instruction
/-- The register of wire n. -/
def reg (p : List list.trace.Instruction) (n : ℕ) : U32 := p[n]!.target
/-- The instruction for wire n. -/
def Orders (x : Built) (p : List list.trace.Instruction) (n : ℕ) : Prop := p[n]!.kind.val = x.1[n]!.kind ∧ (Kept x n → p[n]!.keep) ∧
  if 2 ≤ x.1[n]!.kind then p[n]!.left = reg p x.1[n]!.left ∧ p[n]!.right = reg p x.1[n]!.right else p[n]!.left.val = x.1[n]!.left
/-- The number of kept wires below n. -/
def before (p : List list.trace.Instruction) (n : ℕ) : ℕ := (p.take n).countP (·.keep)
/-- The plan for the wires below k. -/
structure PlannedTo (x : Built) (k : ℕ) (p : List list.trace.Instruction) (free : List U32) (count : ℕ) (cols : List Usize)
    (width : ℕ) : Prop where
  (program : p.length = k) (columns : cols.length = k) (orders : ∀ n < k, Orders x p n)
  (col : ∀ n < k, cols[n]!.val = before p n) (width : width = before p k) (alloc : Alloc (Feeds x) k k (reg p) free count)
/-- The plan of t (all but its values) suits the circuit x. -/
def Planned (t : list.trace.Trace) (x : Built) : Prop :=
  ∃ free, PlannedTo x x.1.length t.program.val free t.registers.val t.columns.val t.width.val
theorem Planned.values (h : Planned t x) (v) : Planned { t with values := v } x := h
theorem before_le (p n) : before p n ≤ n := List.countP_le_length.trans (List.length_take_le ..)
theorem before_succ {p : List list.trace.Instruction} {n} (h : n < p.length) :
    before p (n + 1) = before p n + if p[n]!.keep then 1 else 0 := by
  rw [before, List.take_succ_eq_append_getElem h, List.countP_append, getElem!_pos p n h]; simp [before, List.countP_cons]
theorem before_push {p : List list.trace.Instruction} {n} (h : n ≤ p.length) (a) : before (p ++ [a]) n = before p n := by
  rw [before, List.take_append_of_le_length h, before]
theorem PlannedTo.push (h : Holds c rows keys top x) {k p free count cols width} (hk : k < x.1.length)
    (q : PlannedTo x k p free count cols width) {free' count' width'} (a : list.trace.Instruction) (w : Usize) (hw : w.val = width)
    (al : Alloc (Feeds x) k (k + 1) (reg p) free' count)
    (hr : free'.getLast? = some a.target ∧ count' = count ∨ free' = [] ∧ a.target.val = count ∧ count' = count + 1)
    (kind : a.kind.val = x.1[k]!.kind) (keep : Kept x k → a.keep) (hw' : width' = width + if a.keep then 1 else 0)
    (ops : if 2 ≤ x.1[k]!.kind then a.left = reg p x.1[k]!.left ∧ a.right = reg p x.1[k]!.right else a.left.val = x.1[k]!.left) :
    PlannedTo x (k + 1) (p ++ [a]) free'.dropLast count' (cols ++ [w]) width' := by
  have lp := q.program; have lc := q.columns
  have get (n) (hn : n ≤ k) : (p ++ [a])[n]! = if n = k then a else p[n]! := by rw [push_at _ _ _ (by omega), lp]
  have old (n) (hn : n < k) : reg (p ++ [a]) n = reg p n := by rw [reg, get n hn.le, if_neg hn.ne, reg]
  refine ⟨by simp [lp], by simp [lc], fun n hn => ?_, fun n hn => ?_, ?_, al.take hr fun n hn => ?_⟩
  · have ops' (b : list.trace.Instruction) (z : if 2 ≤ x.1[n]!.kind then b.left = reg p x.1[n]!.left ∧ b.right = reg p x.1[n]!.right
        else b.left.val = x.1[n]!.left) : if 2 ≤ x.1[n]!.kind then b.left = reg (p ++ [a]) x.1[n]!.left ∧
        b.right = reg (p ++ [a]) x.1[n]!.right else b.left.val = x.1[n]!.left := by
      split_ifs at z ⊢ with y
      · have := h.earlier (show n < _ by omega) y
        rwa [old _ (by omega), old _ (by omega)]
      · exact z
    rw [Orders, get n (by omega)]
    by_cases z : n = k
    · rw [if_pos z]; subst z; exact ⟨kind, keep, ops' a ops⟩
    · obtain ⟨a1, a2, a3⟩ := q.orders n (by omega); rw [if_neg z]; exact ⟨a1, a2, ops' _ a3⟩
  · rw [push_at _ _ _ (by omega), before_push (by omega), lc]
    split_ifs with z
    exacts [by rw [hw, q.width, z], q.col n (by omega)]
  · rw [before_succ (by simp [lp]), before_push lp.ge, get k le_rfl, if_pos rfl, hw', q.width]
  · rw [reg, get n hn]; split_ifs <;> rfl
theorem trace_new_spec (h : Holds c rows keys top x) : list.trace.Trace.new c ⦃ t => Planned t x ⦄ := by
  have hl := h.length; have := h.formed.small; have := usize_big
  unfold list.trace.Trace.new
  step with kept_spec h as ⟨kp, k1, k2⟩; step with last_uses_spec h as ⟨lu, l1, l2⟩
  refine spec_bind (index_loop _ (fun k y => PlannedTo x k y.1.val y.2.1.val y.2.2.1.val y.2.2.2.1.val y.2.2.2.2.val ∧
      y.2.2.1.val ≤ k ∧ y.2.1.val.length ≤ 2 * k)
    (fun y => ∃ free, PlannedTo x x.1.length y.1.val free y.2.1.val y.2.2.1.val y.2.2.2.val) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · refine ⟨⟨by simp [alloc.vec.Vec.with_capacity], by simp, by simp, by simp, by simp [before], ?_⟩, by simp, by simp⟩
    constructor <;> simp
  · rintro i it it' ⟨p, free, count, cols, width⟩ hi e ⟨q, b1, b2⟩
    dsimp only at q b1 b2
    have hi : i.val < x.1.length := by simpa [hl] using hi
    have lp := q.program; have lc := q.columns; have := q.width; have := before_le p.val i.val
    loop_body list.trace.Trace.new_loop.body e
    obtain ⟨a1, a2, a3, -⟩ := h.fields hi
    step as ⟨n, hn⟩
    rw [← hn] at a1 a2 a3
    refine spec_bind (Pₘ := fun y => Alloc (Feeds x) i.val (i.val + 1) (reg p.val) y.1.val count.val ∧ y.1.val.length ≤ 2 * i.val + 2 ∧
      y.2.1 = it' ∧ if 2 ≤ x.1[i.val]!.kind then y.2.2.1 = reg p.val x.1[i.val]!.left ∧ y.2.2.2 = reg p.val x.1[i.val]!.right
        else y.2.2.1.val = x.1[i.val]!.left) ?_ ?_
    · split
      · rename_i k
        have k : 2 ≤ x.1[i.val]!.kind := by scalar_tac
        obtain ⟨l, r⟩ := h.earlier hi k
        have e1 := cast32 n.left; have e2 := cast32 n.right
        step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨j, hj⟩
        rw [e1, a2] at hu hj; rw [e2, a3] at hv
        have hu : u.target = reg p.val x.1[i.val]!.left := by rw [hu, reg]
        have hv : v.target = reg p.val x.1[i.val]!.right := by rw [hv, reg]
        have fin {w} (f : Feeds x w i.val) (z : lu.val[w]! = i) (hw : w < i.val) :
            w < i.val ∧ Feeds x w i.val ∧ ∀ g, i.val < g → ¬ Feeds x w g := ⟨hw, f, fun g hg s => by have := l2 w g s; rw [z] at this; omega⟩
        refine spec_bind (Pₘ := fun f => f.val = free.val ++ (if j = i then [x.1[i.val]!.left] else []).map (reg p.val)) ?_ fun f hf => ?_
        · split_ifs
          · step as ⟨f, hf⟩; simp [hf, hu]
          · simp
        have lf : f.val.length ≤ 2 * i.val + 1 := by rw [hf]; split_ifs <;> simp <;> omega
        step as ⟨j', hj'⟩
        rw [e2, a3] at hj'
        refine spec_bind (Pₘ := fun f' => f'.val = f.val ++
          (if j' = i ∧ x.1[i.val]!.right ≠ x.1[i.val]!.left then [x.1[i.val]!.right] else []).map (reg p.val)) ?_ fun f' hf' => ?_
        · have : (n.right != n.left) = true ↔ x.1[i.val]!.right ≠ x.1[i.val]!.left := by rw [← a2, ← a3]; simp [UScalar.eq_equiv]
          simp only [this]
          split_ifs with z1 z2 z3 <;> try tauto
          · step as ⟨f', hf'⟩; simp [hf', hv]
          all_goals simp
        refine (spec_ok _).2 ⟨?_, by rw [hf']; split_ifs <;> simp <;> omega, rfl, by rw [if_pos k]; exact ⟨hu, hv⟩⟩
        rw [hf', hf, List.append_assoc, ← List.map_append]
        have fl := fun z => fin (w := x.1[i.val]!.left) ⟨hi, k, .inl rfl⟩ z l
        have fr := fun z => fin (w := x.1[i.val]!.right) ⟨hi, k, .inr rfl⟩ z r
        rw [← hj] at fl; rw [← hj'] at fr
        refine q.alloc.release _ ?_ ?_ <;> split_ifs with z1 z2 z3 <;>
          simp only [List.append_nil, List.nil_append, List.cons_append, List.forall_mem_cons, List.not_mem_nil, List.nodup_cons,
            List.mem_singleton, List.nodup_nil, forall_eq] <;> tauto
      · rename_i k
        have k : ¬ 2 ≤ x.1[i.val]!.kind := by scalar_tac
        exact (spec_ok _).2 ⟨by simpa using q.alloc.release [] (by simp) (by simp), by dsimp only; omega, rfl, by rw [if_neg k]; exact a2⟩
    rintro ⟨f, _, l, r⟩ ⟨al, lf, rfl, ops⟩
    dsimp only at al lf ops
    step as ⟨o, f', ho, hf⟩
    refine spec_bind (Pₘ := fun g => f.val.getLast? = some g ∨ f.val = [] ∧ g = count) ?_ fun g hg => ?_
    · cases o
      exacts [(spec_ok _).2 (.inr ⟨List.getLast?_eq_none_iff.1 ho.symm, rfl⟩), (spec_ok _).2 (.inl ho.symm)]
    refine spec_bind (Pₘ := fun z => (f.val.getLast? = some g ∧ z.val = count.val ∨ f.val = [] ∧ g.val = count.val ∧ z.val = count.val + 1))
      ?_ fun z hz => ?_
    · split_ifs with y
      · step as ⟨z, hz⟩
        refine .inr ⟨hg.elim (fun m => ?_) (·.1), by rw [y], hz⟩
        have := al.spare g (List.mem_of_getLast? m); rw [y] at this; omega
      · exact (spec_ok _).2 (.inl ⟨hg.resolve_right (y ·.2), rfl⟩)
    step as ⟨b, hb⟩; step as ⟨p', hp⟩; step as ⟨cols', hc⟩; step as ⟨b', hb'⟩
    obtain rfl : b' = b := hb'.trans hb.symm
    have go {w : ℕ} (hw : w = width.val + if b' then 1 else 0) : PlannedTo x (i.val + 1) p'.val f'.val z.val cols'.val w ∧
        z.val ≤ i.val + 1 ∧ f'.val.length ≤ 2 * (i.val + 1) := by
      rw [hp, hf, hc]
      exact ⟨q.push h hi _ _ rfl al hz a1 (fun m => hb ▸ k2 _ m) hw ops, by omega, by simp; omega⟩
    split_ifs with y
    · step as ⟨w, hw⟩; exact ⟨_, rfl, go (by simp [hw, y])⟩
    · exact (spec_ok _).2 ⟨_, rfl, go (by simp [y])⟩
  · rintro it it' ⟨p, free, count, cols, width⟩ e ⟨q, -⟩
    loop_body list.trace.Trace.new_loop.body e
    exact ⟨_, rfl, _, by simpa [hl] using q⟩
  rintro ⟨p, count, cols, width⟩ ⟨free, q⟩
  simp only [lift, bind_tc_ok]
  exact (spec_ok _).2 ⟨free, by simpa only [cast32] using q⟩
end VrfRefine.Rotatable
