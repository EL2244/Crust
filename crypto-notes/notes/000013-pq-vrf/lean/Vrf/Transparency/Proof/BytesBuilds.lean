import Vrf.Transparency.Proof.BytesRounds
import Vrf.Transparency.Proof.BytesScale
import Vrf.Transparency.Proof.Circuit
/-! The built list is the rotation circuit. -/
noncomputable section
namespace Vrf.Transparency.Bytes.Gates
open Vrf.Vole Vrf.Math
open Vrf.Ascon (State)
variable {long : Bool} {ns : List Node} {rows keys D : ℕ}

/-- The inputs for the keys k and the row (y, y'). -/
def feed (k : Bool → Nets.KeyBit long → F2) (y' y : State F2) (i : ℕ) : F2 :=
  if i < 320 then fl y i else if i < 640 then fl y' (i - 320) else (keyBit long (i - 640)).elim 1 fun j => k j.1 j.2
theorem rotation_at (p : F320ˣ × F320) (k : Bool → Nets.KeyBit long → F2) (y' : State F2) :
    After 640 (2 * keyBits long) (feed k y') (2 ^ 18) 24 (rotation long p) fun y =>
      F320.lanes (Nets.E (k true) (p.1 * Nets.E (k false) (F320.lanes.symm y) + p.2)) + y' := by
  have b : keyBits long ≤ 136 := by cases long <;> decide
  have one (y) : feed k y' y (640 + 2 * keyBits long) = 1 := by
    rw [feed, if_neg (by omega), if_neg (by omega), keyBit, dif_neg (by omega), dif_neg (by omega)]; rfl
  have a : After 640 (2 * keyBits long) (feed k y') 913 0 (inputs 640 (2 * keyBits long), .range 320) id :=
    ⟨wf_inputs, by rw [length_inputs]; omega, by
      rw [Levels, show ands _ = [] from List.filter_eq_nil_iff.2 (by simp [inputs, or_imp, forall_and])]; rfl, by simp, fun i h => by
      rw [getElem!_pos (List.range 320) i (by simpa), List.getElem_range]
      exact (wf_inputs.has (by omega)).congr fun y => if_pos h⟩
  have e (κ : Nets.KeyBit long → F2) (h) :
      Ascon.perm (F320.lanes h + Nets.keyIn κ) + Ascon.lin (Nets.keyOut κ) = F320.lanes (Nets.E κ h) := (Nets.lanes_E ..).symm
  have a := (a.encrypt one Function.surjective_id long 640 (by omega) (k false) fun y i => by
    have : i.val < keyBits long := i.2
    rw [feed, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, keyBit, dif_pos this]; rfl).congr
    (S' := fun y => F320.lanes (Nets.E (k false) (F320.lanes.symm y))) le_rfl fun y => by rw [← e]; simp
  have a := ((a.scale p.1).addConst one (num320 p.2)).congr
    (S' := fun y => F320.lanes (p.1 * Nets.E (k false) (F320.lanes.symm y) + p.2)) le_rfl fun y => by
      ext a j; simp [times, bit_num320]
  have a := a.encrypt one (F320.lanes.surjective.comp ((Equiv.addRight p.2).surjective.comp ((Units.mulLeft p.1).surjective.comp
    ((Nets.E (k false)).surjective.comp F320.lanes.symm.surjective)))) long (640 + keyBits long) (by omega) (k true) fun y i => by
      have : i.val < keyBits long := i.2
      rw [feed, if_neg (by omega), if_neg (by omega), keyBit, dif_neg (by omega), dif_pos (by omega)]
      exact congrArg (k true) (Fin.ext (by dsimp only; omega))
  rw [rotation]
  refine (a.add 0 320 320 le_rfl (by omega)).congr (by norm_num) fun y => ?_
  ext a j
  have := j.val_lt
  rw [e, if_pos (by omega), feed, if_neg (by omega), if_pos (by omega), Nat.sub_zero, Nat.add_sub_cancel_left, fl_at]; rfl
theorem Levels.depth (h : Levels D ns) (w : Wf rows keys ns) {i} (hi : i < ns.length) : ns[i]!.depth ≤ D := by
  by_contra c
  obtain ⟨j, l, k, e⟩ := w.reached hi (by omega)
  rw [getElem!_pos ns j l] at k e
  have := h.le (List.mem_filter.2 ⟨List.getElem_mem l, by simpa⟩)
  omega
theorem Levels.count (h : Levels D ns) (d) : ns.countP (fun n => n.kind = 3 ∧ n.depth = d) = if 1 ≤ d ∧ d ≤ D then 320 else 0 := by
  have : ns.countP (fun n => n.kind = 3 ∧ n.depth = d) = ((ands ns).map (·.depth)).count d := by
    simp only [ands, List.count, List.countP_map, List.countP_filter]
    exact List.countP_congr fun _ _ => by simp [and_comm]
  rw [this, h]
  clear this h
  induction D with
  | zero => rw [if_neg (by omega)]; rfl
  | succ D ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih, List.flatMap_singleton, List.count_replicate]
    simp only [beq_iff_eq]; split_ifs <;> omega
theorem count_wires {N} (h : ns.length ≤ N) (q : Node → Bool) (q' : Fin N → Bool) (e : ∀ i, q' i ↔ i < ns.length ∧ q ns[i.val]!) :
    ((List.finRange N).filter q').length = ns.countP q := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.countP_eq_length_filter, List.countP_congr (q := (fun i => decide (i < ns.length ∧ q ns[i]!)) ∘ Fin.val)
    fun i _ => by simpa using e i, ← List.countP_map, List.map_coe_finRange_eq_range, List.range_add, List.countP_append,
    List.countP_eq_zero (l := List.map _ _) |>.2 (by simp +contextual), add_zero]
  conv_rhs => rw [show ns = (List.range ns.length).map (ns[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h]]
  rw [List.countP_map]
  exact List.countP_congr fun i m => by simp [List.mem_range.1 m]

variable {R J : Type} {row : ℕ → Option R} {key : ℕ → Option J} {top : ℕ}
theorem gateOf_gate (w : Wf rows keys ns) (l : Levels top ns) {n : Wire} (c : rows + keys < n) (h : n < ns.length) :
    gateOf row key top ns n = if ns[n.val]!.kind = 2 then .xor [.ofNat _ ns[n.val]!.left, .ofNat _ ns[n.val]!.right]
      else .and (.ofNat _ ns[n.val]!.left) (.ofNat _ ns[n.val]!.right) := by
  obtain ⟨k, a, b, e⟩ := w.gates n c h
  have := n.2
  have := l.depth w h
  rw [gateOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos]
  simp only [Fin.lt_def, depthOf, Fin.val_ofNat, Nat.mod_eq_of_lt (show ns[n.val]!.left < 2 ^ 18 by omega),
    Nat.mod_eq_of_lt (show ns[n.val]!.right < 2 ^ 18 by omega)]
  omega
theorem gateOf_input (w : Wf rows keys ns) {n : Wire} (c : n ≤ rows + keys) : gateOf row key top ns n =
    if n < rows then (row n).elim (.xor []) .row else (key (n - rows)).elim .one .key := by
  have := w.long
  rw [gateOf, if_neg (by omega), w.input c]
  split <;> simp
theorem val_circuitOf (w : Wf rows keys ns) (l : Levels top ns) (outs) (κ : J → F2) (ρ : R → F2) (env : ℕ → F2)
    (e : ∀ i ≤ rows + keys, env i = if i < rows then (row i).elim 0 ρ else (key (i - rows)).elim 1 κ) (n : Wire) :
    (circuitOf row key top ns outs).val κ ρ n = if n < ns.length then ev env ns n else 0 := by
  refine Circuit.val_unique _ _ _ (fun n : Wire => if n < ns.length then ev env ns n else 0) (fun n => ?_) n
  show _ = (gateOf row key top ns n).eval _ _ _
  split
  · next h =>
    by_cases c : rows + keys < n
    · obtain ⟨-, a, b, -⟩ := w.gates n c h
      have := n.2
      rw [gateOf_gate w l c h, w.ev_gate _ c h]
      split <;> simp only [Gate.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fin.val_ofNat,
        Nat.mod_eq_of_lt (show ns[n.val]!.left < 2 ^ 18 by omega), Nat.mod_eq_of_lt (show ns[n.val]!.right < 2 ^ 18 by omega),
        show ns[n.val]!.left < ns.length by omega, show ns[n.val]!.right < ns.length by omega, if_true]
    · rw [gateOf_input w (not_lt.1 c), w.ev_input _ (not_lt.1 c), e _ (not_lt.1 c)]
      split
      · cases row n <;> rfl
      · cases key (n - rows) <;> rfl
  · rw [gateOf, if_pos (by omega)]; rfl
theorem ands_circuitOf (w : Wf rows keys ns) (l : Levels top ns) (h : ns.length ≤ 2 ^ 18) (outs d) :
    ((circuitOf row key top ns outs).ands d).length = if 1 ≤ d ∧ d ≤ top then 320 else 0 := by
  rw [← l.count]
  unfold circuitOf
  dsimp only
  refine count_wires h _ _ fun n => ?_
  simp only [decide_eq_true_eq]
  by_cases h : n < ns.length
  · rw [depthOf, min_eq_left (l.depth w h), and_iff_right h]
    refine and_congr_left' ?_
    by_cases c : rows + keys < n
    · have := (w.gates n c h).1
      rw [gateOf_gate w l c h]
      rcases this with k | k <;> simp only [k] <;> simp
    · rw [gateOf_input w (not_lt.1 c), w.input (not_lt.1 c)]
      split
      · cases row n <;> simp
      · cases key (n - rows) <;> simp
  · rw [gateOf, if_pos (by omega)]; simp [h]

theorem accepts_iff {Y : Type} {env : Y → ℕ → F2} {x : Built} {S : Y → State F2} (a : After rows keys env (2 ^ 18) top x S) (κ : J → F2)
    (ρ : R → F2) (y) (e : ∀ i ≤ rows + keys, env y i = if i < rows then (row i).elim 0 ρ else (key (i - rows)).elim 1 κ) :
    (circuitOf row key top x.1 x.2).Accepts κ ρ ↔ S y = 0 := by
  have v (i) (h : i < 320) : (circuitOf row key top x.1 x.2).val κ ρ (.ofNat _ x.2[i]!) = fl (S y) i := by
    have f := a.flat.2 i h
    rw [val_circuitOf a.wf a.levels _ _ _ _ e, Fin.val_ofNat, Nat.mod_eq_of_lt (f.lt.trans_le a.len), if_pos f.lt, f.value]
  have l := a.flat.1
  refine ⟨fun h => ?_, fun h n m => ?_⟩
  · ext b j
    have : 64 * b + j.val < 320 := by have := j.val_lt; omega
    rw [← fl_at (S y), ← v _ this]
    refine h _ (List.mem_map_of_mem ?_)
    rw [getElem!_pos x.2 _ (by omega)]; exact List.getElem_mem _
  · obtain ⟨o, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m'
    rw [← getElem!_pos x.2 i l, v i (by omega), h]; rfl
theorem out_circuitOf (outs) : (circuitOf row key top ns outs).out.length = outs.length := List.length_map _

theorem feed_eq (k : Bool → Nets.KeyBit long → F2) (r : F320 × F320) (i : ℕ) : feed k (F320.lanes r.2) (F320.lanes r.1) i =
    if i < 640 then (rowBit i).elim 0 (rowBits r) else (keyBit long (i - 640)).elim 1 fun j => k j.1 j.2 := by
  rw [feed]
  by_cases c : i < 640
  · rw [if_pos c, if_pos c, rowBit, dif_pos c, Option.elim_some, rowBits, bits, add_comm, bit,
      Nat.testBit_two_pow_mul_add _ (num320_lt_pow _)]
    split
    · rw [fl_lanes _ ‹_›, bit]
    · rw [fl_lanes _ (by omega), bit]
  · rw [if_neg (by omega), if_neg c, if_neg c]
theorem builds_outs (p) : (circuit long p).out.length = 320 := by rw [circuit, out_circuitOf, (rotation_at p 0 0).flat.1]
theorem builds_gates (p d) : ((circuit long p).ands d).length = gates d := by
  have a := rotation_at (long := long) p 0 0
  rw [circuit, ands_circuitOf a.wf a.levels a.len, gates]
theorem builds_ok (long : Bool) : Builds long := ⟨builds_outs, builds_gates, fun p k r => by
  rw [circuit, accepts_iff (rotation_at p k (F320.lanes r.2)) _ _ (F320.lanes r.1) fun i _ => feed_eq k r i, Ascon.add_eq_zero_iff,
    F320.lanes.injective.eq_iff, LinearEquiv.symm_apply_apply, eq_comm]⟩
end Vrf.Transparency.Bytes.Gates
