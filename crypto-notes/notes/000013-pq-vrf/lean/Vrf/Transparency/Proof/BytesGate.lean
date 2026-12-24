import Vrf.Transparency.Statement.Bytes.Builder
/-! One gate of the builder: lists of nodes stay well formed, and each wire keeps its depth and its value. -/
noncomputable section
namespace Vrf.Transparency.Bytes.Gates
open Vrf.Vole

/-- The inputs come first, and each gate has earlier operands and its true depth. -/
structure Wf (rows keys : ℕ) (ns : List Node) : Prop where
  start : inputs rows keys <+: ns
  gates : ∀ i, rows + keys < i → i < ns.length → (ns[i]!.kind = 2 ∨ ns[i]!.kind = 3) ∧ ns[i]!.left ≤ ns[i]!.right ∧
    ns[i]!.right < i ∧ ns[i]!.depth = max ns[ns[i]!.left]!.depth ns[ns[i]!.right]!.depth + (ns[i]!.kind - 2)
variable {rows keys kind a b n m i w d d' : ℕ} {ns ns' ns'' : List Node}

theorem get_prefix (h : ns <+: ns') (hi : i < ns.length) : ns'[i]! = ns[i]! := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getElem?_append_left hi]
theorem length_inputs : (inputs rows keys).length = rows + keys + 1 := by simp [inputs, add_assoc]
theorem get_inputs (hi : i ≤ rows + keys) : (inputs rows keys)[i]! = if i < rows then ⟨0, i, 0, 0⟩ else ⟨1, i - rows, 0, 0⟩ := by
  split
  · simp [inputs, List.getElem?_append_left, *]
  · rw [inputs, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp [List.getElem?_range (show i - rows < keys + 1 by omega)]
theorem wf_inputs : Wf rows keys (inputs rows keys) := ⟨List.prefix_rfl, fun i h h' => by rw [length_inputs] at h'; omega⟩
theorem Wf.long (h : Wf rows keys ns) : rows + keys < ns.length := by have := h.start.length_le; rwa [length_inputs] at this
theorem Wf.input (h : Wf rows keys ns) (hi : i ≤ rows + keys) :
    ns[i]! = if i < rows then ⟨0, i, 0, 0⟩ else ⟨1, i - rows, 0, 0⟩ := by
  rw [get_prefix h.start (by rw [length_inputs]; omega), get_inputs hi]
theorem Wf.of_kind (h : Wf rows keys ns) (k : 2 ≤ ns[i]!.kind) : rows + keys < i := by
  by_contra c
  rw [h.input (not_lt.1 c)] at k
  split at k <;> simp at k
theorem Wf.depth_le (h : Wf rows keys ns) (hi : i < ns.length) : ns[i]!.depth ≤ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases c : rows + keys < i
    · obtain ⟨k, l, r, e⟩ := h.gates i c hi
      have := ih _ r (by omega)
      have := ih _ (l.trans_lt r) (by omega)
      omega
    · rw [h.input (not_lt.1 c)]; split <;> simp
/-- Each depth above 0 is that of an AND gate. -/
theorem Wf.reached (h : Wf rows keys ns) (hi : i < ns.length) (p : 0 < ns[i]!.depth) :
    ∃ j < ns.length, ns[j]!.kind = 3 ∧ ns[j]!.depth = ns[i]!.depth := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases c : rows + keys < i
    · obtain ⟨k | k, l, r, e⟩ := h.gates i c hi
      · rcases le_total ns[ns[i]!.left]!.depth ns[ns[i]!.right]!.depth with o | o
        · obtain ⟨j, h1, h2, h3⟩ := ih _ r (by omega) (by omega); exact ⟨j, h1, h2, by omega⟩
        · obtain ⟨j, h1, h2, h3⟩ := ih _ (l.trans_lt r) (by omega) (by omega); exact ⟨j, h1, h2, by omega⟩
      · exact ⟨i, hi, k, rfl⟩
    · rw [h.input (not_lt.1 c)] at p; split at p <;> simp at p

/-- The node that a gate has. -/
abbrev fresh (kind a b : ℕ) (ns : List Node) : Node := ⟨kind, min a b, max a b, max ns[a]!.depth ns[b]!.depth + (kind - 2)⟩
theorem gate_cases (kind a b : ℕ) (ns : List Node) :
    (∃ w < ns.length, gate kind a b ns = (ns, w) ∧ ns[w]!.kind = kind ∧ ns[w]!.left = min a b ∧ ns[w]!.right = max a b) ∨
      gate kind a b ns = (ns ++ [fresh kind a b ns], ns.length) := by
  unfold gate
  split
  · next w e =>
    obtain ⟨h, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    exact .inl ⟨w, h, rfl, by simpa [h] using p⟩
  · exact .inr rfl
theorem Wf.push (h : Wf rows keys ns) (k : kind = 2 ∨ kind = 3) (ha : a < ns.length) (hb : b < ns.length) :
    Wf rows keys (ns ++ [fresh kind a b ns]) := by
  have p : ns <+: ns ++ [fresh kind a b ns] := List.prefix_append ..
  refine ⟨h.start.trans p, fun i c hi => ?_⟩
  by_cases l : i < ns.length
  · obtain ⟨k, l', r, e⟩ := h.gates i c l
    rw [get_prefix p l, get_prefix p (i := ns[i]!.left) (by omega), get_prefix p (i := ns[i]!.right) (by omega)]
    exact ⟨k, l', r, e⟩
  · obtain rfl : i = ns.length := by simp at hi; omega
    have : (ns ++ [fresh kind a b ns])[ns.length]! = fresh kind a b ns := by simp
    rw [this, get_prefix p (i := min a b) (by omega), get_prefix p (i := max a b) (by omega)]
    refine ⟨k, min_le_max, by show max a b < _; omega, ?_⟩
    rcases le_total a b with o | o <;> simp [o, max_comm]
theorem Wf.gate (h : Wf rows keys ns) (k : kind = 2 ∨ kind = 3) (ha : a < ns.length) (hb : b < ns.length) :
    Wf rows keys (gate kind a b ns).1 ∧ ns <+: (gate kind a b ns).1 ∧ (gate kind a b ns).1.length ≤ ns.length + 1 ∧
      (gate kind a b ns).2 < (gate kind a b ns).1.length ∧ (gate kind a b ns).1[(gate kind a b ns).2]! = fresh kind a b ns := by
  rcases gate_cases kind a b ns with ⟨w, l, e, e1, e2, e3⟩ | e <;> rw [e]
  · refine ⟨h, List.prefix_rfl, by simp, l, ?_⟩
    obtain ⟨-, -, -, e4⟩ := h.gates w (h.of_kind (by omega)) l
    rw [e1, e2, e3] at e4
    show ns[w]! = _
    generalize ns[w]! = x at *
    obtain ⟨_, _, _, _⟩ := x
    rcases le_total a b with o | o <;> simp_all [max_comm]
  · exact ⟨h.push k ha hb, List.prefix_append .., by simp, by simp, by simp⟩

/-! ## Values -/
/-- The value of wire i when the inputs carry env. -/
def ev (env : ℕ → F2) (ns : List Node) (i : ℕ) : F2 :=
  if _h : 2 ≤ ns[i]!.kind ∧ ns[i]!.left < i ∧ ns[i]!.right < i then
    if ns[i]!.kind = 2 then ev env ns ns[i]!.left + ev env ns ns[i]!.right else ev env ns ns[i]!.left * ev env ns ns[i]!.right
  else env i
termination_by i
decreasing_by exacts [_h.2.1, _h.2.2, _h.2.1, _h.2.2]
theorem ev_prefix (env) (h : ns <+: ns') (hi : i < ns.length) : ev env ns' i = ev env ns i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [ev, ev.eq_1 env ns, get_prefix h hi]
    split
    · next c => rw [ih _ c.2.1 (by omega), ih _ c.2.2 (by omega)]
    · rfl
theorem Wf.ev_input (env) (h : Wf rows keys ns) (hi : i ≤ rows + keys) : ev env ns i = env i := by
  rw [ev, dif_neg fun c => by have := h.of_kind c.1; omega]
theorem Wf.ev_gate (env) (h : Wf rows keys ns) (c : rows + keys < i) (hi : i < ns.length) : ev env ns i =
    if ns[i]!.kind = 2 then ev env ns ns[i]!.left + ev env ns ns[i]!.right else ev env ns ns[i]!.left * ev env ns ns[i]!.right := by
  obtain ⟨k, l, r, -⟩ := h.gates i c hi
  rw [ev, dif_pos ⟨by omega, by omega, r⟩]

variable {Y : Type} (env : Y → ℕ → F2)
/-- Wire w has depth d and computes f. -/
structure Has (ns : List Node) (w d : ℕ) (f : Y → F2) : Prop where
  (lt : w < ns.length) (depth : ns[w]!.depth = d) (value : ∀ y, ev (env y) ns w = f y)
def ands (ns : List Node) : List Node := ns.filter (·.kind = 3)
variable (rows keys) in
/-- At most n more nodes, and the new AND gates are l. -/
structure Grow (n : ℕ) (l ns ns' : List Node) : Prop where
  (wf : Wf rows keys ns') (pre : ns <+: ns') (len : ns'.length ≤ ns.length + n) (new : ands ns' = ands ns ++ l)
variable {env} {f g : Y → F2} {l l' : List Node}
theorem Has.mono (h : Has env ns w d f) (p : ns <+: ns') : Has env ns' w d f :=
  ⟨h.lt.trans_le p.length_le, by rw [get_prefix p h.lt, h.depth], fun y => by rw [ev_prefix _ p h.lt, h.value]⟩
theorem Has.congr (h : Has env ns w d f) (e : ∀ y, f y = g y) : Has env ns w d g := ⟨h.lt, h.depth, fun y => e y ▸ h.value y⟩
theorem Wf.has (h : Wf rows keys ns) (hi : i ≤ rows + keys) : Has env ns i 0 (env · i) :=
  ⟨hi.trans_lt h.long, by rw [h.input hi]; split <;> rfl, fun _ => h.ev_input _ hi⟩
theorem Wf.grow (h : Wf rows keys ns) : Grow rows keys 0 [] ns ns := ⟨h, List.prefix_rfl, le_rfl, by simp⟩
theorem Grow.trans (h : Grow rows keys n l ns ns') (h' : Grow rows keys m l' ns' ns'') : Grow rows keys (n + m) (l ++ l') ns ns'' :=
  ⟨h'.wf, h.pre.trans h'.pre, by have := h.len; have := h'.len; omega, by rw [h'.new, h.new, List.append_assoc]⟩
theorem Grow.mono (h : Grow rows keys n l ns ns') (e : n ≤ m) (e' : l = l' := by simp) : Grow rows keys m l' ns ns' :=
  ⟨h.wf, h.pre, by have := h.len; omega, e' ▸ h.new⟩
theorem Has.gate (h : Wf rows keys ns) (k : kind = 2 ∨ kind = 3) (ha : Has env ns a d f) (hb : Has env ns b d' g) :
    Has env (gate kind a b ns).1 (gate kind a b ns).2 (max d d' + (kind - 2)) fun y => if kind = 2 then f y + g y else f y * g y := by
  obtain ⟨w, p, -, lt, e⟩ := h.gate k ha.lt hb.lt
  refine ⟨lt, by rw [e, ← ha.depth, ← hb.depth], fun y => ?_⟩
  rw [w.ev_gate _ (w.of_kind (by rw [e]; show 2 ≤ kind; omega)) lt, e, ← (ha.mono p).value, ← (hb.mono p).value]
  rcases le_total a b with o | o <;> simp [o, add_comm, mul_comm]
theorem Has.xor (h : Wf rows keys ns) (ha : Has env ns a d f) (hb : Has env ns b d' g) :
    Grow rows keys 1 [] ns (Bytes.gate 2 a b ns).1 ∧
      Has env (Bytes.gate 2 a b ns).1 (Bytes.gate 2 a b ns).2 (max d d') fun y => f y + g y := by
  obtain ⟨w, p, l, -⟩ := h.gate (.inl rfl) ha.lt hb.lt
  refine ⟨⟨w, p, l, ?_⟩, Has.gate h (.inl rfl) ha hb⟩
  rcases gate_cases 2 a b ns with ⟨w, -, e, -⟩ | e <;> simp [e, ands]
theorem Has.and (h : Wf rows keys ns) (ha : Has env ns a d f) (hb : Has env ns b d g)
    (new : ⟨3, min a b, max a b, d + 1⟩ ∉ ands ns) : Grow rows keys 1 [⟨3, min a b, max a b, d + 1⟩] ns (Bytes.gate 3 a b ns).1 ∧
      Has env (Bytes.gate 3 a b ns).1 (Bytes.gate 3 a b ns).2 (d + 1) fun y => f y * g y := by
  obtain ⟨w, p, l, lt, e'⟩ := h.gate (.inr rfl) ha.lt hb.lt
  refine ⟨⟨w, p, l, ?_⟩, by simpa using Has.gate h (.inr rfl) ha hb⟩
  rw [fresh, ha.depth, hb.depth, max_self] at e'
  rcases gate_cases 3 a b ns with ⟨w, o, e, -⟩ | e
  · rw [e] at e'
    refine absurd (List.mem_filter.2 ⟨?_, rfl⟩) new
    rw [← show ns[w]! = _ from e', getElem!_pos ns w o]; exact List.getElem_mem _
  · rw [e, fresh, ha.depth, hb.depth]; simp [ands]
theorem foldl_range {β : Type} (P : ℕ → β → Prop) {s : β → ℕ → β} {x : β} (n : ℕ) (h0 : P 0 x)
    (hs : ∀ i < n, ∀ x, P i x → P (i + 1) (s x i)) : P n ((List.range n).foldl s x) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [List.range_succ, List.foldl_concat]; exact hs n (by omega) _ (ih fun i h => hs i (by omega))
end Vrf.Transparency.Bytes.Gates
