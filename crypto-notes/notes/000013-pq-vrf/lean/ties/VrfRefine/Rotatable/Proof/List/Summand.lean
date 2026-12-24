import VrfRefine.Rotatable.Proof.List.Weights
import VrfRefine.Rotatable.Proof.List.Rows
import VrfRefine.Rotatable.Proof.Trace
/-! # The summand of a layer -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

section
open ControlFlow
variable {σ T : Type} [Inhabited T] (get : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop)
  (n : Usize) (s : σ)
/-- A loop that replaces item i at turn i. -/
theorem write_loop (hn : n.val ≤ (get s).length)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (get x).length = (get s).length →
      (get x)[i.val]! = (get s)[i.val]! → body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ get x' = (get x).set i.val v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => (get r).length = (get s).length ∧ ∀ i < n.val, P i (get r)[i]! ⦄ := by
  refine index_loop body (fun k x => (get x).length = (get s).length ∧ (∀ i < k, P i (get x)[i]!) ∧ ∀ i, k ≤ i → (get x)[i]! = (get s)[i]!)
    _ _ n s (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ fun it it' x e h => spec_mono (hd it it' x e) fun _ e => ⟨x, e, h.1, h.2.1⟩
  rintro i it it' x hi e ⟨h1, h2, h3⟩
  refine spec_mono (hs i it it' x hi e h1 (h3 _ le_rfl)) ?_
  rintro _ ⟨x', v, rfl, e1, e2⟩
  refine ⟨_, rfl, by simp [e1, h1], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [e1, set_at (by omega)]
  · split_ifs with c
    exacts [c ▸ e2, h2 j (by omega)]
  · rw [if_neg (by omega), h3 j (by omega)]
/-- A loop that appends one item a turn. -/
theorem push_each (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (get x).length = (get s).length + i.val →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ get x' = get x ++ [v] ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ l, get r = get s ++ l ∧ l.length = n.val ∧ ∀ i < n.val, P i l[i]! ⦄ := by
  refine index_loop body (fun k x => ∃ l, get x = get s ++ l ∧ l.length = k ∧ ∀ i < k, P i l[i]!)
    _ _ n s (by simp) ⟨[], by simp⟩ ?_ fun it it' x e h => spec_mono (hd it it' x e) fun _ e => ⟨x, e, h⟩
  rintro i it it' x hi e ⟨l, h1, h2, h3⟩
  refine spec_mono (hs i it it' x hi e (by simp [h1, h2])) ?_
  rintro _ ⟨x', v, rfl, e1, e2⟩
  refine ⟨_, rfl, l ++ [v], by simp [e1, h1], by simp [h2], fun j hj => ?_⟩
  rw [push_at _ _ _ (by omega)]; split_ifs with c
  exacts [c ▸ h2 ▸ e2, h3 j (by omega)]
end
/-- Ends a loop whose result is its state. -/
macro "loop_done " f:ident : tactic => `(tactic| (intro _ _ _ e; loop_body $f e; exact (spec_ok _).2 rfl))
@[step] theorem clear_spec {T : Type} (A) (v : alloc.vec.Vec T) : alloc.vec.Vec.clear A v ⦃ r => r.val = [] ⦄ := (spec_ok _).2 rfl

/-- The place in the sumcheck's order of place i of block b, an operand of gate g, and the table of operand o. -/
def place (b i : ℕ) : ℕ := b % 64 + 64 * (i + 512 * (b / 64))
theorem rowOf_place (b : ℕ) {i : ℕ} (h : i < 512) : rowOf (place b i) = 512 * b + rr i := by unfold rowOf place; congr 2 <;> omega
def go (S : list.prover.Summand) (g k : ℕ) : ℕ := S.gate_operands.val[g]!.val[k]!.val
def opT (V : ℕ → ℕ → K) (ws : List ℕ) (o p : ℕ) : K := V ws[o]! (rowOf p)
/-- The operands of S are the wires ws, and its linear part is the table Λ. -/
structure Summed (S : list.prover.Summand) (t : list.trace.Trace) (x : Built) (e : ℕ) (ws : List ℕ) (Λ : ℕ → K) : Prop where
  (cols : S.operands.val = ws.map (col t)) (kept : ∀ n ∈ ws, Kept x n) (few : ws.length ≤ 2 ^ 18)
  (gates : S.gate_operands.val.length = S.gate_weights.val.length) (many : S.gate_weights.val.length ≤ 2 ^ 18)
  ops : ∀ g < S.gate_weights.val.length, go S g 0 < ws.length ∧ go S g 1 < ws.length
  (blocks : S.linear.val.length = 2 ^ (6 + e)) (small : e ≤ 5)
  lin : ∀ b < 2 ^ (6 + e), ∀ i < 512, fv S.linear.val[b]!.val i = Λ (place b i)
/-- The summand as a sum of products of tables. The last product is Λ·1. -/
def tA (S : list.prover.Summand) (O : ℕ → ℕ → K) (Λ : ℕ → K) (g : ℕ) : ℕ → K :=
  if g < S.gate_weights.val.length then fun p => fv S.gate_weights.val g * O (go S g 0) p else Λ
def tB (S : list.prover.Summand) (O : ℕ → ℕ → K) (g : ℕ) : ℕ → K := if g < S.gate_weights.val.length then O (go S g 1) else fun _ => 1
theorem sum_tabs (S O Λ) (T : (ℕ → K) → K) (hT : ∀ c f, T (fun p => c * f p) = c * T f) :
    ∑ g ∈ range (S.gate_weights.val.length + 1), T (tA S O Λ g) * T (tB S O g) =
      ∑ g ∈ range S.gate_weights.val.length, fv S.gate_weights.val g * (T (O (go S g 0)) * T (O (go S g 1))) + T Λ * T fun _ => 1 := by
  rw [sum_range_succ, tA, tB, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
  exact congrArg₂ _ (sum_congr rfl fun g hg => by rw [tA, tB, if_pos (mem_range.1 hg), if_pos (mem_range.1 hg), hT, mul_assoc]) rfl

variable {c : list.circuit.Circuit} {rows keys top e : ℕ} {x : Built} {t : list.trace.Trace} {V : ℕ → ℕ → K}
theorem cast_wire {i : Usize} (h : i.val < 2 ^ 18) : (UScalar.cast .U32 i).val = i.val := by scalar_tac
theorem summand_new_spec (h : Holds c rows keys top x) (ht : Filled t x e V) (d : Usize) (hd : d.val ≤ top) (w l) :
    list.prover.Summand.new c d t w l ⦃ S => S.gate_weights = w ∧ S.linear = l ∧ S.gate_operands.val.length = (gatesAt x.1 3 d.val).length ∧
      ∃ ws : List ℕ, S.operands.val = ws.map (col t) ∧ (∀ n ∈ ws, Kept x n) ∧ ws.length ≤ 2 ^ 18 ∧ ∀ g < (gatesAt x.1 3 d.val).length,
        (go S g 0 < ws.length ∧ ws[go S g 0]! = x.1[(gatesAt x.1 3 d.val)[g]!]!.left) ∧
        go S g 1 < ws.length ∧ ws[go S g 1]! = x.1[(gatesAt x.1 3 d.val)[g]!]!.right ⦄ := by
  have := h.formed.small; have := h.layers; have hl := h.length; have := usize_big
  obtain ⟨la, -⟩ := h.layer hd
  unfold list.prover.Summand.new
  step as ⟨L, hL⟩
  rw [← hL] at la
  have na : L.ands.val.length = (gatesAt x.1 3 d.val).length := by simp [← la]
  step with alloc.vec.from_elem_spec as ⟨u, hu, _⟩
  let P (k : ℕ) (u : alloc.vec.Vec Bool) := u.val.length = x.1.length ∧ (∀ n, u.val[n]! = true → Kept x n) ∧
    ∀ i < k, u.val[x.1[(gatesAt x.1 3 d.val)[i]!]!.left]! = true ∧ u.val[x.1[(gatesAt x.1 3 d.val)[i]!]!.right]! = true
  refine spec_bind (index_loop _ P (P L.ands.val.length) _ _ _ (by simp) ⟨by simp [hu, hl], fun n => ?_, by simp⟩ ?_ ?_) ?_
  · by_cases c : n < x.1.length <;> simp [hu, hl, c]
  · rintro i it it' u hi e ⟨h1, h2, h3⟩
    loop_body list.prover.Summand.new_loop0.body e
    step as ⟨g, hg⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.gate la (by omega) (show i.val < _ by simpa using hi)
    have := cast32 g
    step as ⟨n, hn⟩
    rw [this, hg, g1] at hn; rw [← hn] at g5 g6
    have e1 := cast32 n.left; have e2 := cast32 n.right
    step as ⟨_, b1, _, hb1⟩; step as ⟨_, b2, _, hb2⟩
    have k := h.formed.gate g2 (by omega)
    refine ⟨_, rfl, by simp [hb2, hb1, h1], fun m => ?_, fun j hj => ?_⟩ <;>
      simp only [hb2, hb1, e1, e2, g5, g6, set_at (l := u.val.set _ true) ((List.length_set ..).trans h1 ▸ g8),
        set_at (l := u.val) (g7.trans_eq h1.symm)]
    · split_ifs with c c'
      · exact fun _ => ⟨c ▸ g8, .inr ⟨_, g2, by omega, .inr c.symm, by subst c; omega, by omega⟩⟩
      · exact fun _ => ⟨c' ▸ g7, .inr ⟨_, g2, by omega, .inl c'.symm, by subst c'; omega, by omega⟩⟩
      · exact h2 m
    · by_cases c : j = i.val
      · simp [c]
      · simp [h3 j (by omega), - List.getElem!_eq_getElem?_getD]
  · intro it it' u e h
    loop_body list.prover.Summand.new_loop0.body e
    exact ⟨_, rfl, h⟩
  rintro u ⟨u1, u2, u3⟩
  let Q (k : ℕ) (y : alloc.vec.Vec Usize × alloc.vec.Vec Usize) := ∃ ws : List ℕ, y.1.val = ws.map (col t) ∧ (∀ n ∈ ws, Kept x n) ∧
    ws.length ≤ k ∧ y.2.val.length = k ∧ ∀ n < k, u.val[n]! = true → y.2.val[n]!.val < ws.length ∧ ws[y.2.val[n]!.val]! = n
  refine spec_bind (index_loop _ Q (Q x.1.length) _ _ _ (by simp) ⟨[], rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨o, p⟩ hi e ⟨ws, h1, h2, h3, h4, h5⟩
    have hi : i.val < x.1.length := by simpa [u1] using hi
    dsimp only at h1 h4 h5
    have lo : o.val.length = ws.length := by simp [h1]
    loop_body list.prover.Summand.new_loop1.body e
    step as ⟨p', hp⟩; step as ⟨b, hb⟩
    split_ifs with c
    · have := cast_wire (show i.val < _ by omega)
      step with column_spec ht as ⟨k, hk⟩; step as ⟨o', ho⟩
      refine ⟨_, rfl, ws ++ [i.val], by simp [ho, h1, hk, this], by simpa [or_imp, forall_and, u2 _ (hb ▸ c)] using h2, by simp; omega,
        by simp [hp, h4], fun n hn un => ?_⟩
      simp only [hp, push_at p.val _ n (by omega), h4]
      split_ifs with c'
      · simp [lo, c']
      · obtain ⟨a, b⟩ := h5 n (by omega) un
        rw [push_at _ _ _ a.le, if_neg a.ne, b, List.length_append]; exact ⟨by omega, rfl⟩
    · refine (spec_ok _).2 ⟨_, rfl, ws, h1, h2, by omega, by simp [hp, h4], fun n hn un => ?_⟩
      have : n ≠ i.val := fun e => c (by rw [hb, ← e, un])
      simp only [hp, push_at p.val _ n (by omega), h4, if_neg this]
      exact h5 n (by omega) un
  · rintro it it' ⟨o, p⟩ e h
    loop_body list.prover.Summand.new_loop1.body e
    exact ⟨_, rfl, by simpa [u1] using h⟩
  rintro ⟨o, p⟩ ⟨ws, h1, h2, h3, h4, h5⟩
  dsimp only at h1 h4 h5
  refine spec_bind (push_each (·.val) _ (fun g (a : Array Usize 2#usize) => a.val[0]! = p.val[x.1[(gatesAt x.1 3 d.val)[g]!]!.left]! ∧
    a.val[1]! = p.val[x.1[(gatesAt x.1 3 d.val)[g]!]!.right]!) _ _ ?_ (by loop_done list.prover.Summand.new_loop2.body))
    fun r ⟨l, e1, e2, e3⟩ => (spec_ok _).2 ⟨rfl, rfl, by simpa [e1, na] using e2, ws, h1, h2, by omega, fun g hg => ?_⟩
  · intro i it it' y hi e ly
    loop_body list.prover.Summand.new_loop2.body e
    step as ⟨g, hg⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.gate la (by omega) (show i.val < _ by simpa using hi)
    have := cast32 g
    step as ⟨n, hn⟩
    rw [this, hg, g1] at hn; rw [← hn] at g5 g6
    have e1 := cast32 n.left; have e2 := cast32 n.right
    have := gatesAt_length x.1 3 d.val
    simp only [with_capacity_val, List.length_nil, vec_len_val] at ly hi
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, by rw [← g5, ← e1, ← ha]; rfl, by rw [← g6, ← e2, ← hb]; rfl⟩
  · obtain ⟨-, -, -, -, -, -, g7, g8⟩ := h.gate la (by omega) (na ▸ hg)
    obtain ⟨a, b⟩ := e3 g (by simpa [na] using hg)
    simp only [go, e1, with_capacity_val, List.nil_append, a, b]
    exact and_assoc.1 ⟨h5 _ g7 (u3 g (na ▸ hg)).1, h5 _ g8 (u3 g (na ▸ hg)).2⟩
theorem linear_part_spec (h : Holds c rows keys top x) (ht : Filled t x e V) (n : Usize) (hn : n.val = 2 ^ (6 + e))
    (w : Slice arch.poly.Gf128) (lw : w.val.length = x.1.length) (hw : ∀ i < x.1.length, fv w.val i ≠ 0 → x.1[i]!.kind ≠ 1 → Kept x i) (k) :
    list.prover.linear_part c t n w k ⦃ l => l.val.length = 2 ^ (6 + e) ∧ ∀ b < 2 ^ (6 + e), ∀ i < 512, fv l.val[b]!.val i =
      ∑ m ∈ range x.1.length, (if x.1[m]!.kind = 1 then 0 else fv w.val m * V m (512 * b + rr i)) + fe k ⦄ := by
  have := h.formed.small; have hl := h.length; have := usize_big
  unfold list.prover.linear_part
  let Q (k : ℕ) (y : alloc.vec.Vec Usize × alloc.vec.Vec U128) := ∃ ws : List ℕ, y.1.val = ws.map (col t) ∧ (∀ n ∈ ws, Kept x n) ∧
    ws.length ≤ k ∧ y.2.val.length = ws.length ∧ ∀ f : ℕ → K, ∑ i ∈ range ws.length, fv y.2.val i * f ws[i]! =
      ∑ m ∈ range k, if x.1[m]!.kind = 1 then 0 else fv w.val m * f m
  refine spec_bind (index_loop _ Q (Q x.1.length) _ _ _ (by simp) ⟨[], rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨o, p⟩ hi e ⟨ws, h1, h2, h3, h4, h5⟩
    have hi : i.val < x.1.length := by simpa [hl] using hi
    dsimp only at h1 h4 h5
    have lo : o.val.length = ws.length := by simp [h1]
    loop_body list.prover.linear_part_loop0.body e
    step as ⟨g, hg⟩; step as ⟨b, hb⟩
    split_ifs with z
    · refine (spec_ok _).2 ⟨_, rfl, ws, h1, h2, by omega, h4, fun f => ?_⟩
      have : fv w.val i.val = 0 := by simpa only [hb, hg, fv, decide_eq_true_eq] using z
      rw [sum_range_succ, h5, this, zero_mul, ite_self, add_zero]
    step as ⟨m, hm⟩
    have km : m.kind.val = x.1[i.val]!.kind := by rw [← h.node hi, hm]; rfl
    split_ifs with z'
    · have := cast_wire (show i.val < _ by omega)
      have k1 : x.1[i.val]!.kind ≠ 1 := by simpa [UScalar.eq_equiv, km] using z'
      step with column_spec ht as ⟨k, hk⟩; step as ⟨o', ho⟩; step as ⟨g', hg'⟩; step as ⟨p', hp⟩
      refine ⟨_, rfl, ws ++ [i.val], by simp [ho, h1, hk, this],
        by simpa [or_imp, forall_and, hw _ hi (by simpa only [hb, hg, fv, decide_eq_true_eq] using z) k1] using h2, by simp; omega, by simp [hp, h4], fun f => ?_⟩
      simp only [List.length_append, List.length_singleton, sum_range_succ, ← h5, if_neg k1, hp, fv_push, h4, update_self, hg']
      refine congrArg₂ _ (sum_congr rfl fun j hj => ?_) (by simp [fv])
      rw [update_of_ne (mem_range.1 hj).ne, push_at _ _ _ (mem_range.1 hj).le, if_neg (mem_range.1 hj).ne]
    · refine (spec_ok _).2 ⟨_, rfl, ws, h1, h2, by omega, h4, fun f => ?_⟩
      have k1 : x.1[i.val]!.kind = 1 := by simpa [UScalar.eq_equiv, km] using z'
      rw [sum_range_succ, if_pos k1, add_zero, h5]
  · rintro it it' ⟨o, p⟩ e h
    loop_body list.prover.linear_part_loop0.body e
    exact ⟨_, rfl, by simpa [hl] using h⟩
  rintro ⟨o, p⟩ ⟨ws, h1, h2, h3, h4, h5⟩
  dsimp only at h1 h4 h5
  step as ⟨C, hC⟩; step as ⟨T⟩
  rw [deref_val] at hC
  refine index_loop _ (fun j (y : list.bitslice.Tables × alloc.vec.Vec Blk × alloc.vec.Vec (Array U128 512#usize)) =>
    y.2.2.val.length = j ∧ ∀ b < j, ∀ i < 512, fv y.2.2.val[b]!.val i =
      ∑ m ∈ range x.1.length, (if x.1[m]!.kind = 1 then 0 else fv w.val m * V m (512 * b + rr i)) + fe k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro b it it' ⟨T, v, l⟩ hb e ⟨l1, l2⟩
    dsimp only at l1 l2
    loop_body list.prover.linear_part_loop1.body e
    step as ⟨v1, hv1⟩
    refine spec_bind (trace_read_spec ht b (hn ▸ hb) _ ws h2 (by simp [h1]) v1 (by simp [hv1]; omega)) fun v2 ⟨m, m1, m2, m3⟩ => ?_
    step as ⟨s, T', hs⟩
    refine spec_bind (write_loop (·.val) _ (fun i (y : U128) => fe y = fv s.val i + fe k) _ s (by simp) ?_
      (by loop_done list.prover.linear_part_loop1_loop0.body)) fun s' ⟨_, hs'⟩ => ?_
    · intro i it it' y hi e _ ey
      loop_body list.prover.linear_part_loop1_loop0.body e
      step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨y', hy⟩
      exact ⟨_, _, rfl, hy, by rw [hb, ha, ey]; rfl⟩
    step as ⟨l', hl'⟩
    refine ⟨_, rfl, by simp [hl', l1], fun j hj i hi => ?_⟩
    simp only [hl', push_at l.val _ j (by omega), l1]
    split_ifs with c
    · rw [fv, hs' i hi, hs i hi, ← h5, comb, h4, c, deref_val, m1, hv1, List.nil_append]
      exact congrArg₂ _ (sum_congr rfl fun j hj => by rw [m3 j (mem_range.1 hj) _ (rr_lt hi)]) rfl
    · exact l2 j (by omega) i hi
  · rintro it it' ⟨T, v, l⟩ e h
    loop_body list.prover.linear_part_loop1.body e
    exact ⟨_, rfl, hn ▸ h⟩
end VrfRefine.Rotatable
