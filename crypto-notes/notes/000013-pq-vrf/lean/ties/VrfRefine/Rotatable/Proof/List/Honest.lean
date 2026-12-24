import VrfRefine.Rotatable.Proof.List.Summand
import VrfRefine.Rotatable.Proof.List.Verifier
/-! # The honest messages, in terms of the tables -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)

variable {R J : Type} {row : ℕ → Option R} {key : ℕ → Option J} {ρ : ℕ → R} {κ : ℕ → J} {rows keys top : ℕ} {x : Built}
/-- Weights lie on key bits and kept wires only. -/
def Stored (x : Built) (w : Wire → K) : Prop := ∀ n, w n ≠ 0 → n.val < x.1.length ∧ (x.1[n.val]!.kind = 1 ∨ Kept x n.val)
theorem Stored.add {v w} (a : Stored x v) (b : Stored x w) : Stored x (v + w) := fun n h => by
  by_cases c : v n = 0
  · exact b n (by simpa [c] using h)
  · exact a n c
theorem Stored.smul {w} (c : K) (a : Stored x w) : Stored x (c • w) := fun n h => a n (right_ne_zero_of_mul h)
theorem Stored.sum {ι : Type} (s : Finset ι) {f : ι → Wire → K} (a : ∀ i ∈ s, Stored x (f i)) : Stored x (∑ i ∈ s, f i) := fun n h => by
  rw [Finset.sum_apply] at h
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact a i hi n h
theorem expand_cases {W : Type} (C : Circuit R J W) (d : ℕ) (n m : W) (h : (C.expand d n : W → K) m ≠ 0) :
    m = n ∨ ∃ g l, C.gate g = .xor l ∧ C.depth g = d ∧ m ∈ l := by
  induction n using C.induct with
  | step n hx _ =>
    by_cases c : C.IsXor n ∧ C.depth n = d
    · obtain ⟨⟨l, g⟩, c⟩ := c
      rw [C.expand_xor g c, Pi.list_sum_apply] at h
      obtain ⟨y, hy, h⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h
      simp only [List.map_map, List.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact .inr ((hx l g a ha h).elim (fun e => ⟨n, l, g, c, e ▸ ha⟩) id)
    · rw [C.expand_other c] at h
      exact .inl (by by_contra c; exact h (by simp [c]))
namespace Good
variable (h : Good row key ρ κ rows keys top x)
local notation "C" => circuitOf row key top (Prod.fst x) (Prod.snd x)
include h
theorem single {n : ℕ} (k : Kept x n) (c : K) : Stored x (Pi.single (wr n) c) := fun m hm => by
  obtain rfl : m = wr n := by by_contra c; exact hm (Pi.single_eq_of_ne c _)
  rw [h.val k.1]; exact ⟨k.1, .inr k⟩
theorem rest {w} (hw : Stored x w) (d : ℕ) : Stored x ((C).rest (d + 1) w) := fun m hm => by
  unfold Circuit.rest at hm
  split_ifs at hm with a
  · exact absurd rfl hm
  simp only [Circuit.pass, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
  obtain ⟨n, _, hn⟩ := exists_ne_zero_of_sum_ne_zero hm
  have nx := ((C).expand_supp (d + 1) top n m (fun _ => (C).depth_le n) (right_ne_zero_of_mul hn)).2
  rcases expand_cases _ _ _ _ (right_ne_zero_of_mul hn) with rfl | ⟨g, l, e, dg, ml⟩
  · exact hw _ (left_ne_zero_of_mul hn)
  have lg : g.val < x.1.length := by
    by_contra c; rw [(gate_out (not_lt.1 c)).1] at e; cases e; cases ml
  have kg := (h.kind lg).1.1 ⟨l, e⟩
  obtain ⟨o1, o2, o3⟩ := h.formed.gate lg kg.ge
  have e' := h.gate_gate lg kg.ge
  rw [wr_self, e, if_pos kg] at e'
  cases e'
  have dg' := h.depth_eq lg
  rw [wr_self, dg] at dg'
  have mv : x.1[g.val]!.left = m.val ∨ x.1[g.val]!.right = m.val := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ml
    rcases ml with rfl | rfl <;> rw [h.val (by omega)] <;> simp
  have lm : m.val < x.1.length := by omega
  have dm := h.depth_eq lm
  rw [wr_self] at dm
  refine ⟨lm, (em _).imp id fun k => ⟨lm, .inr ⟨_, lg, kg.ge, mv, ?_, fun c => k c.1⟩⟩⟩
  have : x.1[m.val]!.depth ≤ d + 1 := by rcases mv with e | e <;> rw [e] at o3 <;> omega
  rcases h.formed.cases lm with ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e | e⟩
  · rw [e]; simp only; omega
  · rw [e]; simp only; omega
  · have := not_and.1 nx ((h.kind lm).1.2 e); omega
  · have : ¬ (C).depth m = d + 1 := fun c => a (((C).mem_ands _ _).2 ⟨(h.kind lm).2.2 e, c⟩)
    omega
theorem factors (d : ℕ) (w : Wire → K) (i : ℕ) : Stored x ((C).factors d w i).1 ∧ Stored x ((C).factors d w i).2 := by
  rw [h.factors_eq]
  split_ifs with c
  · obtain ⟨a, b, -⟩ := mem_gatesAt.1 (List.getElem_mem c)
    rw [← getElem!_pos (gatesAt x.1 3 d) i c] at a b
    have := h.formed.gate a (by omega)
    exact ⟨h.single ⟨by omega, .inr ⟨_, a, by omega, .inl rfl, by omega, by omega⟩⟩ _,
      h.single ⟨by omega, .inr ⟨_, a, by omega, .inr rfl, by omega, by omega⟩⟩ _⟩
  · exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
theorem runs {t : ℕ → ℕ → F2} {k : ℕ} (T : ℕ → R → K) (kv : J → K) (hT : ∀ r, ∀ i < rows, T r (ρ i) = algebraMap F2 K (t r i))
    (hk : ∀ i < keys, kv (κ i) = bt k i) : Runs keys x.1 t k fun n r => (C).val kv (T r) (wr n) := fun n hn r => by
  rcases h.formed.cases hn with ⟨a, e⟩ | ⟨i, a, rfl, e⟩ | ⟨_, e⟩
  · simp only [e, if_true, (C).val_row kv _ (h.gate_row a), hT r n a]
  · have := h.gate_key a
    simp only [e, one_ne_zero, if_false, if_true]
    split_ifs with c
    · rw [h.keyName i c] at this; rw [(C).val_key kv _ this, hk i c]
    · rw [show i = keys by omega, h.one] at this; rw [show i = keys by omega, (C).val_one kv _ this]
  · have := h.gate_gate hn (by omega)
    rw [if_neg (by omega), if_neg (by omega)]
    dsimp only
    split_ifs at this ⊢ with c
    · rw [(C).val_xor kv _ this]; simp
    · rw [(C).val_and kv _ this]
end Good
theorem key_sum {ns t k V} (h : Formed rows keys ns) (hV : Runs keys ns t k V) (w : ℕ → K) (r : ℕ) :
    ∑ m ∈ range ns.length, (if ns[m]!.kind = 1 then 0 else w m * V m r) + (w (rows + keys) + ∑ i ∈ range keys, bt k i * w (rows + i)) =
      ∑ m ∈ range ns.length, w m * V m r := by
  have := h.long
  have : ∑ m ∈ range ns.length, (if ns[m]!.kind = 1 then w m * V m r else 0) = w (rows + keys) + ∑ i ∈ range keys, bt k i * w (rows + i) := by
    rw [← sum_subset (range_subset_range.2 (show rows + keys + 1 ≤ _ from this)) fun m a b => if_neg (by
      have := (h.gates m (by simpa using b) (mem_range.1 a)).1; omega), sum_range_succ, sum_range_add,
      sum_eq_zero fun m a => if_neg (by rw [h.at_row (mem_range.1 a)]; simp), zero_add, add_comm, hV _ this, h.at_key le_rfl]
    refine congrArg₂ _ (by simp) (sum_congr rfl fun i hi => ?_)
    have hi := mem_range.1 hi
    rw [hV _ (by omega), h.at_key hi.le]; simp [hi, mul_comm]
  rw [← this, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by split_ifs <;> simp
theorem IsPoint.read {n : ℕ} {l : List U128} {p : Fin n → K} (h : IsPoint l p) : fv l = Bytes.read p := funext fun i => by
  unfold Bytes.read; split_ifs with c
  exacts [h.2 ⟨i, c⟩, fv_ge (h.1 ▸ not_lt.1 c)]
theorem eqW_read {n : ℕ} (r : Fin n → K) : Sumcheck.eqW r = fun j : Fin n => eqs (Bytes.read r) j := by
  funext j; simp [Sumcheck.eqW, eqs, Bytes.read]

variable {z : Size} {X : Type} (L : Lists K X R J Wire z) (s : L.St) (kv : J → K) {V : ℕ → ℕ → K}
  (G : Good row key ρ κ rows keys z.top x) (hC : L.circuit s = circuitOf row key z.top x.1 x.2)
  (hV : ∀ n < x.1.length, ∀ p < 2 ^ z.ν, V n (rowOf p) = (L.circuit s).val kv (L.table s (vtx z.ν p)) (wr n))
include hV in
theorem ext_eq (y : Fin z.ν → K) {n : ℕ} (hn : n < x.1.length) :
    (L.circuit s).ext kv (L.table s) y (wr n) = ml z.ν (Bytes.read y) fun p => V n (rowOf p) :=
  (mle_eq _ _).trans (ml_congr (fun _ _ => rfl) fun p hp => (hV n hn p hp).symm)
/-- S is the summand of depth d + 1 for the weights w, and l holds the weights of Λ. -/
structure Depth (S : list.prover.Summand) (x : Built) (ws : List ℕ) (d : Fin z.top) (w : Wire → K) (l : List U128) : Prop where
  count : S.gate_weights.val.length = (gatesAt x.1 3 (d + 1)).length
  weight : ∀ g < S.gate_weights.val.length, fv S.gate_weights.val g = (L.circuit s).pass (d + 1) w (wr (gatesAt x.1 3 (d + 1))[g]!)
  ops : ∀ g < S.gate_weights.val.length, ws[go S g 0]! = x.1[(gatesAt x.1 3 (d + 1))[g]!]!.left ∧
    ws[go S g 1]! = x.1[(gatesAt x.1 3 (d + 1))[g]!]!.right ∧ ws[go S g 0]! < x.1.length ∧ ws[go S g 1]! < x.1.length
  (length : l.length = x.1.length) (rest : wt l = (L.circuit s).rest (d + 1) w)
variable {L s} {S : list.prover.Summand} {ws : List ℕ} {d : Fin z.top} {w : Wire → K} {l : List U128} (hS : Depth L s S x ws d w l)
include G hC hV hS
theorem Depth.sides (y : Fin z.ν → K) {i : ℕ} (hi : i < 2 ^ z.lg d) :
    L.left s kv d w y (vtx _ i) = (if i < S.gate_weights.val.length then
      fv S.gate_weights.val i * ml z.ν (Bytes.read y) (opT V ws (go S i 0)) else 0) ∧
    L.right s kv d w y (vtx _ i) = if i < S.gate_weights.val.length then ml z.ν (Bytes.read y) (opT V ws (go S i 1)) else 0 := by
  have := G.factors_eq (d + 1) w i
  rw [← hC, ← hS.count] at this
  simp only [Lists.left, Lists.right, num_vtx hi, this]
  split_ifs with c
  · obtain ⟨a, b, a', b'⟩ := hS.ops i c
    simp only [single_dotProduct, ← a, ← b, ext_eq L s kv hV y a', ext_eq L s kv hV y b', ← hS.weight i c, one_mul]
    exact ⟨rfl, rfl⟩
  · simp
omit hV in
theorem Depth.le : S.gate_weights.val.length ≤ 2 ^ z.lg d := by
  rw [lg_eq L s G hC, hS.count]; exact Nat.le_pow_clog (by omega) _
theorem Depth.summand (y : Fin z.ν → K) : L.summand s kv d w y = ∑ g ∈ range (S.gate_weights.val.length + 1),
    ml z.ν (Bytes.read y) (tA S (opT V ws) (fun p => ∑ m ∈ range x.1.length, fv l m * V m (rowOf p)) g) *
      ml z.ν (Bytes.read y) (tB S (opT V ws) g) := by
  have := G.formed.small
  rw [sum_tabs S _ _ (ml z.ν (Bytes.read y)) fun c f => ws_mul .., ml_one, mul_one, Lists.summand, sum_cube,
    ← sum_subset (range_subset_range.2 (hS.le G hC)), ← hS.rest, dotProduct, sum_wire, ← sum_subset (range_subset_range.2 this), ml, ws_sum]
  · refine congrArg₂ _ (sum_congr rfl fun g hg => ?_) (sum_congr rfl fun m hm => ?_)
    · have := hS.sides kv G hC hV y ((mem_range.1 hg).trans_le (hS.le G hC))
      rw [this.1, this.2, if_pos (mem_range.1 hg), if_pos (mem_range.1 hg), mul_assoc]
    · rw [ext_eq L s kv hV y (mem_range.1 hm), wt_wr ((mem_range.1 hm).trans_le this), ws_mul]
  · intro m a b; rw [wt_wr (mem_range.1 a), fv_ge (by simpa [hS.length] using b), zero_mul]
  · intro g a b; rw [(hS.sides kv G hC hV y (mem_range.1 a)).2, if_neg (by simpa using b), mul_zero]
end VrfRefine.Rotatable
