import VrfRefine.Rotatable.Proof.List.Cube
/-! # The model's circuit, by the numbers of its nodes -/
noncomputable section
namespace VrfRefine.Rotatable
open Vrf.Transparency Vrf.Transparency.Bytes Vrf.Math.Sumcheck Finset Function

/-- The model decides equality of wires classically. -/
@[reducible] instance (priority := high) wireEq : DecidableEq Wire := fun a b => Classical.propDecidable (a = b)
def wr (n : ℕ) : Wire := .ofNat _ n
theorem wr_val {n : ℕ} (h : n < 2 ^ 18) : (wr n).val = n := Nat.mod_eq_of_lt h
@[simp] theorem wr_self (n : Wire) : wr n.val = n := Fin.ext (wr_val n.2)
theorem sum_wire (f : Wire → K) : ∑ n, f n = ∑ n ∈ range (2 ^ 18), f (wr n) := by rw [sum_range]; simp only [wr_self]
/-- The nodes are well formed, and ρ and κ name the bits of the row and of the key. -/
structure Good {R J : Type} (row : ℕ → Option R) (key : ℕ → Option J) (ρ : ℕ → R) (κ : ℕ → J) (rows keys top : ℕ) (x : Built) :
    Prop where
  (formed : Formed rows keys x.1) (depth : ∀ n ∈ x.1, n.depth ≤ top) (outs : ∀ o ∈ x.2, o < x.1.length)
  (rowName : ∀ i < rows, row i = some (ρ i)) (keyName : ∀ i < keys, key i = some (κ i)) (one : key keys = none)
variable {R J : Type} {row : ℕ → Option R} {key : ℕ → Option J} {ρ : ℕ → R} {κ : ℕ → J} {rows keys top : ℕ} {x : Built}
theorem mem_gatesAt {ns : List Node} {k d n : ℕ} : n ∈ gatesAt ns k d ↔ n < ns.length ∧ ns[n]!.kind = k ∧ ns[n]!.depth = d := by
  simp [gatesAt]
theorem gatesAt_lt (ns : List Node) (k d : ℕ) : (gatesAt ns k d).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem filter_lt {N : ℕ} (p : Fin N → Bool) : ((List.finRange N).filter p).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
theorem gatesAt_length (ns : List Node) (k d : ℕ) : (gatesAt ns k d).length ≤ ns.length :=
  (List.length_filter_le ..).trans List.length_range.le
namespace Formed
variable {ns : List Node} (h : Formed rows keys ns)
include h
theorem long : rows + keys < ns.length := by have := h.start.length_le; simp [inputs] at this; omega
theorem at_row {i : ℕ} (hi : i < rows) : ns[i]! = ⟨0, i, 0, 0⟩ := by
  obtain ⟨t, rfl⟩ := h.start; simp [inputs, List.getElem?_append_left, hi]
theorem at_key {i : ℕ} (hi : i ≤ keys) : ns[rows + i]! = ⟨1, i, 0, 0⟩ := by
  obtain ⟨t, rfl⟩ := h.start
  simp [inputs, List.getElem!_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left, Nat.lt_succ_of_le hi]
theorem cases {n : ℕ} (hn : n < ns.length) : (n < rows ∧ ns[n]! = ⟨0, n, 0, 0⟩) ∨
    (∃ i ≤ keys, n = rows + i ∧ ns[n]! = ⟨1, i, 0, 0⟩) ∨ rows + keys < n ∧ (ns[n]!.kind = 2 ∨ ns[n]!.kind = 3) := by
  by_cases a : n < rows
  · exact .inl ⟨a, h.at_row a⟩
  by_cases b : rows + keys < n
  · exact .inr (.inr ⟨b, (h.gates n b hn).1⟩)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 a)
  exact .inr (.inl ⟨i, by omega, rfl, h.at_key (by omega)⟩)
theorem gate {n : ℕ} (hn : n < ns.length) (k : 2 ≤ ns[n]!.kind) : ns[n]!.left ≤ ns[n]!.right ∧
    ns[n]!.right < n ∧ ns[n]!.depth = max ns[ns[n]!.left]!.depth ns[ns[n]!.right]!.depth + (ns[n]!.kind - 2) := by
  rcases h.cases hn with ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨a, _⟩
  · simp [e] at k
  · simp [e] at k
  · exact (h.gates n a hn).2
end Formed
namespace Good
variable (h : Good row key ρ κ rows keys top x)
local notation "C" => circuitOf row key top (Prod.fst x) (Prod.snd x)
include h
theorem val {n : ℕ} (hn : n < x.1.length) : (wr n).val = n := wr_val (hn.trans_le h.formed.small)
theorem depth_eq {n : ℕ} (hn : n < x.1.length) : (C).depth (wr n) = x.1[n]!.depth := by
  show min x.1[(wr n).val]!.depth top = _
  rw [h.val hn, min_eq_left (h.depth _ (by simp [hn]))]
theorem gate_row {i : ℕ} (hi : i < rows) : (C).gate (wr i) = .row (ρ i) := by
  have := h.formed.long
  simp [circuitOf, gateOf, h.val (show i < _ by omega), h.formed.at_row hi, show ¬ x.1.length ≤ i by omega, h.rowName i hi, - List.getElem!_eq_getElem?_getD]
theorem gate_key {i : ℕ} (hi : i ≤ keys) : (C).gate (wr (rows + i)) = (key i).elim .one .key := by
  have := h.formed.long
  simp [circuitOf, gateOf, h.val (show rows + i < _ by omega), h.formed.at_key hi, show ¬ x.1.length ≤ rows + i by omega,
    - List.getElem!_eq_getElem?_getD]
theorem gate_gate {n : ℕ} (hn : n < x.1.length) (k : 2 ≤ x.1[n]!.kind) : (C).gate (wr n) =
    if x.1[n]!.kind = 2 then .xor [wr x.1[n]!.left, wr x.1[n]!.right] else .and (wr x.1[n]!.left) (wr x.1[n]!.right) := by
  obtain ⟨a, b, c⟩ := h.formed.gate hn k
  have d1 := h.depth_eq hn
  have d2 := h.depth_eq (show x.1[n]!.left < _ by omega)
  have d3 := h.depth_eq (show x.1[n]!.right < _ by omega)
  show gateOf _ _ _ _ _ = _
  unfold gateOf
  simp only [h.val hn]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos]
  · rfl
  change _ = _ at d1 d2 d3
  simp only [circuitOf] at d1 d2 d3
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (wr _).val < (wr _).val; rw [h.val hn, h.val (by omega)]; omega
  · show (wr _).val < (wr _).val; rw [h.val hn, h.val (by omega)]; omega
  · exact (congrArg (· + _) d2).le.trans (by omega)
  · exact (congrArg (· + _) d3).le.trans (by omega)
omit h in
theorem gate_out {n : Wire} (hn : x.1.length ≤ n.val) : (C).gate n = .xor [] ∧ (C).depth n = 0 := by
  constructor
  · simp [circuitOf, gateOf, hn]
  · show min x.1[n.val]!.depth top = 0
    rw [getElem!_neg x.1 _ (by omega)]; exact Nat.zero_min _
theorem kind {n : Wire} (hn : n.val < x.1.length) :
    ((C).IsXor n ↔ x.1[n.val]!.kind = 2) ∧ ((C).IsAnd n ↔ x.1[n.val]!.kind = 3) := by
  unfold Circuit.IsXor Circuit.IsAnd
  rcases h.formed.cases hn with ⟨a, e⟩ | ⟨i, a, b, e⟩ | ⟨a, k⟩
  · have := h.gate_row a
    rw [wr_self] at this; simp [this, e, - List.getElem!_eq_getElem?_getD]
  · have := h.gate_key a
    rw [← b, wr_self] at this; rw [this, e]; cases key i <;> simp
  · have := h.gate_gate hn (by omega)
    rw [wr_self] at this; rcases k with k | k <;> simp [this, k, - List.getElem!_eq_getElem?_getD]
theorem mem_map {k d : ℕ} {n : Wire} : n ∈ (gatesAt x.1 k d).map wr ↔ n.val ∈ gatesAt x.1 k d :=
  ⟨fun m => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m; rwa [h.val (mem_gatesAt.1 ha).1],
    fun m => List.mem_map.2 ⟨_, m, wr_self n⟩⟩
theorem map_lt (k d : ℕ) : ((gatesAt x.1 k d).map wr).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (gatesAt_lt _ k d).imp_of_mem fun a b c => by
    rw [Fin.lt_def, h.val (mem_gatesAt.1 a).1, h.val (mem_gatesAt.1 b).1]; exact c
theorem ands_eq (d : ℕ) : (C).ands d = (gatesAt x.1 3 d).map wr := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (by dsimp only [circuitOf]; exact filter_lt _) (h.map_lt 3 d) fun n => ?_
  rw [Circuit.mem_ands, h.mem_map, mem_gatesAt]
  by_cases c : n.val < x.1.length
  · rw [← (h.kind c).2, ← h.depth_eq c, wr_self]; simp [c, Circuit.IsAnd]
  · simp [c, (gate_out (not_lt.1 c)).1]
theorem pass_eq (d : ℕ) (w : Wire → K) (hw : ∀ n, x.1.length ≤ n.val → w n = 0) :
    (C).pass d w = ((gatesAt x.1 2 d).map wr).foldr (C).give w := by
  classical
  obtain ⟨l, hl, hs⟩ : ∃ l : List Wire, (∀ n, n ∈ l ↔ x.1.length ≤ n.val ∧ d = 0) ∧ l.Pairwise (· < ·) :=
    ⟨(List.finRange _).filter fun n => x.1.length ≤ n.val ∧ d = 0, by simp, filter_lt _⟩
  rw [← (C).passLoop K d ((gatesAt x.1 2 d).map wr ++ l) w, List.foldr_append]
  · congr 1
    have : ∀ n ∈ l, x.1.length ≤ n.val := fun n m => ((hl n).1 m).1
    clear hl hs
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, ih fun n m => this n (.tail _ m), Circuit.give, (gate_out (this a (.head _))).1]
      simp [hw a (this a (.head _))]
  · intro n
    rw [List.mem_append, h.mem_map, mem_gatesAt, hl]
    by_cases c : n.val < x.1.length
    · rw [← (h.kind c).1, ← h.depth_eq c, wr_self]; simp [c, Circuit.IsXor]
    · simp [c, gate_out (not_lt.1 c), not_lt.1 c, eq_comm]
  · refine List.pairwise_append.2 ⟨(h.map_lt 2 d).imp le_of_lt, hs.imp le_of_lt, fun a ha b hb => ?_⟩
    exact ((mem_gatesAt.1 (h.mem_map.1 ha)).1.trans_le ((hl b).1 hb).1).le
theorem factors_eq (d : ℕ) (w : Wire → K) (i : ℕ) : (C).factors d w i = if i < (gatesAt x.1 3 d).length then
    let g := (gatesAt x.1 3 d)[i]!
    (Pi.single (wr x.1[g]!.left) ((C).pass d w (wr g)), Pi.single (wr x.1[g]!.right) 1) else 0 := by
  have some (D : Circuit R J Wire) {g a b} (e : (D.ands d)[i]? = some g) (e' : D.gate g = .and a b) :
      D.factors d w i = (Pi.single a (D.pass d w g), Pi.single b 1) := by simp only [Circuit.factors, e, e']
  have none (D : Circuit R J Wire) (e : (D.ands d)[i]? = none) : D.factors d w i = 0 := by simp only [Circuit.factors, e]
  split_ifs with c
  · obtain ⟨a, b, -⟩ := mem_gatesAt.1 (List.getElem_mem c)
    rw [getElem!_pos (gatesAt x.1 3 d) i c]
    exact some _ (by rw [h.ands_eq, List.getElem?_map, List.getElem?_eq_getElem c]; rfl)
      (by rw [h.gate_gate a (by omega), if_neg (by omega)])
  · exact none _ (by rw [h.ands_eq]; simp [not_lt.1 c])
theorem input_dot {ι : Type} [Fintype ι] [DecidableEq ι] (k : J → K) (t : (ι → Bool) → R → K) (r : ι → K) (d : ℕ) (w : Wire → K) :
    (C).pass d w ⬝ᵥ (C).input k t r = ∑ j ∈ range rows, (C).rest d w (wr j) * mle (fun i => t i (ρ j)) r +
      ((C).rest d w (wr (rows + keys)) + ∑ i ∈ range keys, k (κ i) * (C).rest d w (wr (rows + i))) := by
  have := h.formed.long
  have := h.formed.small
  have : (C).pass d w ⬝ᵥ (C).input k t r = (C).rest d w ⬝ᵥ (C).input k t r := sum_congr rfl fun n _ => by
    unfold Circuit.rest; split_ifs with c
    · obtain ⟨a, b, e⟩ := (((C).mem_ands _ _).1 c).1
      simp [Circuit.input, e]
    · rfl
  rw [this, dotProduct, sum_wire, ← sum_subset (range_subset_range.2 (show rows + keys + 1 ≤ 2 ^ 18 by omega)), sum_range_succ,
    sum_range_add, add_assoc, add_comm (∑ _ ∈ range keys, _)]
  · refine congrArg₂ _ ?_ ?_
    · exact sum_congr rfl fun j hj => by rw [Circuit.input, h.gate_row (mem_range.1 hj)]
    · rw [Circuit.input, h.gate_key le_rfl, h.one]
      exact congrArg₂ _ (mul_one _) (sum_congr rfl fun j hj => by
        rw [Circuit.input, h.gate_key (mem_range.1 hj).le, h.keyName j (mem_range.1 hj), mul_comm]; rfl)
  · intro n _ hn
    have hn : rows + keys < n := by simpa using hn
    unfold Circuit.input
    by_cases c : n < x.1.length
    · rw [h.gate_gate c (by have := (h.formed.gates n hn c).1; omega)]; split_ifs <;> simp
    · rw [(gate_out (by rw [wr_val (mem_range.1 ‹_›)]; omega)).1]; simp
end Good
end VrfRefine.Rotatable
