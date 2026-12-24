import Vrf.Transparency.Statement.SeedHeap
import Vrf.Vole.Gadget.Main
import Vrf.Vole.Statement.System
/-! The heap holds each leaf once. -/
noncomputable section
namespace Vrf.Batch.AsconBatch
open Classical Common Finset Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Math

section Heap
variable {ι : Type} (n : ℕ) (name : ℕ → ι)
def Under (q p : ℕ) : Prop := ∃ k, q / 2 ^ k = p
theorem Under.le {q p} (h : Under q p) : p ≤ q := let ⟨_, h⟩ := h; h ▸ Nat.div_le_self _ _
theorem under_iff {q p : ℕ} : Under q p ↔ q = p ∨ Under q (2 * p) ∨ Under q (2 * p + 1) := by
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero => left; simpa using h
    | succ k =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at h
      rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ k) with e | e
      · exact .inr (.inl ⟨k, by omega⟩)
      · exact .inr (.inr ⟨k, by omega⟩)
  · rintro (rfl | ⟨k, h⟩ | ⟨k, h⟩)
    · exact ⟨0, by simp⟩
    all_goals exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega⟩
theorem Under.apart {q p} (hp : 0 < p) (a : Under q (2 * p)) (b : Under q (2 * p + 1)) : False := by
  obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b
  rcases le_or_gt k l with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.div_div_eq_div_mul, a] at b
    have := Nat.div_le_self (2 * p) (2 ^ d); omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [add_assoc, pow_add, ← Nat.div_div_eq_div_mul, b, pow_succ', ← Nat.div_div_eq_div_mul] at a
    have := Nat.div_le_self ((2 * p + 1) / 2) (2 ^ d); omega
theorem leaves_heap (p) : (heap n name p).leaves = (heap n id p).leaves.map name := by
  fun_induction heap n name p with
  | case1 p h a b => rw [heap.eq_1 n id p, if_pos h]; simp [Tr.leaves, a, b]
  | case2 p h => rw [heap.eq_1 n id p, if_neg h]; rfl
theorem heap_facts (p) (h0 : 0 < p) (h2 : p < 2 * n) :
    ((heap n id p).leaves.Nodup ∧ ∀ t, t ∈ (heap n id p).leaves ↔ t < n ∧ Under (n + t) p) := by
  fun_induction heap n id p with
  | case1 p h a b =>
    obtain ⟨a, a'⟩ := a (by omega) (by omega); obtain ⟨b, b'⟩ := b (by omega) (by omega)
    refine ⟨List.nodup_append.2 ⟨a, b, fun x hx y hy e => ((a' x).1 hx).2.apart h0 (e ▸ ((b' y).1 hy).2)⟩, fun t => ?_⟩
    rw [Tr.leaves, List.mem_append, a', b', under_iff (p := p), ← and_or_left]
    exact and_congr_right fun _ => ⟨.inr, fun h' => h'.resolve_left (by omega)⟩
  | case2 p h =>
    refine ⟨by simp [Tr.leaves], fun t => ?_⟩
    simp only [Tr.leaves, List.mem_singleton, id]
    refine ⟨fun e => ⟨by omega, 0, by simp; omega⟩, fun ⟨h1, h3⟩ => ?_⟩
    rcases under_iff.1 h3 with e | e | e
    · omega
    all_goals have := e.le; omega
theorem heap_nodes (p) : (heap n name p).nodes.Nodup ∧ ∀ q ∈ (heap n name p).nodes, Under q p := by
  fun_induction heap n name p with
  | case1 p h a b =>
    refine ⟨List.nodup_cons.2 ⟨fun e => ?_, List.nodup_append.2 ⟨a.1, b.1, fun x hx y hy e => (a.2 x hx).apart h.1 (e ▸ b.2 y hy)⟩⟩,
      fun q hq => under_iff.2 ?_⟩
    · rcases List.mem_append.1 e with e | e
      · have := (a.2 _ e).le; omega
      · have := (b.2 _ e).le; omega
    · rcases List.mem_cons.1 hq with e | e
      · exact .inl e
      · exact .inr ((List.mem_append.1 e).imp (a.2 _) (b.2 _))
  | case2 p h => simp [Tr.nodes]
theorem formed_heap (l : List ι) (d : ι) (hn : l.Nodup) (ha : ∀ x, x ∈ l) (h2 : 1 < l.length) :
    Tr.Formed (heap l.length (l.getD · d) 2, heap l.length (l.getD · d) 3) := by
  have e : (heap l.length (l.getD · d) 2).leaves ++ (heap l.length (l.getD · d) 3).leaves =
      (heap l.length id 1).leaves.map (l.getD · d) := by
    rw [← leaves_heap, heap.eq_1 _ _ 1, if_pos ⟨one_pos, h2⟩]; rfl
  obtain ⟨a, b⟩ := heap_facts l.length 1 one_pos (by omega)
  refine ⟨?_, fun x => ?_, ?_⟩
  · rw [e]
    refine a.map_on fun x hx y hy e => ?_
    have hx := ((b x).1 hx).1; have hy := ((b y).1 hy).1
    simp only [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at e
    exact (hn.getElem_inj_iff).1 e
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (ha x)
    rw [e]
    refine List.mem_map.2 ⟨t, (b t).2 ⟨ht, (l.length + t).log2, ?_⟩, List.getD_eq_getElem _ _ ht⟩
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [one_mul]; exact Nat.log2_self_le (by omega)
    · have := @Nat.lt_log2_self (l.length + t); rw [pow_succ] at this; omega
  · have := (heap_nodes l.length (l.getD · d) 1).1
    rw [heap.eq_1 _ _ 1, if_pos ⟨one_pos, h2⟩] at this
    exact (List.nodup_cons.1 this).2
end Heap
theorem bit_inj {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : ∀ t : Fin k, bit a t = bit b t) : a = b :=
  poly_injective (Polynomial.ext fun t => by
    rw [coeff_poly, coeff_poly]
    by_cases ht : t < k
    · exact h ⟨t, ht⟩
    · rw [bit_of_lt ha (not_lt.1 ht), bit_of_lt hb (not_lt.1 ht)])
theorem order_nodup {τ : ℕ} (n : Fin τ → ℕ) (D : ℕ) : (order n D).Nodup := by
  refine ((List.nodup_range.product (List.nodup_finRange τ)).filter _).map_on fun ⟨a, i⟩ hx ⟨b, j⟩ hy e => ?_
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  exact Prod.ext (bit_inj (of_decide_eq_true (List.mem_filter.1 hx).2) (of_decide_eq_true (List.mem_filter.1 hy).2)
    (congrFun (eq_of_heq e))) rfl
theorem mem_order {τ : ℕ} (n : Fin τ → ℕ) (D : ℕ) (h : ∀ i, n i + 1 ≤ D) (x) : x ∈ order n D := by
  obtain ⟨i, x⟩ := x
  have l := Nat.ofBits_lt_two_pow fun t => decide (x t = 1)
  refine List.mem_map.2 ⟨(Nat.ofBits fun t => decide (x t = 1), i), List.mem_filter.2 ⟨?_, decide_eq_true l⟩, ?_⟩
  · simpa using l.trans_le (Nat.pow_le_pow_right two_pos (h i))
  · congr; funext t
    have : ∀ y : F2, (if y = 1 then 1 else 0) = y := by decide
    simp [bit, Nat.testBit_ofBits_lt _ _ t.2, this]
end Vrf.Batch.AsconBatch
