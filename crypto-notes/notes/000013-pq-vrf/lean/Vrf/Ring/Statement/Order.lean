import Vrf.Ring.Statement.Heap
/-! # The seed tree of ref.py, for groups of any depths

The leaves are listed by index and then by group. With L leaves, the one at place t of the list stands at L + t, node p has the
children 2p and 2p + 1, and the halves hang from 2 and 3. -/
noncomputable section
namespace Vrf.Ring.Order
open Classical Vrf.Vole Vrf.Math Finset Code
variable {τ : ℕ} [NeZero τ] {n : Fin τ → ℕ}

abbrev Leaf (n : Fin τ → ℕ) := Σ i, Idx (n i)
instance : Nonempty (Leaf n) := ⟨⟨0, 0⟩⟩
/-- An index as a number, the first turn lowest. -/
def num {m : ℕ} (j : Idx m) : ℕ := Nat.ofBits fun t => decide (j t = 1)
def key (x : Leaf n) : ℕ := τ * num x.2 + x.1
def size (n : Fin τ → ℕ) : ℕ := Fintype.card (Leaf n)
def spot (x : Leaf n) : ℕ := size n + #{y : Leaf n | key y < key x}
def heap (n : Fin τ → ℕ) (p : ℕ) : Tr ℕ (Leaf n) :=
  if 0 < p ∧ p < size n then .node p (heap n (2 * p)) (heap n (2 * p + 1)) else .leaf (Function.invFun spot p)
termination_by size n - p
decreasing_by all_goals omega

theorem num_inj {m : ℕ} {j j' : Idx m} (h : num j = num j') : j = j' := funext fun t => by
  have := congrArg (·.testBit t) h
  simp only [num, Nat.testBit_ofBits_lt _ _ t.2, Fin.eta, decide_eq_decide] at this
  generalize j t = a, j' t = b at this; revert a b; decide
theorem key_inj : Function.Injective (key (n := n)) := fun ⟨i, j⟩ ⟨i', j'⟩ h => by
  have e : i = i' := Fin.ext (by simpa [key, Nat.mod_eq_of_lt] using congrArg (· % τ) h)
  subst e
  exact congrArg _ (num_inj (Nat.eq_of_mul_eq_mul_left (NeZero.pos τ) (Nat.add_right_cancel h)))
omit [NeZero τ] in
theorem spot_lt {x y : Leaf n} (h : key x < key y) : spot x < spot y := Nat.add_lt_add_left (card_lt_card
  ⟨fun z m => by simp only [mem_filter, mem_univ, true_and] at m ⊢; omega, fun s => by simpa using s (by simpa using h : x ∈ _)⟩) _
theorem spot_inj : Function.Injective (spot (n := n)) := fun x y e => key_inj (by
  rcases Nat.lt_trichotomy (key x) (key y) with h | h | h
  exacts [absurd e (spot_lt h).ne, h, absurd e (spot_lt h).ne'])
omit [NeZero τ] in
theorem spot_mem (x : Leaf n) : spot x ∈ Ico (size n) (2 * size n) := by
  have : #{y : Leaf n | key y < key x} < size n := card_lt_card ⟨subset_univ _, fun s => by simpa using s (mem_univ x)⟩
  rw [mem_Ico, spot]; omega
theorem spot_onto {p : ℕ} (h : p ∈ Ico (size n) (2 * size n)) : spot (n := n) (Function.invFun spot p) = p := by
  have : univ.image (spot (n := n)) = Ico (size n) (2 * size n) := eq_of_subset_of_card_le
    (image_subset_iff.2 fun x _ => spot_mem x) (by rw [card_image_of_injective _ spot_inj, Nat.card_Ico, card_univ, ← size]; omega)
  rw [← this] at h
  exact Function.invFun_eq ((mem_image.1 h).imp fun _ => And.right)
theorem mem_leaves {p : ℕ} (hp : 0 < p) (h : p < 2 * size n) (x : Leaf n) : x ∈ (heap n p).leaves ↔ Under p (spot x) := by
  have hx := mem_Ico.1 (spot_mem x)
  fun_induction heap n p with
  | case1 p c a b =>
    exact List.mem_append.trans ((or_congr (a (by omega) (by omega)) (b (by omega) (by omega))).trans
      ⟨fun h => h.elim (·.up (by omega)) (·.up (by omega)), fun h => h.split.resolve_left (by omega)⟩)
  | case2 p c =>
    rw [Tr.leaves, List.mem_singleton]
    refine ⟨fun e => ⟨0, by rw [e, spot_onto (mem_Ico.2 ⟨by omega, h⟩)]; simp⟩, fun u => ?_⟩
    rcases u.split with e | u | u
    · rw [← e, Function.leftInverse_invFun spot_inj]
    all_goals have := u.le; omega
theorem mem_nodes {p q : ℕ} (h : q ∈ (heap n p).nodes) : Under p q := by
  fun_induction heap n p with
  | case1 p c a b =>
    simp only [Tr.nodes, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    exacts [⟨0, by simp⟩, (a h).up (by omega), (b h).up (by omega)]
  | case2 => cases h
theorem nodup_heap {p : ℕ} (hp : 0 < p) (h : p < 2 * size n) : (heap n p).leaves.Nodup ∧ (heap n p).nodes.Nodup := by
  fun_induction heap n p with
  | case1 p c a b =>
    have a := a (by omega) (by omega); have b := b (by omega) (by omega)
    refine ⟨List.Nodup.append a.1 b.1 fun x u v => Under.apart hp ((mem_leaves (by omega) (by omega) x).1 u)
      ((mem_leaves (by omega) (by omega) x).1 v), List.nodup_cons.2 ⟨fun m => ?_, List.Nodup.append a.2 b.2 fun x u v =>
      Under.apart hp (mem_nodes u) (mem_nodes v)⟩⟩
    rcases List.mem_append.1 m with m | m <;> have := (mem_nodes m).le <;> omega
  | case2 => simp [Tr.leaves, Tr.nodes]
theorem one_lt_size : 1 < size n := Fintype.one_lt_card_iff.2 ⟨⟨0, 0⟩, ⟨0, 1⟩, fun e => by simpa using congrFun (eq_of_heq (Sigma.mk.inj e).2) 0⟩
theorem heap_one : heap n 1 = .node 1 (heap n 2) (heap n 3) := by rw [heap, if_pos ⟨one_pos, one_lt_size⟩]
theorem formed : Tr.Formed (heap n 2, heap n 3) := by
  have l := one_lt_size (n := n)
  have h := nodup_heap (n := n) one_pos (by omega)
  have m := fun x : Leaf n => (mem_leaves one_pos (by omega) x).2 (under_one (by have := mem_Ico.1 (spot_mem x); omega))
  rw [heap_one] at h m
  exact ⟨h.1, m, (List.nodup_cons.1 h.2).2⟩
end Vrf.Ring.Order
