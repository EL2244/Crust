import SpnFromLpn.Explicit.Gates
import SpnFromLpn.Scales.Trees
import Shared.Complexity.PolyTime.Calculus.MoreLists

/-!
# The trees take polynomial time

The first `N` gates of a tree depend only on the first `N` gates of the tree below it. So they can be computed level by
level, without ever holding more than polynomially many gates.
-/

namespace SpnFromLpn
open Complexity

theorem node_relabel {A A' : Type} (f : A → A') (n m l : ℕ) (c : KeyedCircuit (A ⊕ Fin 4)) :
    relabel (Sum.map (Sum.map (Sum.map f id) (Sum.map f id)) id) (node n m l c) = node n m l (relabel (Sum.map f id) c) := by
  have roots : Sum.map (Sum.map (Sum.map f id) (Sum.map f id)) id ∘ Sum.map (Sum.map .inr .inr) id =
      (Sum.map (Sum.map .inr .inr) id : Roots → Node A') := by
    funext w
    rcases w with (_ | _) | _ <;> rfl
  simp only [node, phase, onLeft, onRight, onRoots, relabel_append, relabel_repeated, relabel_relabel, roots]
  rfl

section
variable {V W : Type} {N : ℕ} {a a' b b' : KeyedCircuit V}

theorem take_append_congr (ha : a.take N = a'.take N) (hb : b.take N = b'.take N) : (a ++ b).take N = (a' ++ b').take N := by
  have clip (a b : KeyedCircuit V) : (a ++ b).take N = (a.take N ++ b.take N).take N := by
    simp only [List.take_append, List.take_take, List.length_take, Nat.min_self]
    rw [show min (N - min N a.length) N = N - a.length by omega]
  rw [clip, ha, hb, ← clip]

theorem take_relabel_congr (f : V → W) (h : a.take N = a'.take N) : (relabel f a).take N = (relabel f a').take N := by
  simp only [relabel, ← List.map_take, h]

theorem take_repeated_congr (h : a.take N = a'.take N) : ∀ n, (repeated n a).take N = (repeated n a').take N
  | 0 => rfl
  | n + 1 => take_append_congr h (take_repeated_congr h n)

theorem take_node_congr {c c' : KeyedCircuit (V ⊕ Fin 4)} (h : c.take N = c'.take N) (n m l : ℕ) :
    (node n m l c).take N = (node n m l c').take N := by
  have phases (gadget) : (phase n c gadget).take N = (phase n c' gadget).take N :=
    take_append_congr (take_relabel_congr _ h) (take_repeated_congr (take_append_congr (take_relabel_congr _ h) rfl) n)
  exact take_append_congr (take_append_congr (take_repeated_congr (take_append_congr (take_repeated_congr (phases _) l)
    (phases _)) m) (take_relabel_congr _ h)) (take_relabel_congr _ h)

end

theorem clipped_succ (N K t d : ℕ) : clipped N K t (d + 1) = (relabel (Sum.map interleave id)
    (node (mixingTime * t) (t ^ cutsExponent) (dimension K t d) (clipped N K t d))).take N := by
  refine Eq.trans ?_ (take_relabel_congr _ (take_node_congr (c := relabel (Sum.map (number d) id) (tree K t d))
    (by rw [clipped, List.take_take, Nat.min_self]) ..))
  rw [← node_relabel, relabel_relabel, Sum.map_comp_map]
  rfl

/-- The dimension can be found without writing down any large power of two. -/
theorem dimension_eq (K t d : ℕ) :
    dimension K t d = min K (min (2 ^ (8 * min (2 ^ d) (K + 1) - 8)) K * (16 * t ^ cutsExponent) + t) := by
  have columns : min (2 ^ (8 * min (2 ^ d) (K + 1) - 8)) K = min (2 ^ (8 * 2 ^ d - 8)) K := by
    rcases le_total (2 ^ d) (K + 1) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (Nat.lt_two_pow_self.le.trans' (by omega)),
        min_eq_right (Nat.lt_two_pow_self.le.trans' (by omega))]
  rw [columns, dimension, addresses_eq]
  generalize 2 ^ (8 * 2 ^ d - 8) = q
  generalize 16 * t ^ cutsExponent = M
  rcases le_total q K with h | h
  · rw [min_eq_left h]
  rcases M.eq_zero_or_pos with rfl | pos
  · rfl
  have := Nat.le_mul_of_pos_right q pos
  have := Nat.le_mul_of_pos_right K pos
  rw [min_eq_right h]
  omega

variable {α : Type} {e : α → Complexity.Tree} {N K t : α → ℕ}

@[local ptime] theorem ptime_onAddress {A A' : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (A' a)] {f : ∀ a, A a → A' a}
    {w : ∀ a, A a ⊕ Fin 4} (hw : PTime e w) (hf : PTime (ext e A) fun p => f p.1 p.2) :
    PTime e fun a => Sum.map (f a) id (w a) :=
  PTime.sumElim (ι := fun a => A' a ⊕ Fin 4) (f := fun a w => .inl (f a w)) (g := fun _ => .inr) hw hf.inl PTime.var.inr

@[local ptime] theorem ptime_node {n m l : α → ℕ} {c : α → KeyedCircuit (ℕ ⊕ Fin 4)} (hn : PTime e n) (hm : PTime e m)
    (hl : PTime e l) (hc : PTime e c) : PTime e fun a => node (n a) (m a) (l a) (c a) := by
  unfold node phase onLeft onRight
  ptime

@[local ptime] theorem ptime_dimension {d : α → ℕ} (hK : PTime e K) (ht : PTime e t) (hd : PTime e d) :
    PTime e fun a => dimension (K a) (t a) (d a) := by
  have wires := ((PTime.const 8).mulNat ((PTime.const 2).min_pow hd (hK.addNat (.const 1)))).subNat (.const 8)
  have columns := (PTime.const 2).min_pow wires hK
  exact (hK.minNat ((columns.mulNat ((PTime.const 16).mulNat (ht.powConst cutsExponent))).addNat ht)).congr
    fun _ => dimension_eq ..

@[local ptime] theorem ptime_clipped {d : ∀ a, Fin (Nat.log 2 (N a) + 1)} (hN : PTime e N) (hK : PTime e K) (ht : PTime e t)
    (hd : PTime e d) : PTime e fun a => clipped (N a) (K a) (t a) (d a).val := by
  let used (a : α) : List (ℕ ⊕ Fin 4) := (List.range (8 * (N a + 1))).map (fun n => .inl n) ++ (List.finRange 4).map .inr
  have wire : SmallIf e fun a w => w ∈ used a := .mem (by unfold used; ptime)
  have gate : SmallIf e fun a (g : KeyedGate (ℕ ⊕ Fin 4)) => g.fst ∈ used a ∧ g.snd ∈ used a ∧ g.target ∈ used a :=
    let ⟨b, bound, small⟩ := wire.prod (wire.prod wire)
    ⟨b, bound, fun a g => small a (g.fst, g.snd, g.target)⟩
  refine PTime.recursion (σ := fun a => clipped (N a) (K a) (t a)) (n := fun a => (d a).val)
    (fun a i c => (relabel (Sum.map interleave id)
      (node (mixingTime * t a) (t a ^ cutsExponent) (dimension (K a) (t a) i) c)).take (N a))
    (fun _ _ => clipped_succ ..) (.list hN.pbound gate) (fun a i low => ⟨List.length_take_le .., fun g hg => ?_⟩) hd ?_ ?_
  · have fits : 2 ^ i ≤ N a + 1 :=
      Nat.pow_le_of_le_log (by omega) ((low.trans (d a).is_le).trans (Nat.log_mono_right (by omega)))
    have mem (w : Address i ⊕ Fin 4) : Sum.map (number i) id w ∈ used a := by
      rcases w with w | j
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (by have := number_lt i w; omega)))
      · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hg)
    exact ⟨mem _, mem _, mem _⟩
  · exact hN.take ((ptime_repeated ((PTime.const mixingTime).mulNat ht) (.const _)).congr fun _ => relabel_repeated ..)
  · simp only [interleave]
    ptime

theorem ptime_trees (hN : PTime e N) : PTime e fun a => trees (N a) := by
  unfold trees nthWire
  ptime

end SpnFromLpn
