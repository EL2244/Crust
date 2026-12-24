import SpnFromLpn.Tree.Construction

/-!
# The gates of a tree (Lemma 8.10)

A level multiplies the length by about the length of its inner products. The low levels have short ones, and all of them
together cost only a constant power of the dimension.
-/

noncomputable section
namespace SpnFromLpn
open Decks

variable {A : Type} {c : KeyedCircuit (A ⊕ Fin 4)} {n m N : ℕ}

namespace Decks

/-- The number of times that a node runs a subtree. -/
def calls (n m N : ℕ) : ℕ := m * (N + 1) * (n + 1) + 2

theorem length_node :
    (node n m N c).length = calls n m N * c.length + m * n * (N + (anyShuffle (Fin 4 ⊕ Fin 4)).length) := by
  simp only [node, phase, onLeft, onRight, onRoots, calls, List.length_append, length_repeated, length_relabel,
    List.length_singleton]
  ring

theorem node_keepsAddress : KeepsAddress (node n m N c) := by
  have append {d e : KeyedCircuit (Node A)} (hd : KeepsAddress d) (he : KeepsAddress e) : KeepsAddress (d ++ e) :=
    fun g hg => (List.mem_append.1 hg).elim (hd g) (he g)
  have again {k} {d : KeyedCircuit (Node A)} (hd : KeepsAddress d) : KeepsAddress (repeated k d) :=
    fun g hg => hd g (mem_of_mem_repeated hg)
  have left : KeepsAddress (onLeft c) := List.forall_mem_map.2 fun _ _ _ => ⟨rfl, rfl⟩
  have right : KeepsAddress (onRight c) := List.forall_mem_map.2 fun _ _ _ => ⟨rfl, rfl⟩
  have step {d : KeyedCircuit Roots} (writes : ∀ g ∈ d, g.target.isRight) : KeepsAddress (phase n c d) := by
    refine append left (again (append right (List.forall_mem_map.2 fun g hg h => ?_)))
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (writes g hg)
    simp [hj] at h
  exact append (append (again (append (again (step (by simp [productGate]))) (step (anyShuffle_spec _).writes))) right) left

theorem calls_mul_length_le (K t d : ℕ) :
    calls (mixingTime * t) (t ^ cutsExponent) (dimension K t d) * (tree K t d).length ≤ (tree K t (d + 1)).length :=
  (Nat.le_add_right _ _).trans length_node.ge

theorem tree_length_pos (K : ℕ) {t : ℕ} (ht : 1 ≤ t) : ∀ d, 1 ≤ (tree K t d).length
  | 0 => (Nat.mul_pos (Nat.mul_pos mixingTime_pos ht)
      (List.length_pos_iff.2 (anyShuffle_ne_nil Empty))).trans_eq (length_repeated _ _).symm
  | d + 1 => (Nat.mul_pos (Nat.succ_pos _) (tree_length_pos K ht d)).trans_le (calls_mul_length_le K t d)

theorem four_mul_length_le (K : ℕ) {t : ℕ} (ht : 1 ≤ t) (d : ℕ) : 4 * (tree K t d).length ≤ (tree K t (d + 1)).length := by
  have two : 1 * 2 ≤ t ^ cutsExponent * (dimension K t d + 1) * (mixingTime * t + 1) :=
    Nat.mul_le_mul (Nat.mul_pos (Nat.pow_pos ht) (Nat.succ_pos _)) (Nat.succ_le_succ (Nat.mul_pos mixingTime_pos ht))
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right two 2)).trans (calls_mul_length_le K t d)

theorem four_pow_le_length (K : ℕ) {t : ℕ} (ht : 1 ≤ t) : ∀ d, 4 ^ d ≤ (tree K t d).length
  | 0 => tree_length_pos K ht 0
  | d + 1 => (pow_succ' 4 d).trans_le ((Nat.mul_le_mul_left 4 (four_pow_le_length K ht d)).trans (four_mul_length_le K ht d))

/-- A level costs a power of `t`, times the dimension or the number of columns, whichever is less. -/
theorem tree_length_step : ∃ C, ∀ K t, 1 ≤ K → 2 ≤ t → (tree K t 0).length ≤ t ^ C ∧
    ∀ d, (tree K t (d + 1)).length ≤ t ^ C * min K (2 ^ (8 * 2 ^ d)) * (tree K t d).length := by
  obtain ⟨E, hE⟩ : ∃ E,
    E = cutsExponent + mixingTime + (anyShuffle Empty).length + (anyShuffle (Fin 4 ⊕ Fin 4)).length + 56 := ⟨_, rfl⟩
  refine ⟨E * 4, fun K t hK ht => ?_⟩
  have power {a} (h : a ≤ E) : t ^ a ≤ t ^ E := Nat.pow_le_pow_right (by omega) h
  have const {a} (h : a ≤ E) : a ≤ t ^ E := (Nat.lt_pow_self ht).le.trans (power h)
  have hn : mixingTime * t ≤ t ^ E := (Nat.mul_le_mul_right t (Nat.lt_pow_self ht).le).trans (power (a := _ + 1) (by omega))
  have hm : t ^ cutsExponent ≤ t ^ E := power (by omega)
  have htu : t ≤ t ^ E := by simpa using power (a := 1) (by omega)
  have leaf : (anyShuffle Empty).length ≤ t ^ E := const (by omega)
  have gadget : (anyShuffle (Fin 4 ⊕ Fin 4)).length ≤ t ^ E := const (by omega)
  have large : 56 ≤ t ^ E := const (by omega)
  rw [pow_mul]
  generalize t ^ E = u at hn hm htu leaf gadget large
  refine ⟨(length_repeated _ _).trans_le ((Nat.mul_le_mul hn leaf).trans ?_), fun d => length_node.trans_le ?_⟩
  · exact (pow_two u).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have pos := tree_length_pos K (t := t) (by omega) d
  have hx : 1 ≤ min K (2 ^ (8 * 2 ^ d)) := le_min hK Nat.one_le_two_pow
  have hN : dimension K t d ≤ 17 * (u * min K (2 ^ (8 * 2 ^ d))) := by
    rcases min_choice K (2 ^ (8 * 2 ^ d)) with h | h <;> rw [h] at hx ⊢
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith [Nat.mul_le_mul (addresses_le d) hm, Nat.mul_le_mul hx htu])
  generalize min K (2 ^ (8 * 2 ^ d)) = x at hx hN
  have hux : u ≤ u * x := Nat.le_mul_of_pos_right u hx
  have one : 1 ≤ u ^ 3 * x := Nat.mul_pos (Nat.pow_pos (by omega)) hx
  have runs : calls (mixingTime * t) (t ^ cutsExponent) (dimension K t d) ≤ u * (18 * (u * x)) * (2 * u) + 2 * (u ^ 3 * x) :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hm (by omega)) (by omega)) (by omega)
  generalize (tree K t d).length = ℓ at pos
  calc _ ≤ (u * (18 * (u * x)) * (2 * u) + 2 * (u ^ 3 * x)) * ℓ + u * u * (18 * (u * x)) * ℓ :=
        Nat.add_le_add (Nat.mul_le_mul_right _ runs)
          ((Nat.mul_le_mul (Nat.mul_le_mul hm hn) (by omega)).trans (Nat.le_mul_of_pos_right _ pos))
    _ = u ^ 3 * 56 * x * ℓ := by ring
    _ ≤ u ^ 3 * u * x * ℓ := by gcongr

end Decks

theorem tree_keepsAddress (K t : ℕ) : ∀ d, KeepsAddress (tree K t d)
  | 0 => fun g hg h => by
    obtain ⟨a, -⟩ := Sum.isLeft_iff.1 h
    exact Empty.elim a
  | _ + 1 => node_keepsAddress

/-- **Lemma 8.10.** Only the last `j` levels cost a factor of the dimension each. -/
theorem tree_length : ∃ C : ℕ, ∀ t i j : ℕ, 2 ≤ t →
    (tree (2 ^ 2 ^ i) t (i + j)).length ≤ t ^ (C * (i + j + 1)) * (2 ^ 2 ^ i) ^ (j + C) := by
  obtain ⟨C, hC⟩ := tree_length_step
  refine ⟨C + 8, fun t i j ht => ?_⟩
  obtain ⟨leaf, step⟩ := hC (2 ^ 2 ^ i) t Nat.one_le_two_pow ht
  have low (d : ℕ) : (tree (2 ^ 2 ^ i) t d).length ≤ (t ^ C) ^ (d + 1) * 2 ^ (8 * 2 ^ d) := by
    induction d with
    | zero => exact leaf.trans (by rw [pow_one]; exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    | succ d ih =>
      refine (step d).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (min_le_right _ _)) ih).trans_eq ?_)
      rw [show 8 * 2 ^ (d + 1) = 8 * 2 ^ d + 8 * 2 ^ d by omega, pow_add 2, pow_succ _ (d + 1)]
      ac_rfl
  have high : (tree (2 ^ 2 ^ i) t (i + j)).length ≤ (t ^ C) ^ (i + j + 1) * (2 ^ 2 ^ i) ^ (j + 8) := by
    induction j with
    | zero => exact (low i).trans_eq (by rw [mul_comm 8, pow_mul])
    | succ j ih =>
      refine (step (i + j)).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (min_le_left _ _)) ih).trans_eq ?_)
      rw [Nat.mul_mul_mul_comm, ← pow_succ', ← pow_succ', add_assoc i j, add_right_comm j 8]
  rw [← pow_mul] at high
  exact high.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
    (Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)))

/-- The tree `Ω_d[K, t]` is not degenerate, and `S` bounds its parameters and its length. -/
structure Fits (S K t d : ℕ) : Prop where
  one_le : 1 ≤ K
  two_le : 2 ≤ t
  dimension_le : K ≤ S
  precision_le : t ≤ S
  length_le : (tree K t d).length ≤ S

variable {S S' K t d d' : ℕ}

theorem Fits.two_le_size (h : Fits S K t d) : 2 ≤ S := h.two_le.trans h.precision_le

theorem Fits.four_pow_le (h : Fits S K t d) : 4 ^ d ≤ S :=
  (four_pow_le_length K (one_le_two.trans h.two_le) d).trans h.length_le

theorem Fits.mono (h : Fits S K t d) (hS : S ≤ S') (hd : d' ≤ d) : Fits S' K t d' :=
  have grows : Monotone fun d => (tree K t d).length := monotone_nat_of_le_succ fun d =>
    (Nat.le_mul_of_pos_left _ (by omega)).trans (four_mul_length_le K (one_le_two.trans h.two_le) d)
  ⟨h.one_le, h.two_le, h.dimension_le.trans hS, h.precision_le.trans hS, (grows hd).trans (h.length_le.trans hS)⟩

end SpnFromLpn
