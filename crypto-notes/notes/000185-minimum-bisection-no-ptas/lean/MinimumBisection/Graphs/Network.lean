import MinimumBisection.Graphs.Cliques
import MinimumBisection.Graphs.Cost

/-!
# The graph of a system of equations (Section 8)

Both reductions use the same weighted graph, with different parameters. A variable has weight `B`, and each anchor weighs
as much as all the variables together. Every equation has its gadget. For Minimum Bisection there is an isolated vertex for
each auxiliary one. For Sparsest Cut there is none, but every variable is joined to each anchor by `D` new edges.
-/

noncomputable section

namespace MinimumBisection

open Complexity Finset

variable {U J : Type} (eqn : J → Σ n, Equation n U)

/-- The auxiliary vertices of all the gadgets. -/
abbrev Aux : Type := Σ j, {i // i ∈ violatingCounts (eqn j).1 (eqn j).2.rhs}

/-- The nodes, which are of four kinds. -/
abbrev Node : Type := U ⊕ ZMod 2 ⊕ Aux eqn ⊕ Aux eqn

namespace Node
variable {eqn}
@[match_pattern] abbrev var (u : U) : Node eqn := .inl u
@[match_pattern] abbrev anchor (b : ZMod 2) : Node eqn := .inr (.inl b)
@[match_pattern] abbrev aux (x : Aux eqn) : Node eqn := .inr (.inr (.inl x))
@[match_pattern] abbrev isolated (x : Aux eqn) : Node eqn := .inr (.inr (.inr x))
end Node

open Node

variable [Fintype U] [DecidableEq U]

/-- The weighted graph. The isolated vertices are present if `s = 1` and absent if `s = 0`. -/
def network (B D s : ℕ) : WeightedGraph (Node eqn) where
  weight
    | var _ => B
    | anchor _ => Fintype.card U * B
    | aux _ => 1
    | isolated _ => s
  edges
    | aux x, var u => #{i | (eqn x.1).2.var i = u}
    | aux x, anchor b => if b = 0 then x.2.1 else (eqn x.1).1 - x.2.1
    | var _, anchor _ => D
    | _, _ => 0

/-- The tables of weights and of multiplicities, put together from their blocks. -/
private theorem ptime_tables {I : Type} {e : I → Tree} {U X : I → Type} [∀ a, Coded (U a)] [∀ a, Fintype (U a)]
    [∀ a, Coded (X a)] [∀ a, Fintype (X a)] {B D : I → ℕ} {p : ∀ a, X a → U a → ℕ} {q : ∀ a, X a → ZMod 2 → ℕ}
    (hU : Listed e U) (hX : Listed e X) (hB : PTime e B) (hD : PTime e D) (s : ℕ) (hp : PTime e p) (hq : PTime e q) :
    (PTime e fun a (c : U a ⊕ ZMod 2 ⊕ X a ⊕ X a) =>
      c.elim (fun _ => B a) (Sum.elim (fun _ => Fintype.card (U a) * B a) (Sum.elim (fun _ => 1) fun _ => s))) ∧
    PTime e fun a (c d : U a ⊕ ZMod 2 ⊕ X a ⊕ X a) =>
      c.elim (fun _ => d.elim (fun _ => 0) (Sum.elim (fun _ => D a) fun _ => 0))
        (Sum.elim (fun _ => 0) (Sum.elim (fun x => d.elim (p a x) (Sum.elim (q a x) fun _ => 0)) fun _ => 0)) :=
  ⟨by ptime, by ptime⟩

theorem ptime_network {I : Type} {e : I → Tree} {U J : I → Type} [∀ a, Coded (U a)] [∀ a, Fintype (U a)]
    [∀ a, DecidableEq (U a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)] {eqn : ∀ a, J a → Σ n, Equation n (U a)} {B D : I → ℕ}
    (hU : Listed e U) (h : PTime e eqn) (hB : PTime e B) (hD : PTime e D) (s : ℕ) :
    PTime e fun a => (network (eqn a) (B a) (D a) s).toGraph := by
  have hJ := h.listed
  have auxs : Listed e fun a => Aux (eqn a) := by polytime
  have toVariables : PTime e fun a (x : Aux (eqn a)) u => #{i | (eqn a x.1).2.var i = u} := by polytime
  have toAnchors : PTime e fun a (x : Aux (eqn a)) (b : ZMod 2) => if b = 0 then x.2.1 else (eqn a x.1).1 - x.2.1 := by
    ptime
  obtain ⟨weight, edges⟩ := ptime_tables hU auxs hB hD s toVariables toAnchors
  refine WeightedGraph.ptime_toGraph (weight.congr fun a => funext ?_) (edges.congr fun a => funext₂ ?_)
  · rintro (u | b | x | x) <;> rfl
  · rintro (u | b | x | x) (v | c | y | y) <;> rfl

variable {eqn} {B D s k : ℕ}

theorem network_fits [Nonempty U] (short : ∀ j, (eqn j).1 ≤ B) (few : D ≤ B) : (network eqn B D s).Fits := by
  have anchors : B ≤ Fintype.card U * B := Nat.le_mul_of_pos_left B Fintype.card_pos
  constructor
  · rintro (u | b | x | x) (v | c | y | y) <;> try exact Nat.zero_le _
    · exact few.trans ((Nat.le_mul_self B).trans (Nat.mul_le_mul_left B anchors))
    · show #{i | (eqn x.1).2.var i = v} ≤ 1 * B
      exact (card_le_univ _).trans (by simpa using short x.1)
    · have := le_of_mem_violatingCounts x.2.2
      have := short x.1
      simp only [network]
      split_ifs <;> omega
  · rintro (u | b | x | x) (v | c | y | y) <;> first | exact .inl rfl | exact .inr rfl

/-- Only the variables and the anchors are cliques that could be split. -/
theorem le_weight [Nonempty U] (light : s ≤ 1) : ∀ c, 2 ≤ (network eqn B D s).weight c → B ≤ (network eqn B D s).weight c
  | var _, _ => le_rfl
  | anchor _, _ => Nat.le_mul_of_pos_left B Fintype.card_pos
  | aux _, h => absurd h (Nat.lt_irrefl 1)
  | isolated _, h => absurd (h.trans light) (Nat.lt_irrefl 1)

variable [Fintype J] (side : Node eqn → ZMod 2)

omit [Fintype U] [DecidableEq U] in
theorem card_aux_le (short : ∀ j, (eqn j).1 ≤ k) : Fintype.card (Aux eqn) ≤ Fintype.card J * (k / 2 + 1) := by
  rw [Fintype.card_sigma]
  refine sum_le_card_nsmul univ _ (k / 2 + 1) fun j _ => ?_
  have := short j
  exact (Fintype.card_coe _).trans_le ((card_violatingCounts_le ..).trans (by omega))

theorem sum_weight :
    ∑ c, (network eqn B D s).weight c = 3 * (Fintype.card U * B) + Fintype.card (Aux eqn) * (1 + s) := by
  simp [Fintype.sum_sum_type, network, -Fintype.card_sigma]
  ring

theorem size_network (b : ZMod 2) : (network eqn B D s).size side b =
    #{u | side (var u) = b} * B + (if side (anchor 0) = b then Fintype.card U * B else 0) +
      (if side (anchor 1) = b then Fintype.card U * B else 0) + #{x | side (aux x) = b} +
      #{x | side (isolated x) = b} * s := by
  simp only [WeightedGraph.size, Fintype.sum_sum_type, F2.sum_univ, network]
  simp only [← sum_filter, sum_const, smul_eq_mul]
  ring

/-- The number of cut edges at an auxiliary vertex. -/
def auxCut (x : Aux eqn) : ℕ := #{i | side (aux x) ≠ side (var ((eqn x.1).2.var i))} +
  ((if side (aux x) ≠ side (anchor 0) then x.2.1 else 0) + if side (aux x) ≠ side (anchor 1) then (eqn x.1).1 - x.2.1 else 0)

/-- A cut consists of new edges and of edges at auxiliary vertices. -/
theorem cut_network : (network eqn B D s).cut side =
    (∑ u, ∑ b, if side (var u) ≠ side (anchor b) then D else 0) + ∑ x, auxCut side x := by
  have toVariables (x : Aux eqn) : (∑ u, if side (aux x) ≠ side (var u) then #{i | (eqn x.1).2.var i = u} else 0) =
      #{i | side (aux x) ≠ side (var ((eqn x.1).2.var i))} := by
    rw [card_filter, ← sum_fiberwise' univ (eqn x.1).2.var fun u => if side (aux x) ≠ side (var u) then 1 else 0]
    exact sum_congr rfl fun u _ => by split_ifs <;> simp
  simp only [WeightedGraph.cut, Fintype.sum_sum_type, network, ite_self, sum_const_zero, add_zero, zero_add, toVariables]
  simp only [auxCut, F2.sum_univ, ite_true, one_ne_zero, ite_false]

/-! ## Anchors on different sides -/

/-- Each anchor is on the side that bears its name. -/
def Anchored : Prop := side (anchor 0) = 0 ∧ side (anchor 1) = 1

variable {side}

omit [Fintype U] [DecidableEq U] [Fintype J] in
theorem Anchored.auxCut_eq (h : Anchored side) (x : Aux eqn) : auxCut side x =
    if side (aux x) = 0 then ones (fun u => side (var u)) (eqn x.1).2 + ((eqn x.1).1 - x.2.1)
    else (eqn x.1).1 - ones (fun u => side (var u)) (eqn x.1).2 + x.2.1 := by
  have total := (card_zeros_add_card_ones fun i => side (var ((eqn x.1).2.var i))).trans (Fintype.card_fin _)
  have bits : ∀ b : ZMod 2, (0 ≠ b ↔ b = 1) ∧ (1 ≠ b ↔ b = 0) := by decide
  rcases F2.eq_zero_or_one (side (aux x)) with hx | hx <;>
    simp only [auxCut, ones, hx, h.1, h.2, bits, ite_true, one_ne_zero, zero_ne_one, ite_false] <;> omega

/-- Exactly half of the new edges are cut. -/
theorem Anchored.cut_eq (h : Anchored side) : (network eqn B D s).cut side = Fintype.card U * D + ∑ x, auxCut side x := by
  have half (u : U) : (∑ b, if side (var u) ≠ side (anchor b) then D else 0) = D := by
    rcases F2.eq_zero_or_one (side (var u)) with hu | hu <;> simp [F2.sum_univ, h.1, h.2, hu]
  rw [cut_network, sum_congr rfl fun u _ => half u, sum_const, card_univ, smul_eq_mul]

omit [Fintype U] [DecidableEq U] in
theorem totalCost_eq_sum_aux (A : U → ZMod 2) : totalCost eqn A =
    ∑ x : Aux eqn, min (ones A (eqn x.1).2 + ((eqn x.1).1 - x.2.1)) ((eqn x.1).1 - ones A (eqn x.1).2 + x.2.1) := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun j _ => (sum_coe_sort ..).symm

/-- Every cut pays at least the cost of the gadgets. -/
theorem Anchored.le_cut (h : Anchored side) :
    Fintype.card U * D + totalCost eqn (fun u => side (var u)) ≤ (network eqn B D s).cut side := by
  rw [h.cut_eq, totalCost_eq_sum_aux]
  exact Nat.add_le_add_left (sum_le_sum fun x _ => by rw [h.auxCut_eq]; split_ifs <;> omega) _

theorem Anchored.size_eq (h : Anchored side) (b : ZMod 2) : (network eqn B D s).size side b =
    #{u | side (var u) = b} * B + Fintype.card U * B + #{x | side (aux x) = b} + #{x | side (isolated x) = b} * s := by
  rw [size_network, h.1, h.2]
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp

/-- The side on which an auxiliary vertex cuts fewer edges. -/
def betterSide (A : U → ZMod 2) (x : Aux eqn) : ZMod 2 := if ones A (eqn x.1).2 ≤ x.2.1 then 0 else 1

variable (eqn) in
/-- The cut that an assignment gives. Each isolated vertex lies opposite its auxiliary vertex. -/
def place (A : U → ZMod 2) : Node eqn → ZMod 2
  | var u => A u
  | anchor b => b
  | aux x => betterSide A x
  | isolated x => betterSide A x + 1

omit [Fintype U] [DecidableEq U] [Fintype J] in
theorem place_anchored (A : U → ZMod 2) : Anchored (place eqn A) := ⟨rfl, rfl⟩

/-- That cut pays exactly the cost of the gadgets. -/
theorem cut_place (A : U → ZMod 2) : (network eqn B D s).cut (place eqn A) = Fintype.card U * D + totalCost eqn A := by
  rw [(place_anchored A).cut_eq, totalCost_eq_sum_aux]
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  have := le_of_mem_violatingCounts x.2.2
  have := ones_le A (eqn x.1).2
  rw [(place_anchored A).auxCut_eq]
  change (if betterSide A x = 0 then ones A _ + _ else _ - ones A _ + _) = _
  by_cases h : ones A (eqn x.1).2 ≤ x.2.1 <;> simp only [betterSide, h, ite_true, ite_false, one_ne_zero] <;> omega

/-! ## Anchors on the same side -/

/-- A variable on the other side has all its new edges cut, and an auxiliary vertex there has its edges to the anchors cut. -/
theorem le_cut_of_same_side (positive : ∀ j, 1 ≤ (eqn j).1) (h0 : side (anchor 0) = 0) (h1 : side (anchor 1) = 0) :
    #{u | side (var u) = 1} * (2 * D) + #{x | side (aux x) = 1} ≤ (network eqn B D s).cut side := by
  rw [cut_network, card_filter, card_filter, sum_mul]
  refine Nat.add_le_add (sum_le_sum fun u _ => ?_) (sum_le_sum fun x _ => ?_)
  · by_cases hu : side (var u) = 1 <;> simp [F2.sum_univ, h0, h1, hu, two_mul]
  · split_ifs with hx
    · have := positive x.1
      simp only [auxCut, hx, h0, h1, ne_eq, one_ne_zero, not_false_eq_true, ite_true]
      omega
    · exact Nat.zero_le _

end MinimumBisection
