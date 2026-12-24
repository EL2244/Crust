import SumOfPermutations.Norms
import Shared.LinearAlgebra.Logb

/-!
# Permutations as perfect matchings (Section 8)

Outputs are *vertices*, pairs of outputs are *edges*, and the sum of a pair is the *color* of its edge. Two permutations
are a perfect matching of a complete bipartite graph, and one permutation is a perfect matching of a complete graph.

Unlike the paper, we let each edge of a matching carry an orientation. For one permutation it tells `P(0‖x)` from
`P(1‖x)`, and for two it is a spare random bit.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators

/-- A complete bipartite or complete graph in which every color is a perfect matching. -/
structure Graph : Type 1 where
  /-- The vertices. -/
  V : Type
  /-- The colors. -/
  Z : Type
  /-- The inputs. -/
  X : Type
  /-- The values of the random function. In the complete case they include `0`, which is not a color. -/
  Y : Type
  [fintypeV : Fintype V] [fintypeZ : Fintype Z] [fintypeX : Fintype X] [fintypeY : Fintype Y]
  [inhabitedV : Inhabited V] [inhabitedZ : Inhabited Z] [inhabitedX : Inhabited X]
  /-- The other end of the edge of color `z` at `v`, which the paper writes `v^z`. -/
  mate : V → Z → V
  mate_mate : ∀ v z, mate (mate v z) z = v
  mate_injective : ∀ v, Function.Injective (mate v)
  card_V : Fintype.card V = 2 * Fintype.card X
  /-- The ratio `N / L`, which is 1 in the bipartite case and 2 in the complete case. -/
  t : ℕ
  kind : (t = 1 ∧ ∃ side : V → Bool, ∀ u v, (∃ z, mate v z = u) ↔ side u ≠ side v) ∨
    (t = 2 ∧ ∀ u v, (∃ z, mate v z = u) ↔ u ≠ v)
  /-- The action of a random group element. It preserves colors, and takes a vertex to each edge with probability `1 / L`. -/
  symmetry : Law (V → V)
  symmetry_mate : ∀ γ ∈ symmetry.support, ∀ v z, γ (mate v z) = mate (γ v) z
  symmetry_edge : ∀ v u z, (symmetry.pr fun γ => γ v = u ∨ γ v = mate u z) = 1 / Fintype.card X
  value : Z → Y
  /-- The color of a value. A value that is not a color gets an arbitrary one. -/
  color : Y → Z
  color_value : ∀ z, color (value z) = z
  card_Y : Fintype.card Y = t * Fintype.card X

namespace Graph
attribute [instance] fintypeV fintypeZ fintypeX fintypeY inhabitedV inhabitedZ inhabitedX
attribute [simp] mate_mate color_value
variable (Γ : Graph)

instance : DecidableEq Γ.V := Classical.decEq _
instance : DecidableEq Γ.Z := Classical.decEq _
instance : DecidableEq Γ.X := Classical.decEq _
instance : DecidableEq Γ.Y := Classical.decEq _
instance : Nonempty Γ.Y := ⟨Γ.value default⟩

/-- The number of inputs. -/
def L : ℝ := Fintype.card Γ.X
/-- The number of colors, which is the degree. -/
def d : ℝ := Fintype.card Γ.Z
/-- The order of the group. -/
def N : ℝ := Γ.t * Γ.L
def n : ℝ := Real.logb 2 Γ.N

/-- The edge of color `z` at `v`, as the set of its two ends. -/
def edge (v : Γ.V) (z : Γ.Z) : Finset Γ.V := {v, Γ.mate v z}

theorem L_pos : 0 < Γ.L := Nat.cast_pos.2 Fintype.card_pos
theorem d_pos : 0 < Γ.d := Nat.cast_pos.2 Fintype.card_pos
theorem t_cases : Γ.t = 1 ∨ Γ.t = 2 := Γ.kind.imp And.left And.left

theorem sum_V (f : Γ.V → ℝ) : ∑ v, f v = 2 * Γ.L * 𝔼 v, f v := by
  rw [← Fintype.card_mul_expect, card_V, Nat.cast_mul]; rfl

theorem sum_Z (φ : Γ.Z → ℝ) : ∑ z, φ z = Γ.d * 𝔼 z, φ z := (Fintype.card_mul_expect φ).symm

theorem mate_involutive (z : Γ.Z) : Function.Involutive (Γ.mate · z) := (Γ.mate_mate · z)

theorem expect_mate (z : Γ.Z) (f : Γ.V → ℝ) : 𝔼 v, f (Γ.mate v z) = 𝔼 v, f v :=
  Fintype.expect_bijective _ (Γ.mate_involutive z).bijective _ _ fun _ => rfl

theorem mate_ne (v : Γ.V) (z : Γ.Z) : Γ.mate v z ≠ v := fun h => by
  obtain ⟨-, side, adjacent⟩ | ⟨-, adjacent⟩ := Γ.kind <;> exact (adjacent v v).1 ⟨z, h⟩ rfl

variable {Γ} in
@[simp] theorem mem_edge {u v : Γ.V} {z : Γ.Z} : u ∈ Γ.edge v z ↔ u = v ∨ u = Γ.mate v z := by simp [edge]

variable {Γ} in
theorem mem_edge_comm {u v : Γ.V} {z : Γ.Z} : u ∈ Γ.edge v z ↔ v ∈ Γ.edge u z := by
  simp only [mem_edge]
  constructor <;> rintro (rfl | rfl) <;> simp

theorem card_edge (v : Γ.V) (z : Γ.Z) : (Γ.edge v z).card = 2 := card_pair (Γ.mate_ne v z).symm

@[simp] theorem edge_mate (v : Γ.V) (z : Γ.Z) : Γ.edge (Γ.mate v z) z = Γ.edge v z := by
  ext u; simp [or_comm]

/-- A vertex has `t` neighbors on every edge that does not contain it. -/
theorem card_neighbors (v u : Γ.V) (z : Γ.Z) :
    (univ.filter fun z' => Γ.mate v z' ∈ Γ.edge u z).card = if v ∈ Γ.edge u z then 1 else Γ.t := by
  have one (y : Γ.V) : (univ.filter fun z' => Γ.mate v z' = y).card = if ∃ z', Γ.mate v z' = y then 1 else 0 := by
    split_ifs with h
    · obtain ⟨z', rfl⟩ := h
      simp [(Γ.mate_injective v).eq_iff, filter_eq']
    · simpa using h
  have apart := Γ.mate_ne u z
  simp only [mem_edge]
  rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun _ _ h h' => apart (h'.symm.trans h)), one, one]
  obtain ⟨t, side, adjacent⟩ | ⟨t, adjacent⟩ := Γ.kind
  · have opposite := (adjacent (Γ.mate u z) u).1 ⟨z, rfl⟩
    simp only [adjacent, t, ite_self]
    revert opposite
    cases side u <;> cases side v <;> cases side (Γ.mate u z) <;> simp
  · simp only [adjacent, t]
    clear one adjacent
    grind

theorem d_eq : Γ.d = Γ.t * (Γ.L - 1) + 1 := by
  -- Count in two ways the pairs of a neighbor of one vertex and an end of the edge of one color at that neighbor.
  have ends (y : Γ.V) : (∑ u, if y ∈ Γ.edge u default then 1 else 0 : ℝ) = 2 := by
    simp only [mem_edge_comm (u := y), sum_boole, filter_mem_eq_inter, univ_inter, card_edge, Nat.cast_ofNat]
  have row (u : Γ.V) : (∑ z, if Γ.mate default z ∈ Γ.edge u default then 1 else 0 : ℝ) =
      Γ.t + (1 - Γ.t) * if default ∈ Γ.edge u default then 1 else 0 := by
    rw [sum_boole, card_neighbors]
    split_ifs <;> simp
  have count := sum_congr (s₁ := univ) rfl fun u _ => row u
  rw [sum_comm] at count
  simp only [sum_add_distrib, ← mul_sum, ends, sum_const, card_univ, card_V, nsmul_eq_mul] at count
  push_cast at count
  rw [d, L]
  linarith

theorem L_le_d : Γ.L ≤ Γ.d := by
  have : 1 ≤ Γ.L := Nat.one_le_cast.2 Fintype.card_pos
  rcases Γ.t_cases with t | t <;> rw [d_eq, t] <;> push_cast <;> linarith

theorem d_le_N : Γ.d ≤ Γ.N := by
  rcases Γ.t_cases with t | t <;> rw [d_eq, N, t] <;> push_cast <;> linarith

theorem N_le : Γ.N ≤ 2 * Γ.L := by
  rcases Γ.t_cases with t | t <;> rw [N, t] <;> push_cast <;> linarith [Γ.L_pos]

/-- The convolution `f * g`, a function of the color. -/
def conv (f g : Γ.V → ℝ) (z : Γ.Z) : ℝ := 𝔼 v, f v * g (Γ.mate v z)

/-- The operator `A_φ`. -/
def A (φ : Γ.Z → ℝ) (f : Γ.V → ℝ) (v : Γ.V) : ℝ := 𝔼 z, φ z * f (Γ.mate v z)

end Graph

/-! ## Queries and answers -/

/-- A primitive query. -/
inductive Ask (Γ : Graph)
  | forward (x : Γ.X)
  | inverse (y : Γ.V)

/-- An input with its oriented edge. This is both the answer to a primitive query and a line of the simulator's table. -/
@[ext] structure Entry (Γ : Graph) where
  input : Γ.X
  vertex : Γ.V
  color : Γ.Z

/-- A construction query or a primitive query. -/
abbrev Query (Γ : Graph) : Type := Γ.X ⊕ Ask Γ
abbrev Answer (Γ : Graph) : Type := Γ.Y ⊕ Entry Γ

variable {Γ : Graph}

namespace Entry

def equiv (Γ : Graph) : Γ.X × Γ.V × Γ.Z ≃ Entry Γ :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun e => (e.input, e.vertex, e.color), fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Entry Γ) := Fintype.ofEquiv _ (equiv Γ)
instance : DecidableEq (Entry Γ) := Classical.decEq _
instance : Inhabited (Entry Γ) := ⟨default, default, default⟩

theorem sum_eq (f : Entry Γ → ℝ) : ∑ e, f e = ∑ x, ∑ v, ∑ z, f ⟨x, v, z⟩ := by
  rw [← (equiv Γ).sum_comp]
  simp only [Fintype.sum_prod_type]; rfl

abbrev edge (e : Entry Γ) : Finset Γ.V := Γ.edge e.vertex e.color

def Answers (e : Entry Γ) : Ask Γ → Prop
  | .forward x => e.input = x
  | .inverse y => y ∈ e.edge

instance (e : Entry Γ) (a : Ask Γ) : Decidable (e.Answers a) := Classical.propDecidable _

@[simp] theorem answers_forward {e : Entry Γ} {x : Γ.X} : e.Answers (.forward x) ↔ e.input = x := Iff.rfl
@[simp] theorem answers_inverse {e : Entry Γ} {y : Γ.V} : e.Answers (.inverse y) ↔ y ∈ e.edge := Iff.rfl

end Entry

/-- The ideal primitive: disjoint oriented edges, one for each input. They cover all the vertices. -/
@[ext] structure Matching (Γ : Graph) where
  vertex : Γ.X → Γ.V
  color : Γ.X → Γ.Z
  disjoint : ∀ x x' y, y ∈ Γ.edge (vertex x) (color x) → y ∈ Γ.edge (vertex x') (color x') → x = x'

namespace Matching

instance : Finite (Matching Γ) :=
  Finite.of_injective (fun π : Matching Γ => (π.vertex, π.color)) fun _ _ h =>
    Matching.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : Nonempty (Matching Γ) := by
  -- Take the edges of one color, and orient each from its smaller end.
  let rank := Fintype.equivFin Γ.V
  let low (v : Γ.V) : Prop := rank v < rank (Γ.mate v default)
  have flip (v : Γ.V) : low (Γ.mate v default) ↔ ¬low v := by
    have := rank.injective.ne (Γ.mate_ne v default)
    simp only [low, Γ.mate_mate]
    omega
  have half : (univ.filter low).card = (univ.filter fun v => ¬low v).card :=
    card_nbij' (Γ.mate · default) (Γ.mate · default) (fun v => by simp [flip]) (fun v => by simp [flip])
      (fun v _ => Γ.mate_mate v _) fun v _ => Γ.mate_mate v _
  have total := (card_filter_add_card_filter_not (s := univ) low).trans Γ.card_V
  have e : Γ.X ≃ {v // low v} := Fintype.equivOfCardEq
    ((by omega : _ = (univ.filter low).card).trans (Fintype.card_subtype low).symm)
  have apart (x x' : Γ.X) : (e x).1 ≠ Γ.mate (e x') default := fun h => (flip _).1 (h ▸ (e x).2) (e x').2
  refine ⟨fun x => e x, fun _ => default, fun x x' y h h' => e.injective (Subtype.ext ?_)⟩
  obtain rfl | rfl := Graph.mem_edge.1 h <;> obtain same | same := Graph.mem_edge.1 h'
  · exact same
  · exact absurd same (apart x x')
  · exact absurd same.symm (apart x' x)
  · simpa using congrArg (Γ.mate · default) same

abbrev entry (π : Matching Γ) (x : Γ.X) : Entry Γ := ⟨x, π.vertex x, π.color x⟩

theorem exists_answers (π : Matching Γ) (a : Ask Γ) : ∃ x, (π.entry x).Answers a := by
  obtain x | y := a
  · exact ⟨x, rfl⟩
  have cover : (univ.biUnion fun x => Γ.edge (π.vertex x) (π.color x)) = univ := eq_univ_of_card _ (by
    rw [card_biUnion fun x _ x' _ ne => disjoint_left.2 fun y h h' => ne (π.disjoint x x' y h h')]
    simp [Γ.card_edge, Γ.card_V, mul_comm])
  obtain ⟨x, -, h⟩ := mem_biUnion.1 (cover ▸ mem_univ y)
  exact ⟨x, h⟩

/-- The answer of the real world to a primitive query. -/
def answer (π : Matching Γ) (a : Ask Γ) : Entry Γ := π.entry (π.exists_answers a).choose

theorem answer_eq_iff {π : Matching Γ} {a : Ask Γ} {e : Entry Γ} : π.answer a = e ↔ e.Answers a ∧ π.entry e.input = e := by
  have spec := (π.exists_answers a).choose_spec
  refine ⟨fun h => h ▸ ⟨spec, rfl⟩, fun ⟨answers, same⟩ => ?_⟩
  rw [← same] at answers ⊢
  refine congrArg π.entry ?_
  obtain x | y := a
  · exact spec.trans answers.symm
  · exact π.disjoint _ _ y spec answers

/-- The answer of the real world to a query of either kind. -/
def reply (π : Matching Γ) : Query Γ → Answer Γ := Sum.map (fun x => Γ.value (π.color x)) π.answer

end Matching

/-! ## The parameters of Theorem 8.1 -/

/-- A number `q` of queries, and a bound `μ` on how often a color is seen. -/
structure Params (Γ : Graph) where
  q : ℕ
  μ : ℕ
  n_ge : 32 ≤ Γ.n
  q_pos : 1 ≤ q
  q_le : q ≤ Γ.L / 128
  μ_ge : 2 ≤ μ
  μ_le : μ ≤ Γ.n

theorem Graph.two_pow_le_N (h : 32 ≤ Γ.n) : 2 ^ 32 ≤ Γ.N :=
  (Real.le_logb_iff_pow_le one_lt_two (Γ.d_pos.trans_le Γ.d_le_N)).1 (by exact_mod_cast h)

theorem Graph.L_ge (h : 32 ≤ Γ.n) : 2 ^ 31 ≤ Γ.L := by linarith [Γ.two_pow_le_N h, Γ.N_le]

theorem Graph.n_le (h : 32 ≤ Γ.n) : Γ.n ≤ Γ.L / 2 ^ 26 := by
  have large := Γ.two_pow_le_N h
  have ratio : 1 ≤ Γ.N / 2 ^ 32 := by linarith
  have small := Real.logb_two_le_two_mul_log ratio
  rw [Real.logb_div (by linarith) (by norm_num), Real.logb_two_two_pow, ← n] at small
  push_cast at small
  linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le ratio), Γ.N_le]

namespace Params
variable (P : Params Γ)

def σ : ℝ := P.q / Γ.L
def δ : ℝ := 16 * P.μ / Γ.L

theorem σ_pos : 0 < P.σ := div_pos (Nat.cast_pos.2 P.q_pos) Γ.L_pos

theorem σ_le : P.σ ≤ 1 / 128 := (div_le_iff₀ Γ.L_pos).2 (by linarith [P.q_le])

theorem δ_ge : 32 / Γ.L ≤ P.δ := by
  have : (2 : ℝ) ≤ P.μ := by exact_mod_cast P.μ_ge
  exact div_le_div_of_nonneg_right (by linarith) Γ.L_pos.le

theorem δ_pos : 0 < P.δ := (div_pos (by norm_num) Γ.L_pos).trans_le P.δ_ge

theorem δ_le : P.δ ≤ 1 / 2 ^ 22 := (div_le_iff₀ Γ.L_pos).2 (by linarith [P.μ_le, Γ.n_le P.n_ge])

end Params

end SumOfPermutations
