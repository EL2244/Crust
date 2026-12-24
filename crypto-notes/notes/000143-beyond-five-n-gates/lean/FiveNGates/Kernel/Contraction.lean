import FiveNGates.Kernel.Bottleneck
import Shared.Algebra.Graphs.Multigraph

/-!
# The kernel: the cubic graph of a circuit (Section 6.1)

When an input is snipped off, the inner vertex that it hung from becomes a point on an edge. We move the input and that
point to one end of the edge, their *home*, by contracting two wires: the input's own, and the *exit* from the inner
vertex. The other wires are the edges of the kernel. A loop at each remaining leaf makes it cubic.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

/-- Taking two elements out of a sum for each `x ∈ s`. -/
theorem sum_eq_sum_rest_add {ι α : Type} [Fintype α] {s : Finset ι} {a b : ι → α} {Rest : α → Prop}
    [Fintype {v // Rest v}] (rest : ∀ v, Rest v ↔ ∀ x ∈ s, a x ≠ v ∧ b x ≠ v)
    (ha : Set.InjOn a s) (hb : Set.InjOn b s) (ne : ∀ x ∈ s, ∀ y ∈ s, a x ≠ b y) (φ : α → ℝ) :
    ∑ v, φ v = ∑ v : {v // Rest v}, φ v + ∑ x ∈ s, (φ (a x) + φ (b x)) := by
  rw [sum_add_distrib, ← sum_image ha, ← sum_image hb, ← sum_union (by simpa [disjoint_iff_ne] using ne),
    ← sum_subtype (s.image a ∪ s.image b)ᶜ (fun v => by simp [rest, forall_and]), sum_compl_add_sum]

namespace Snipping

variable {n : ℕ} {D : Drawing n} (K : Snipping D) {x : Fin n}

/-- A snipped input hangs from the vertex. -/
def IsInner (v : D.Vertex) : Prop := ∃ x ∈ K.inputs, D.head (.input x) = v

theorem exists_first_exit (x : Fin n) : ∃ w, x ∈ K.inputs → D.tail w = D.head (.input x) ∧ ¬K.IsInner (D.head w) ∧
    ∀ w', D.tail w' = D.head (.input x) → ¬K.IsInner (D.head w') → D.time w ≤ D.time w' := by
  by_cases hx : x ∈ K.inputs
  · obtain ⟨w, hw, first⟩ := exists_min_image {w | D.tail w = D.head (.input x) ∧ ¬K.IsInner (D.head w)} D.time
      (by simpa [Finset.Nonempty, IsInner] using K.exists_exit x hx)
    simp only [mem_filter, mem_univ, true_and, and_imp] at hw first
    exact ⟨w, fun _ => ⟨hw.1, hw.2, first⟩⟩
  · exact ⟨.input x, fun h => (hx h).elim⟩

/-- The first wire that leads from the inner vertex of `x` to a vertex of the kernel. -/
def exit (x : Fin n) : D.Wire := (K.exists_first_exit x).choose

theorem tail_exit (hx : x ∈ K.inputs) : D.tail (K.exit x) = D.head (.input x) :=
  ((K.exists_first_exit x).choose_spec hx).1

theorem not_isInner_head_exit (hx : x ∈ K.inputs) : ¬K.IsInner (D.head (K.exit x)) :=
  ((K.exists_first_exit x).choose_spec hx).2.1

theorem time_exit_le (hx : x ∈ K.inputs) {w : D.Wire} (tail : D.tail w = D.head (.input x))
    (head : ¬K.IsInner (D.head w)) :
    D.time (K.exit x) ≤ D.time w := ((K.exists_first_exit x).choose_spec hx).2.2 w tail head

theorem isInner_head (hx : x ∈ K.inputs) : K.IsInner (D.head (.input x)) := ⟨x, hx, rfl⟩

theorem gate_or_fork (hx : x ∈ K.inputs) : (∃ g, D.head (.input x) = .gate g) ∨ ∃ k, D.head (.input x) = .fork k := by
  have := K.tail_exit hx
  cases h : D.head (.input x) <;> simp_all

/-- The vertex is neither a snipped input nor inner. -/
def InKernel (v : D.Vertex) : Prop := ∀ x ∈ K.inputs, .input x ≠ v ∧ D.head (.input x) ≠ v

/-- The wire is not contracted. -/
def IsEdge (w : D.Wire) : Prop := ∀ x ∈ K.inputs, .input x ≠ w ∧ K.exit x ≠ w

protected abbrev Vertex : Type := {v // K.InKernel v}
abbrev Edge : Type := {w // K.IsEdge w}
abbrev Leaf : Type := {z : K.Vertex // z.1.IsLeaf}

@[simp] theorem not_isInner (z : K.Vertex) : ¬K.IsInner z := fun ⟨x, hx, eq⟩ => (z.2 x hx).2 eq

theorem inKernel_head_exit (hx : x ∈ K.inputs) : K.InKernel (D.head (K.exit x)) :=
  fun y hy => ⟨(D.head_ne_input _ y).symm, fun eq => K.not_isInner_head_exit hx ⟨y, hy, eq⟩⟩

/-- The vertex of the kernel to which a vertex is contracted. -/
def home (v : D.Vertex) : K.Vertex :=
  if h : ∃ x ∈ K.inputs, .input x = v ∨ D.head (.input x) = v then ⟨_, K.inKernel_head_exit h.choose_spec.1⟩
  else ⟨v, fun x hx => not_or.1 fun eq => h ⟨x, hx, eq⟩⟩

@[simp] theorem home_val (z : K.Vertex) : K.home z = z := dite_eq_right fun ⟨x, hx, eq⟩ => not_or.2 (z.2 x hx) eq

theorem home_eq (hx : x ∈ K.inputs) {v : D.Vertex} (hv : .input x = v ∨ D.head (.input x) = v) :
    K.home v = ⟨_, K.inKernel_head_exit hx⟩ := by
  have h : ∃ x ∈ K.inputs, .input x = v ∨ D.head (.input x) = v := ⟨x, hx, hv⟩
  have unique (y) (hy : y ∈ K.inputs) (hv' : .input y = v ∨ D.head (.input y) = v) : y = x := by
    obtain rfl | rfl := hv
    · simpa using hv'
    · exact K.injective y hy x hx (hv'.resolve_left (D.head_ne_input _ y).symm)
  rw [home, dite_eq_left h]
  simp only [unique _ h.choose_spec.1 h.choose_spec.2]

theorem home_inner (hx : x ∈ K.inputs) : K.home (D.head (.input x)) = K.home (.input x) :=
  (K.home_eq hx (.inr rfl)).trans (K.home_eq hx (.inl rfl)).symm

theorem head_exit (hx : x ∈ K.inputs) : D.head (K.exit x) = K.home (.input x) := by rw [K.home_eq hx (.inl rfl)]

/-- The kernel. -/
def kernel : Multigraph K.Vertex (K.Edge ⊕ K.Leaf) where
  tail := Sum.elim (fun e => K.home (D.tail e)) Subtype.val
  head := Sum.elim (fun e => K.home (D.head e)) Subtype.val

@[simp] theorem tail_edge (e : K.Edge) : K.kernel.tail (.inl e) = K.home (D.tail e) := rfl
@[simp] theorem head_edge (e : K.Edge) : K.kernel.head (.inl e) = K.home (D.head e) := rfl
@[simp] theorem tail_loop (z : K.Leaf) : K.kernel.tail (.inr z) = z := rfl
@[simp] theorem head_loop (z : K.Leaf) : K.kernel.head (.inr z) = z := rfl

/-! ## Sums over the kernel -/

theorem sum_vertex (φ : D.Vertex → ℝ) :
    ∑ v, φ v = ∑ z : K.Vertex, φ z + ∑ x ∈ K.inputs, (φ (.input x) + φ (D.head (.input x))) :=
  sum_eq_sum_rest_add (Rest := K.InKernel) (fun _ => Iff.rfl) (fun _ _ _ _ => Vertex.input.inj) K.injective
    (fun x _ _ _ => (D.head_ne_input _ x).symm) φ

theorem sum_wire (φ : D.Wire → ℝ) : ∑ w, φ w = ∑ e : K.Edge, φ e + ∑ x ∈ K.inputs, (φ (.input x) + φ (K.exit x)) :=
  sum_eq_sum_rest_add (Rest := K.IsEdge) (b := K.exit) (fun _ => Iff.rfl) (fun _ _ _ _ => Wire.input.inj)
    (fun x hx y hy eq => K.injective x hx y hy (by rw [← K.tail_exit hx, eq, K.tail_exit hy]))
    (fun x _ y hy eq => D.head_ne_input _ x (by rw [← K.tail_exit hy, ← eq]; rfl)) φ

theorem sum_edge_tail (φ : D.Vertex → ℝ) : ∑ e : K.Edge, φ (D.tail e) =
    ∑ z : K.Vertex, z.1.outdegree * φ z +
      ∑ x ∈ K.inputs, (1 - ind (D.head (.input x)).IsGate) * φ (D.head (.input x)) := by
  have all := D.sum_tail φ
  rw [K.sum_wire, K.sum_vertex, ← eq_sub_iff_add_eq, add_sub_assoc, ← sum_sub_distrib] at all
  refine all.trans (congrArg _ (sum_congr rfl fun x hx => ?_))
  obtain ⟨_, h⟩ | ⟨_, h⟩ := K.gate_or_fork hx <;> simp [K.tail_exit hx, h, Vertex.outdegree, two_mul]

theorem sum_edge_head (φ : D.Vertex → ℝ) : ∑ e : K.Edge, φ (D.head e) = ∑ z : K.Vertex, z.1.indegree * φ z +
    ∑ x ∈ K.inputs, (ind (D.head (.input x)).IsGate * φ (D.head (.input x)) - φ (K.home (.input x))) := by
  have all := D.sum_head φ
  rw [K.sum_wire, K.sum_vertex, ← eq_sub_iff_add_eq, add_sub_assoc, ← sum_sub_distrib] at all
  refine all.trans (congrArg _ (sum_congr rfl fun x hx => ?_))
  obtain ⟨_, h⟩ | ⟨_, h⟩ := K.gate_or_fork hx <;> simp [K.head_exit hx, h, Vertex.indegree, two_mul]

/-- Contraction does not change the degrees. -/
theorem sum_edge_ends (φ : K.Vertex → ℝ) : ∑ e : K.Edge, (φ (K.home (D.tail e)) + φ (K.home (D.head e))) =
    ∑ z : K.Vertex, (3 - 2 * ind z.1.IsLeaf) * φ z := by
  rw [sum_add_distrib, K.sum_edge_tail (φ <| K.home ·), K.sum_edge_head (φ <| K.home ·), add_add_add_comm,
    ← sum_add_distrib, ← sum_add_distrib, sum_eq_zero (s := K.inputs), add_zero]
  · exact sum_congr rfl fun z _ => by rw [← Vertex.degree_eq, home_val]; ring
  · exact fun x hx => by rw [K.home_inner hx, home_val]; ring

theorem sum_leaf (φ : K.Vertex → ℝ) : ∑ z : K.Leaf, φ z = ∑ z : K.Vertex, ind z.1.IsLeaf * φ z :=
  sum_subtype_eq_sum_ind _ φ

theorem cubic : K.kernel.IsRegularOfDegree 3 := by
  have sum (φ : K.Vertex → ℝ) : ∑ z, φ z * K.kernel.degree z = ∑ z, φ z * 3 := by
    simp only [mul_comm (φ _), K.kernel.sum_degree_mul]
    simp only [Fintype.sum_sum_type, tail_edge, head_edge, tail_loop, head_loop]
    rw [K.sum_edge_ends, K.sum_leaf fun z => φ z + φ z, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  intro z
  have := sum fun v => ind (v = z)
  rw [sum_ind_eq_mul, sum_ind_eq_mul] at this
  exact_mod_cast this

/-- Each vertex of the kernel is the home of at most two snipped inputs. -/
theorem sum_home_le {φ : K.Vertex → ℝ} (nonneg : ∀ z, 0 ≤ φ z) :
    ∑ x ∈ K.inputs, φ (K.home (.input x)) ≤ 2 * ∑ z, φ z := by
  have edges := K.sum_edge_head fun v => ind (¬K.IsInner v) * φ (K.home v)
  rw [sum_congr (s₁ := K.inputs) (g := fun x => -φ (K.home (.input x))) rfl fun x hx => by
    simp [K.isInner_head hx]] at edges
  simp only [not_isInner, not_false_eq_true, ind_true, one_mul, home_val, sum_neg_distrib] at edges
  have two : ∑ z : K.Vertex, z.1.indegree * φ z ≤ ∑ z, 2 * φ z :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (by cases z.1 <;> norm_num [Vertex.indegree]) (nonneg z)
  have := edges ▸ sum_nonneg fun e _ => mul_nonneg (ind_nonneg _) (nonneg _)
  rw [mul_sum]
  linarith

/-- Each vertex of the kernel is the home of at most eleven ends of wires. -/
theorem sum_wire_ends_le {φ : K.Vertex → ℝ} (nonneg : ∀ z, 0 ≤ φ z) :
    ∑ w, (φ (K.home (D.tail w)) + φ (K.home (D.head w))) ≤ 11 * ∑ z, φ z := by
  have three : ∑ z : K.Vertex, (3 - 2 * ind z.1.IsLeaf) * φ z ≤ ∑ z, 3 * φ z :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (by linarith [ind_nonneg z.1.IsLeaf]) (nonneg z)
  rw [K.sum_wire, K.sum_edge_ends,
    sum_congr (s₁ := K.inputs) (g := fun x => 4 * φ (K.home (.input x))) rfl fun x hx => by
    rw [K.tail_exit hx, K.head_exit hx, K.home_inner hx, home_val, D.tail_input]; ring]
  rw [← mul_sum] at three ⊢
  linarith [K.sum_home_le nonneg]

/-! ## The size of the kernel -/

theorem card_inputs : (#K.inputs : ℝ) = n - #K.inputsᶜ := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (card_add_card_compl K.inputs).trans (Fintype.card_fin n)

theorem card_sink_le : (Fintype.card D.Sink : ℝ) ≤ #K.inputsᶜ + 1 :=
  D.card_sink_le fun x z eq => mem_compl.2 fun hx => by simpa [eq] using K.gate_or_fork hx

theorem card_leaf : (Fintype.card K.Leaf : ℝ) = #K.inputsᶜ + Fintype.card D.Sink := by
  have leaves := K.sum_leaf fun _ => 1
  have all := K.sum_vertex fun v => ind v.IsLeaf
  rw [D.sum_vertex, sum_congr (s₁ := K.inputs) (g := fun _ => 1) rfl fun x hx => by
    obtain ⟨_, h⟩ | ⟨_, h⟩ := K.gate_or_fork hx <;> simp [h]] at all
  simp only [mul_one] at leaves
  rw [← leaves] at all
  simp only [Vertex.IsLeaf, ind_true, ind_false, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin,
    card_inputs] at all
  linarith

/-- Equation (6.1): the kernel has about `3 (S - n)` edges, and so about `2 (S - n)` vertices. -/
theorem card_edge : (Fintype.card K.Edge : ℝ) = 3 * (D.size - n) + 2 * (#K.inputsᶜ + Fintype.card D.Sink) := by
  have := K.sum_wire fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, D.card_wire, card_inputs] at this
  linarith

end Snipping

end FiveNGates
