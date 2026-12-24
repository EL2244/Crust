import Choiceless.Tests.Twist.Program
/-! The sets that the program builds on a system without labels. -/
namespace Choiceless.Tests.Twist
open Finset HF FirstOrder
open scoped Classical
noncomputable section

/-- A graph with twists, and the positions of its vertices and edges in the order. -/
structure Graph where
  (V E : Type)
  [vertices : Fintype V]
  [edges : Fintype E]
  ends : E → Finset V
  two : ∀ e, (ends e).card = 2
  c : V → ZMod 2
  number : E ⊕ V → ℕ
  (n k : ℕ)
  rankV : V ≃ Fin n
  rankE : E ≃ Fin k
  le_V : ∀ v w, number (.inr v) ≤ number (.inr w) ↔ (rankV v : ℕ) ≤ rankV w
  le_E : ∀ e e', number (.inl e) ≤ number (.inl e') ↔ (rankE e : ℕ) ≤ rankE e'

attribute [instance] Graph.vertices Graph.edges

namespace Graph
variable (G : Graph)

def input : FinStructure (linearWithOrder 2) :=
  (unlabeled G.ends G.c).ordered fun x => G.number (x.map Prod.fst Sigma.fst)

abbrev Obj := HF G.input.Elem
abbrev At (v : G.V) := {e // v ∈ G.ends e}

def unknown (e : G.E) (s : ZMod 2) : G.Obj := atom (A := G.input.Elem) (Sum.inl (e, s))
def equation (v : G.V) (z : G.At v → ZMod 2) : G.Obj := atom (A := G.input.Elem) (Sum.inr ⟨v, z⟩)

/-- The unknowns of the edges from number `j` on. -/
def edgesFrom (j : ℕ) : Finset G.Obj :=
  (univ.filter fun u : G.E × ZMod 2 => j ≤ G.rankE u.1).image fun u => G.unknown u.1 u.2

/-- The equations of the vertices from number `i` on. -/
def verticesFrom (i : ℕ) : Finset G.Obj :=
  (univ.filter fun q : Σ v, G.At v → ZMod 2 => i ≤ G.rankV q.1).image fun q => G.equation q.1 q.2

def equationsAt (v : G.V) : Finset G.Obj := univ.image (G.equation v)

/-- One unknown of each edge at `v` from number `j` on. -/
def choice (j : ℕ) (v : G.V) (z : G.At v → ZMod 2) : Finset G.Obj :=
  (univ.filter fun e : G.At v => j ≤ G.rankE e.1).image fun e => G.unknown e.1 (z e)

/-- The choices of parity `b`. -/
def sumAt (j : ℕ) (v : G.V) (b : ZMod 2) : G.Obj :=
  set ((univ.filter fun z : G.At v → ZMod 2 => (∑ e : G.At v, if j ≤ G.rankE e.1 then z e else 0) = b).image
    fun z => set (G.choice j v z))

/-- The sum of these over the first `i` vertices. -/
def total (j : ℕ) : ℕ → ZMod 2 → G.Obj
  | 0 => bit
  | i + 1 => if h : i < G.n then add (total j i) (G.sumAt j (G.rankV.symm ⟨i, h⟩)) else total j i

variable {G} {e e' : G.E} {s s' γ : ZMod 2} {v w : G.V} {z z₀ : G.At v → ZMod 2} {x : G.Obj} {i j : ℕ}

@[simp] theorem unknown_inj : G.unknown e s = G.unknown e' s' ↔ e = e' ∧ s = s' :=
  atom_inj.trans (Sum.inl_injective.eq_iff.trans Prod.mk_inj)

theorem mem_atoms : x ∈ atoms G.input ↔ (∃ e s, x = G.unknown e s) ∨ ∃ v z, x = G.equation v z := by
  refine mem_image.trans ⟨?_, ?_⟩
  · rintro ⟨⟨e, s⟩ | ⟨v, z⟩, -, rfl⟩
    exacts [.inl ⟨e, s, rfl⟩, .inr ⟨v, z, rfl⟩]
  · rintro (⟨e, s, rfl⟩ | ⟨v, z, rfl⟩) <;> exact ⟨_, mem_univ _, rfl⟩

theorem before_unknown : Before G.input (G.unknown e s) (G.unknown e' s') ↔ (G.rankE e : ℕ) ≤ G.rankE e' :=
  related_pair.trans (G.le_E e e')

theorem before_equation {z' : G.At w → ZMod 2} :
    Before G.input (G.equation v z) (G.equation w z') ↔ (G.rankV v : ℕ) ≤ G.rankV w :=
  related_pair.trans (G.le_V v w)

theorem rhs_equation : Rhs G.input γ (G.equation v z) ↔ G.c v + ∑ e, z e = γ :=
  (related_atom (𝔄 := G.input) (a := fun _ => Sum.inr ⟨v, z⟩)).trans
    ⟨fun ⟨_, eq, h⟩ => by obtain rfl := Sum.inr_injective eq; exact h, fun h => ⟨_, rfl, h⟩⟩

theorem rhs_unknown : ¬Rhs G.input γ (G.unknown e s) := fun h =>
  let ⟨_, h, _⟩ := (related_atom (𝔄 := G.input) (a := fun _ => Sum.inl (e, s))).1 h
  Sum.inl_ne_inr h

theorem occurs_iff : Occurs G.input (G.equation v z) (G.unknown e s) ↔ ∃ h : v ∈ G.ends e, z ⟨e, h⟩ = s := by
  refine related_pair.trans ⟨?_, fun h => ⟨⟨v, z⟩, (e, s), rfl, rfl, ite_eq_left h⟩⟩
  rintro ⟨_, _, eq, eq', h⟩
  obtain rfl := Sum.inr_injective eq
  obtain rfl := Sum.inl_injective eq'
  by_contra no
  exact zero_ne_one ((ite_eq_right no).symm.trans h)

theorem mem_edgesFrom : x ∈ G.edgesFrom j ↔ ∃ e s, j ≤ G.rankE e ∧ G.unknown e s = x := by simp [edgesFrom]
theorem mem_verticesFrom : x ∈ G.verticesFrom i ↔ ∃ v z, i ≤ G.rankV v ∧ G.equation v z = x := by simp [verticesFrom]
theorem mem_equationsAt : x ∈ G.equationsAt v ↔ ∃ z, G.equation v z = x := by simp [equationsAt]

theorem unknown_mem : G.unknown e s ∈ G.edgesFrom j ↔ j ≤ G.rankE e := by simp [mem_edgesFrom]

theorem equation_eq {z' : G.At w → ZMod 2} (h : G.equation v z = G.equation w z') : v = w :=
  congrArg Sigma.fst (Sum.inr_injective (atom_injective h))

theorem some_rhs : Rhs G.input 0 (G.equation v z) ∨ Rhs G.input 1 (G.equation v z) := by
  simp only [rhs_equation]
  exact bits (P := fun b => b = 0 ∨ b = 1) (.inl rfl) (.inr rfl) _

theorem equations_eq : equations G.input = G.verticesFrom 0 := by
  ext x
  simp only [equations, mem_filter, mem_atoms, mem_verticesFrom, zero_le, true_and]
  constructor
  · rintro ⟨⟨e, s, rfl⟩ | ⟨v, z, rfl⟩, h⟩
    exacts [(h.elim rhs_unknown rhs_unknown).elim, ⟨v, z, rfl⟩]
  · rintro ⟨v, z, rfl⟩
    exact ⟨.inr ⟨v, z, rfl⟩, some_rhs⟩

theorem unknowns_eq : unknowns G.input = G.edgesFrom 0 := by
  ext x
  simp only [unknowns, mem_filter, mem_atoms, mem_edgesFrom, zero_le, true_and]
  constructor
  · rintro ⟨⟨e, s, rfl⟩ | ⟨v, z, rfl⟩, h⟩
    exacts [⟨e, s, rfl⟩, (h some_rhs).elim]
  · rintro ⟨e, s, rfl⟩
    exact ⟨.inl ⟨e, s, rfl⟩, fun h => h.elim rhs_unknown rhs_unknown⟩

theorem forall_unknowns {P : G.Obj → Prop} : (∀ u ∈ unknowns G.input, P u) ↔ ∀ e s, P (G.unknown e s) := by
  simp only [unknowns_eq, mem_edgesFrom]
  exact ⟨fun h e s => h _ ⟨e, s, Nat.zero_le _, rfl⟩, fun h _ ⟨e, s, _, eq⟩ => eq ▸ h e s⟩

/-! ## The order -/

theorem first_vertex : first G.input (G.verticesFrom (G.rankV v)) = G.equationsAt v := by
  ext x
  simp only [first, mem_filter, mem_verticesFrom, mem_equationsAt]
  constructor
  · rintro ⟨⟨w, z, le, rfl⟩, h⟩
    obtain rfl : v = w := G.rankV.injective (Fin.ext (le.antisymm (before_equation.1 (h _ ⟨v, 0, le_rfl, rfl⟩))))
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨v, z, le_rfl, rfl⟩, by rintro _ ⟨w, z', le, rfl⟩; exact before_equation.2 le⟩

theorem other_vertices :
    ((G.verticesFrom (G.rankV v)).filter fun q => ¬q ∈ G.equationsAt v) = G.verticesFrom (G.rankV v + 1) := by
  ext x
  simp only [mem_filter, mem_verticesFrom, mem_equationsAt]
  constructor
  · rintro ⟨⟨w, z, le, rfl⟩, h⟩
    refine ⟨w, z, le.lt_of_ne fun eq => ?_, rfl⟩
    obtain rfl : v = w := G.rankV.injective (Fin.ext eq)
    exact h ⟨z, rfl⟩
  · rintro ⟨w, z, lt, rfl⟩
    refine ⟨⟨w, z, by omega, rfl⟩, fun ⟨_, h⟩ => ?_⟩
    obtain rfl := equation_eq h
    omega

theorem mem_first_edge : G.unknown e' s ∈ first G.input (G.edgesFrom (G.rankE e)) ↔ e' = e := by
  simp only [first, mem_filter, unknown_mem]
  constructor
  · rintro ⟨le, h⟩
    exact G.rankE.injective (Fin.ext ((before_unknown.1 (h (G.unknown e 0) (unknown_mem.2 le_rfl))).antisymm le))
  · rintro rfl
    refine ⟨le_rfl, fun y hy => ?_⟩
    obtain ⟨e, s, le, rfl⟩ := mem_edgesFrom.1 hy
    exact before_unknown.2 le

theorem filter_edgesFrom {P : G.Obj → Prop} [DecidablePred P]
    (h : ∀ e s, i ≤ G.rankE e ∧ P (G.unknown e s) ↔ j ≤ G.rankE e) : (G.edgesFrom i).filter P = G.edgesFrom j := by
  ext x
  simp only [mem_filter, mem_edgesFrom]
  constructor
  · rintro ⟨⟨e, s, le, rfl⟩, hP⟩
    exact ⟨e, s, (h e s).1 ⟨le, hP⟩, rfl⟩
  · rintro ⟨e, s, le, rfl⟩
    exact ⟨⟨e, s, ((h e s).2 le).1, rfl⟩, ((h e s).2 le).2⟩

theorem other_edges : ((G.edgesFrom (G.rankE e)).filter fun u => ¬u ∈ first G.input (G.edgesFrom (G.rankE e))) =
    G.edgesFrom (G.rankE e + 1) := filter_edgesFrom fun e' s => by
  rw [mem_first_edge, ← G.rankE.injective.eq_iff, Fin.ext_iff]
  omega

theorem verticesFrom_end : G.verticesFrom G.n = ∅ :=
  eq_empty_of_forall_notMem fun _ h => let ⟨v, _, le, _⟩ := mem_verticesFrom.1 h; (G.rankV v).2.not_ge le

theorem edgesFrom_end : G.edgesFrom G.k = ∅ :=
  eq_empty_of_forall_notMem fun _ h => let ⟨e, _, le, _⟩ := mem_edgesFrom.1 h; (G.rankE e).2.not_ge le

/-! ## The sums at a vertex -/

theorem filter_occurs : ((G.edgesFrom j).filter fun u => Occurs G.input (G.equation v z) u) = G.choice j v z := by
  ext x
  simp only [mem_filter, mem_edgesFrom, choice, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, s, le, rfl⟩, h⟩
    obtain ⟨mem, rfl⟩ := occurs_iff.1 h
    exact ⟨⟨e, mem⟩, le, rfl⟩
  · rintro ⟨e, le, rfl⟩
    exact ⟨⟨e, _, le, rfl⟩, occurs_iff.2 ⟨e.2, rfl⟩⟩

theorem choice_inj : G.choice j v z = G.choice j v z₀ ↔ ∀ e : G.At v, j ≤ G.rankE e.1 → z e = z₀ e := by
  refine ⟨fun h e le => ?_, fun h => image_congr fun e he => by simp only [h e (mem_filter.1 he).2]⟩
  have mem : G.unknown e.1 (z e) ∈ G.choice j v z₀ := h ▸ mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, le⟩, rfl⟩
  obtain ⟨e', -, eq⟩ := mem_image.1 mem
  obtain ⟨same, eq⟩ := unknown_inj.1 eq
  obtain rfl := Subtype.ext same
  exact eq.symm

theorem agree_iff : (∀ u ∈ unknowns G.input, ¬u ∈ G.edgesFrom j →
    (Occurs G.input (G.equation v z) u ↔ Occurs G.input (G.equation v z₀) u)) ↔
    ∀ e : G.At v, ¬j ≤ G.rankE e.1 → z e = z₀ e := by
  simp only [forall_unknowns, unknown_mem, occurs_iff]
  refine ⟨fun h e lt => ?_, fun h e s lt => exists_congr fun mem => by rw [h ⟨e, mem⟩ lt]⟩
  obtain ⟨_, eq⟩ := (h e.1 (z e) lt).1 ⟨e.2, rfl⟩
  exact eq.symm

theorem parts_eq : parts G.input (G.equationsAt v) (G.edgesFrom j) (G.equation v z₀) γ =
    G.sumAt j v (γ + (G.c v + ∑ e : G.At v, if j ≤ G.rankE e.1 then 0 else z₀ e)) := by
  have split (z : G.At v → ZMod 2) : ∑ e, z e =
      (∑ e : G.At v, if j ≤ G.rankE e.1 then z e else 0) + ∑ e : G.At v, if j ≤ G.rankE e.1 then 0 else z e := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => by split <;> simp
  have move (a b c γ : ZMod 2) : c + (a + b) = γ ↔ a = γ + (c + b) := by revert a b c γ; decide
  refine congrArg set (Finset.ext fun x => ?_)
  simp only [mem_image, mem_filter, mem_equationsAt, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨z, rfl⟩, right, agree⟩, rfl⟩
    refine ⟨z, ?_, by rw [filter_occurs]⟩
    rw [rhs_equation, split z, move] at right
    rw [right]
    congr 2
    exact sum_congr rfl fun e _ => by split; exacts [rfl, agree_iff.1 agree e ‹_›]
  · rintro ⟨z, parity, rfl⟩
    refine ⟨_, ⟨⟨fun e => if j ≤ G.rankE e.1 then z e else z₀ e, rfl⟩, ?_, agree_iff.2 fun e lt => ite_eq_right lt⟩, ?_⟩
    · rw [rhs_equation, split, move]
      convert parity using 3
      · split <;> rfl
      · exact sum_congr rfl fun e _ => by split <;> rfl
    · rw [filter_occurs, choice_inj.2 fun e le => ite_eq_left le]

theorem sumAt_ne : G.sumAt j v 0 ≠ G.sumAt j v 1 := fun h => by
  have mem : set (G.choice j v 0) ∈ (G.sumAt j v 0).elems := by
    rw [sumAt, elems_set]
    exact mem_image.2 ⟨0, by simp, rfl⟩
  rw [h, sumAt, elems_set] at mem
  obtain ⟨z, hz, eq⟩ := mem_image.1 mem
  have zero : (∑ e : G.At v, if j ≤ G.rankE e.1 then z e else 0) = 0 :=
    sum_eq_zero fun e _ => by split; exacts [choice_inj.1 (set_inj.1 eq) e ‹_›, rfl]
  exact zero_ne_one (zero.symm.trans (mem_filter.1 hz).2)

theorem bit_ne {A : Type} : (bit 0 : HF A) ≠ bit 1 := by simp [bit]

theorem total_ne : G.total j i 0 ≠ G.total j i 1 := by
  induction i with
  | zero => exact bit_ne
  | succ i ih => rw [total]; split; exacts [add_ne ih sumAt_ne, ih]

theorem sumAt_end : G.sumAt G.k v = bit := by
  have none (e : G.At v) : ¬G.k ≤ G.rankE e.1 := (G.rankE e.1).2.not_ge
  funext b
  induction b using bits with
  | zero =>
    rw [bit, ite_eq_left rfl, one_def, sumAt, set_inj]
    ext x
    simp [choice, none, eq_comm, zero_def]
  | one => simp [bit, sumAt, none, zero_def]

theorem biUnion_const {α β : Type} [DecidableEq β] {s : Finset α} {f : α → Finset β} {t : Finset β} (ne : s.Nonempty)
    (h : ∀ a ∈ s, f a = t) : s.biUnion f = t := by
  ext x
  obtain ⟨a, ha⟩ := ne
  exact mem_biUnion.trans ⟨fun ⟨b, hb, hx⟩ => h b hb ▸ hx, fun hx => ⟨a, ha, (h a ha).symm ▸ hx⟩⟩

theorem twistLink_eq :
    twistLink G.input (G.equationsAt v) = link (G.sumAt G.k v) (shifted (G.c v) (G.sumAt 0 v)) := by
  refine biUnion_const ⟨_, mem_equationsAt.2 ⟨0, rfl⟩⟩ fun q hq => ?_
  obtain ⟨z, rfl⟩ := mem_equationsAt.1 hq
  rw [sumAt_end, unknowns_eq]
  congr 1
  funext γ
  simp [parts_eq, shifted]

theorem edgeLink_eq : edgeLink G.input (G.equationsAt v) (G.unknown e s) =
    link (G.sumAt (G.rankE e) v) (shifted (if v ∈ G.ends e then s else 0) (G.sumAt (G.rankE e + 1) v)) := by
  have consistent (z : G.At v → ZMod 2) : (∀ u ∈ unknowns G.input, Occurs G.input (G.equation v z) u →
      Before G.input u (G.unknown e s) → Before G.input (G.unknown e s) u → u = G.unknown e s) ↔
      ∀ h : v ∈ G.ends e, z ⟨e, h⟩ = s := by
    simp only [forall_unknowns, occurs_iff, before_unknown, unknown_inj]
    refine ⟨fun h mem => (h e _ ⟨mem, rfl⟩ le_rfl le_rfl).2, ?_⟩
    rintro h e' _ ⟨mem, rfl⟩ le ge
    obtain rfl : e' = e := G.rankE.injective (Fin.ext (le.antisymm ge))
    exact ⟨rfl, h mem⟩
  refine biUnion_const ⟨_, mem_filter.2 ⟨mem_equationsAt.2 ⟨fun _ => s, rfl⟩, (consistent _).2 fun _ => rfl⟩⟩
    fun q hq => ?_
  obtain ⟨z, rfl⟩ := mem_equationsAt.1 (mem_filter.1 hq).1
  have value := (consistent z).1 (mem_filter.1 hq).2
  have step : (∑ e' : G.At v, if (G.rankE e : ℕ) + 1 ≤ G.rankE e'.1 then 0 else z e') =
      (∑ e' : G.At v, if (G.rankE e : ℕ) ≤ G.rankE e'.1 then 0 else z e') + if v ∈ G.ends e then s else 0 := by
    have single : (if v ∈ G.ends e then s else 0) = ∑ e' : G.At v, if e'.1 = e then z e' else 0 := by
      split
      · rw [Fintype.sum_eq_single ⟨e, ‹_›⟩ fun e' ne => ite_eq_right fun eq => ne (Subtype.ext eq), ite_eq_left rfl, value]
      · exact (sum_eq_zero fun e' _ => ite_eq_right fun eq => ‹¬_› (eq ▸ e'.2)).symm
    rw [single, ← sum_add_distrib]
    refine sum_congr rfl fun e' _ => ?_
    simp only [← G.rankE.injective.eq_iff, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  rw [unknowns_eq, filter_edgesFrom (j := G.rankE e) fun e' s' => by simp [before_unknown],
    filter_edgesFrom (j := G.rankE e + 1) fun e' s' => (by simp [before_unknown, Nat.succ_le_iff])]
  refine Eq.trans ?_ (link_shifted (G.c v + ∑ e' : G.At v, if (G.rankE e : ℕ) ≤ G.rankE e'.1 then 0 else z e'))
  congr 1 <;> funext γ
  · rw [parts_eq, shifted]
  · rw [parts_eq, shifted, shifted, step, add_assoc, add_assoc]

end Graph
end
end Choiceless.Tests.Twist
