import MatchingSDP.Graphs.Expanders
import MatchingSDP.LogSpace.Arithmetic

/-!
# The gadget graphs in arithmetic

A vertex of the gadget graph of an expander is a point of the plane, one of its two copies, and a position in the
gadget. With these as the digits of its number, adjacency is a formula of arithmetic.
-/

noncomputable section

namespace MatchingSDP.Numbering

open LogSpace

variable (size : ℕ) [NeZero size]

/-- The point of the plane with number `a`. -/
def point (q a : ℕ) : ZMod q × ZMod q := ((a / q : ℕ), a)

/-- The node with number `a`. -/
def node (q a : ℕ) : Node q := if a % 2 = 0 then .inl (point q (a / 2)) else .inr (point q (a / 2))

/-- The vertex with number `x`. -/
def vertex (q x : ℕ) : Node q × Fin size := (node q (x / size), .ofNat size x)

/-- The gadget graph of the expander, with numbers for its vertices. -/
def graph (q : ℕ) : SimpleGraph ℕ := (gadgetGraph (expander q) size).comap (vertex size q)

/-- Each vertex has exactly one of the first `2q² · size` numbers. -/
theorem vertex_bijective (q : ℕ) [NeZero q] :
    Function.Bijective fun x : Fin (2 * (q * q) * size) => vertex size q x := by
  have append {a b m k : ℕ} (ha : a < m) (hb : b < k) : ∃ x < m * k, x / k = a ∧ x % k = b :=
    ⟨b + k * a, by nlinarith, (Nat.div_mod_unique (by omega)).2 ⟨rfl, hb⟩⟩
  have points (p : ZMod q × ZMod q) : ∃ a < q * q, point q a = p := by
    obtain ⟨a, lt, high, low⟩ := append p.1.val_lt p.2.val_lt
    exact ⟨a, lt, by rw [point, high, ← ZMod.natCast_mod a, low]; simp⟩
  have nodes (u : Node q) : ∃ a < 2 * (q * q), node q a = u := by
    obtain p | p := u <;> obtain ⟨a, lt, rfl⟩ := points p
    · exact ⟨2 * a, by omega, by simp [node]⟩
    · exact ⟨2 * a + 1, by omega, by simp [node, Nat.mul_add_div]⟩
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun (u, i) => ?_, by simp [two_mul]⟩
  obtain ⟨a, ha, rfl⟩ := nodes u
  obtain ⟨x, lt, rfl, low⟩ := append ha i.2
  exact ⟨⟨x, lt⟩, Prod.ext rfl (Fin.ext low)⟩

variable {q a b : Env → ℕ} (hq : Elementary q) (ha : Elementary a) (hb : Elementary b)
include hq ha hb

theorem testable_node_eq : Testable fun v => node (q v) (a v) = node (q v) (b v) := by
  refine Testable.congr (p := fun v => a v % 2 = b v % 2 ∧
    a v / 2 / q v % q v = b v / 2 / q v % q v ∧ a v / 2 % q v = b v / 2 % q v) (by loops) fun v => ?_
  simp only [node, point]
  split_ifs <;> simp [ZMod.natCast_eq_natCast_iff'] <;> omega

theorem testable_vertex_eq : Testable fun v => vertex size (q v) (a v) = vertex size (q v) (b v) :=
  ((testable_node_eq hq (ha.div (.const size)) (hb.div (.const size))).and
    (.eq (ha.mod (.const size)) (hb.mod (.const size)))).congr (by simp [vertex, Fin.ext_iff])

theorem testable_generators :
    Testable fun v => ∃ i, Margulis.generators (q v) i (point (q v) (a v)) = point (q v) (b v) := by
  refine Testable.congr (p := fun v => ∃ c < 2,
    (a v / q v + (2 * a v + c)) % q v = b v / q v % q v ∧ a v % q v = b v % q v ∨
    a v / q v % q v = b v / q v % q v ∧ (a v + (2 * (a v / q v) + c)) % q v = b v % q v) (by loops) fun v => ?_
  simp only [← ZMod.natCast_eq_natCast_iff', Nat.exists_lt_succ_right]
  simp [Fin.exists_fin_succ, Margulis.generators, point]
  grind

theorem testable_edge :
    Testable fun v => ∃ e, (expander (q v)).tail e = node (q v) (a v) ∧ (expander (q v)).head e = node (q v) (b v) := by
  have forward := testable_generators hq (ha.div (.const 2)) (hb.div (.const 2))
  have backward := testable_generators hq (hb.div (.const 2)) (ha.div (.const 2))
  have sides : Testable fun v => a v % 2 = 0 ∧ ¬b v % 2 = 0 := by loops
  refine (sides.and (forward.or backward)).congr fun v => ?_
  simp only [expander, Multigraph.bipartiteOfPerms, node]
  generalize point (q v) (a v / 2) = x, point (q v) (b v / 2) = y
  rw [Prod.exists]
  split_ifs <;> simp [*, -Prod.exists, Margulis.family, Equiv.symm_apply_eq, eq_comm (a := x)]

/-- Nested loops test adjacency in the gadget graph. -/
theorem testable_adj : Testable fun v => (graph size (q v)).Adj (a v) (b v) :=
  have hu := ha.div (.const size)
  have hv := hb.div (.const size)
  (testable_vertex_eq size hq ha hb).not.and <|
    ((testable_node_eq hq hu hv).or (testable_edge hq hu hv)).or
      ((testable_node_eq hq hv hu).or (testable_edge hq hv hu))

end MatchingSDP.Numbering
