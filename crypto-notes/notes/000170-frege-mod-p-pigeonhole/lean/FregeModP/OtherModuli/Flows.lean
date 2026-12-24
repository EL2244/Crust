import FregeModP.Definitions.Tseitin
/-! # Flows modulo q in connected graphs, and along the lines of a grid minor -/
noncomputable section
namespace FregeModP
open Finset Classical
variable {V E : Type} [Fintype E] {q : ℕ} {G : Multigraph V E} {H H' : Set V} {u v w : V}

/-- The linear map ∂. -/
def boundary (q : ℕ) (G : Multigraph V E) : (E → ZMod q) →ₗ[ZMod q] V → ZMod q where
  toFun := outflow G
  map_add' y y' := funext fun z => by simp only [outflow, Pi.add_apply, sum_add_distrib]; ring
  map_smul' a y := funext fun z => by simp [outflow, mul_sub, mul_sum]

/-- A unit of flow can be sent from `u` to `v` within the vertices `H`. -/
def Joined (q : ℕ) (G : Multigraph V E) (H : Set V) (u v : V) : Prop :=
  ∃ y, boundary q G y = Pi.single u 1 - Pi.single v 1 ∧ ∀ z ∉ H, ∀ e, z ∈ G.ends e → y e = 0

theorem Joined.refl : Joined q G H u u := ⟨0, by simp⟩

theorem Joined.symm : Joined q G H u v → Joined q G H v u
  | ⟨y, ends, within⟩ => ⟨-y, by simp [ends], by simpa using within⟩

theorem Joined.trans : Joined q G H u v → Joined q G H v w → Joined q G H u w
  | ⟨y, ends, within⟩, ⟨y', ends', within'⟩ =>
    ⟨y + y', by simp [ends, ends'], fun z hz e he => by simp [within z hz e he, within' z hz e he]⟩

theorem Joined.mono (sub : H ⊆ H') : Joined q G H u v → Joined q G H' u v
  | ⟨y, ends, within⟩ => ⟨y, ends, fun z hz => within z fun h => hz (sub h)⟩

theorem Joined.of_adj (adj : G.toSimpleGraph.Adj u v) (hu : u ∈ H) (hv : v ∈ H) : Joined q G H u v := by
  have edge (e) (tail : G.tail e ∈ H) (head : G.head e ∈ H) : Joined q G H (G.tail e) (G.head e) :=
    ⟨Pi.single e 1, funext fun z => by simp [boundary, outflow, Pi.single_apply, eq_comm],
      fun z hz e' incident => Pi.single_eq_of_ne (by have := Sym2.mem_iff.1 incident; grind) _⟩
  obtain ⟨⟨e, ends⟩, -⟩ := adj
  rcases Sym2.eq_iff.1 ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [edge e hu hv, (edge e hv hu).symm]

theorem Joined.of_connected {U : Type} {f : U → V} (connected : (G.toSimpleGraph.comap f).Connected)
    (within : ∀ a, f a ∈ H) (a b : U) : Joined q G H (f a) (f b) := by
  obtain ⟨walk⟩ := connected.preconnected a b
  induction walk with
  | nil => exact .refl
  | cons adj _ ih => exact (Joined.of_adj adj (within _) (within _)).trans ih

/-- In a connected graph, every vector with sum zero is the boundary of a flow. -/
theorem exists_flow [Fintype V] (connected : G.toSimpleGraph.Connected) {b : V → ZMod q} (zero : ∑ z, b z = 0) :
    ∃ y, boundary q G y = b := by
  obtain ⟨root⟩ := connected.nonempty
  choose y ends _ using fun z => Joined.of_connected (q := q) (H := .univ) (f := id) connected (fun _ => trivial) z root
  refine ⟨∑ z, b z • y z, ?_⟩
  simp only [map_sum, map_smul, ends, smul_sub, sum_sub_distrib, ← sum_smul, zero, zero_smul, sub_zero]
  funext z
  simp [Pi.single_apply]

/-- The sets that stand for the vertices of a connected minor `L` form a connected set. -/
theorem Joined.of_branches {U : Type} {L : SimpleGraph U} {branch : U → Set V} (hL : L.Preconnected)
    (connected : ∀ i, (G.toSimpleGraph.induce (branch i)).Connected)
    (adjacent : ∀ i j, L.Adj i j → ∃ u ∈ branch i, ∃ v ∈ branch j, G.toSimpleGraph.Adj u v)
    (within : ∀ i, branch i ⊆ H) {i j : U} (hu : u ∈ branch i) (hv : v ∈ branch j) : Joined q G H u v := by
  have inside {i u v} (hu : u ∈ branch i) (hv : v ∈ branch i) : Joined q G H u v :=
    .of_connected (connected i) (fun a => within i a.2) ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨walk⟩ := hL i j
  induction walk generalizing u with
  | nil => exact inside hu hv
  | cons next _ ih =>
    obtain ⟨a, ha, b, hb, adj⟩ := adjacent _ _ next
    exact ((inside hu ha).trans (.of_adj adj (within _ ha) (within _ hb))).trans (ih hb hv)

end FregeModP
