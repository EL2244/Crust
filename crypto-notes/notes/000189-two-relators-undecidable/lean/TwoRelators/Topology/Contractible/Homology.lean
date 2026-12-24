import TwoRelators.Topology.Chains

/-!
# Two consequences of acyclicity

An acyclic complex is connected. If its dimension is at most two, then every closed edge path bounds a unique chain, and
the coefficient of a given triangle in that chain is a winding number of the path around the triangle.
-/

namespace TwoRelators.Realization

open Finsupp (single)

variable {K : FiniteComplex} {s : Finset ℕ} {u v : ℕ}

/-- An acyclic complex is connected. -/
theorem isConnectedTo_of_acyclic (h2 : ∀ s ∈ K.faces, s.card ≤ 3) (hK : K.IsAcyclic) (hu : {u} ∈ K.faces) :
    K.IsConnectedTo u := by
  classical
  refine ⟨hu, fun v hv => ?_⟩
  obtain ⟨c, hc, e⟩ := hK (single {v} 1 - single {u} 1) (sub_mem (single_mem_chains hv) (single_mem_chains hu))
    (by simp [boundary_vertex])
  -- In a boundary, the coefficients of the vertices that can be reached add up to zero.
  let total : Chain →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun s => if s.card = 1 ∧ ∀ v ∈ s, K.Reachable u v then 1 else 0
  have zero : total (boundary c) = 0 := by
    refine map_mem_of_mem_supported (N := ⊥) (total ∘ₗ boundary) hc fun s hs => ?_
    obtain rfl | hs := hs
    · simp [boundary_empty]
    obtain ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, d, hab, hbd, rfl⟩ := face_cases hs (h2 s hs)
    · simp [boundary_vertex, total]
    · have : K.Reachable u a ↔ K.Reachable u b := ⟨(·.tail hs), (·.tail (Finset.pair_comm a b ▸ hs))⟩
      simp [boundary_edge hab, total, this]
    · simp [boundary_triangle hab hbd, total, hab.ne, hbd.ne, (hab.trans hbd).ne]
  by_contra unreached
  simp [e, total, show K.Reachable u u from .refl, unreached] at zero

/-- It is enough to check the cocycle identity on increasing triples. -/
private theorem antisymmetric_cocycle {η : ℕ → ℕ → ℤ}
    (sorted : ∀ {u v w}, u ∈ s → v ∈ s → w ∈ s → u < v → v < w → η u v + η v w = η u w)
    (backwards : ∀ u v, v ≤ u → η u v = 0) {w : ℕ} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    (η u v - η v u) + (η v w - η w v) = η u w - η w u := by
  have increasing {u v w} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (huv : u ≤ v) (hvw : v ≤ w) :
      (η u v - η v u) + (η v w - η w v) = η u w - η w u := by
    obtain rfl | huv := huv.eq_or_lt
    · simp
    obtain rfl | hvw := hvw.eq_or_lt
    · simp
    simpa [backwards _ _ huv.le, backwards _ _ hvw.le, backwards _ _ (huv.trans hvw).le] using sorted hu hv hw huv hvw
  have := increasing hu hv hw; have := increasing hu hw hv; have := increasing hv hu hw
  have := increasing hv hw hu; have := increasing hw hu hv; have := increasing hw hv hu
  omega

/-- **Winding numbers.** For each triangle of an acyclic complex of dimension two, the directed edges can be labelled by
integers that add up to `1` around that triangle, and to `0` within every other face. -/
theorem exists_winding (h2 : ∀ s ∈ K.faces, s.card ≤ 3) (hK : K.IsAcyclic) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hσ : {a, b, c} ∈ K.faces) : ∃ θ : ℕ → ℕ → ℤ, θ a b + θ b c + θ c a = 1 ∧
      ∀ s ∈ K.faces, s ≠ {a, b, c} → ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, θ u v + θ v w = θ u w := by
  -- Join `a` to each vertex by a chain, and fill the cycle that each edge closes.
  choose! path path_mem hpath using fun v (hv : {v} ∈ K.faces) => hK (single {v} 1 - single {a} 1)
    (sub_mem (single_mem_chains hv) (single_mem_chains (vertex_mem_faces hσ (by simp)))) (by simp [boundary_vertex])
  have (u v : ℕ) (huv : u < v) (h : {u, v} ∈ K.faces) : ∃ d ∈ K.chains, boundary d = path u + single {u, v} 1 - path v :=
    have hu : {u} ∈ K.faces := vertex_mem_faces h (by simp)
    have hv : {v} ∈ K.faces := vertex_mem_faces h (by simp)
    hK _ (sub_mem (add_mem (path_mem u hu) (single_mem_chains h)) (path_mem v hv))
      (by simp [hpath u hu, hpath v hv, boundary_edge huv])
  choose! fill fill_mem hfill using this
  -- The fillings of the sides of a triangle differ from it by a cycle, and there are no cycles of dimension two.
  have around {u v w : ℕ} (huv : u < v) (hvw : v < w) (h : {u, v, w} ∈ K.faces) :
      (fill u v + fill v w - fill u w - single {u, v, w} 1 : Chain) {a, b, c} = 0 := by
    have huw := huv.trans hvw
    have e₁ : {u, v} ∈ K.faces := edge_mem_faces h (by simp) (by simp)
    have e₂ : {v, w} ∈ K.faces := edge_mem_faces h (by simp) (by simp)
    have e₃ : {u, w} ∈ K.faces := edge_mem_faces h (by simp) (by simp)
    obtain ⟨d, hd, e⟩ := hK _ (sub_mem
      (sub_mem (add_mem (fill_mem _ _ huv e₁) (fill_mem _ _ hvw e₂)) (fill_mem _ _ huw e₃)) (single_mem_chains h)) (by
        simp only [map_sub, map_add, hfill _ _ huv e₁, hfill _ _ hvw e₂, hfill _ _ huw e₃,
          boundary_triangle huv hvw]
        abel)
    exact e ▸ boundary_apply_eq_zero hd (by simpa [hab.ne, hbc.ne, (hab.trans hbc).ne] using h2)
  let η (u v : ℕ) : ℤ := if u < v then fill u v {a, b, c} else 0
  refine ⟨fun u v => η u v - η v u, ?_, fun s hs hne u hu v hv w hw => ?_⟩
  · have hac := hab.trans hbc
    simpa [η, hab, hbc, hac, hab.asymm, hbc.asymm, hac.asymm, sub_eq_zero, ← sub_eq_add_neg] using around hab hbc hσ
  · have sorted {u v w} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (huv : u < v) (hvw : v < w) : η u v + η v w = η u w := by
      obtain rfl : {u, v, w} = s := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hu, hv, hw])
        (by simpa [huv.ne, hvw.ne, (huv.trans hvw).ne] using h2 s hs)
      simpa [η, huv, hvw, huv.trans hvw, hne, sub_eq_zero] using around huv hvw hs
    exact antisymmetric_cocycle sorted (fun _ _ h => ite_eq_right h.not_gt) hu hv hw

end TwoRelators.Realization
