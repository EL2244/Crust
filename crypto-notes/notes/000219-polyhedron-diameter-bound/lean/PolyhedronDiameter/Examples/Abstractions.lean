import PolyhedronDiameter.Definitions.Abstractions
import PolyhedronDiameter.Minors

/-!
# The hypotheses of Corollary 9.3 can be met

A sliding interval is a connected layer family, and the boundary of a simplex is a normal complex. A complex is normal if
all its links have connected dual graphs, which is the usual definition. The hypotheses can also fail.
-/

namespace PolyhedronDiameter.Examples
open Finset SimpleGraph

/-- An interval of `d` symbols that slides along `k + d` of them is a connected layer family with `k + 1` terms. -/
theorem sliding_interval {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∃ ℒ : List (Family (Fin (k + d))), IsConnectedLayerFamily d ℒ ∧ ℒ.length = k + 1 := by
  obtain ⟨interval, mem⟩ : ∃ interval : ℕ → Finset (Fin (k + d)), ∀ i x, x ∈ interval i ↔ i ≤ x.1 ∧ x.1 < i + d :=
    ⟨fun i => {x | i ≤ x.1 ∧ x.1 < i + d}, by simp⟩
  refine ⟨(List.range (k + 1)).map fun i => {interval i},
    ⟨?_, by simp, fun _ term A hA => ?_, fun _ _ _ three A hA C hC => ?_⟩, by simp⟩
  · refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} hi _ lt => disjoint_singleton.2 fun same => ?_)
    rw [List.mem_range] at hi
    have first := (mem i ⟨i, by omega⟩).2 ⟨le_rfl, Nat.lt_add_of_pos_right hd⟩
    exact lt.not_ge ((mem j _).1 (same ▸ first)).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 term
    rw [List.mem_range] at hi
    rw [mem_singleton.1 hA]
    refine card_eq_of_bijective (fun s hs => ⟨i + s, by omega⟩) (fun x hx => ?_) (by simp [mem]) (by simp)
    rw [mem] at hx
    exact ⟨x - i, by omega, Fin.ext (Nat.add_sub_cancel' hx.1)⟩
  · obtain ⟨i, j, l, order, rfl, rfl, rfl⟩ := three_of_map three
    have increasing : (i < j ∧ i < l) ∧ j < l := by simpa using List.pairwise_lt_range.sublist order
    refine ⟨_, mem_singleton_self _, fun x hx => ?_⟩
    simp only [mem_singleton.1 hA, mem_singleton.1 hC, mem_inter, mem] at hx ⊢
    omega

/-- A symbol may not leave and come back. -/
theorem not_connected_layer_family :
    ¬IsConnectedLayerFamily 2 ([{{0, 1}}, {{1, 2}}, {{0, 2}}] : List (Family (Fin 3))) := fun family =>
  absurd (family.between _ _ _ (.refl _) {0, 1} (by decide) {0, 2} (by decide)) (by decide)

/-- The boundary of the simplex with `d + 1` vertices. -/
def boundary (d : ℕ) : Finset (Finset (Fin (d + 1))) := {T | #T ≤ d}

theorem boundary_normal (d : ℕ) : IsComplex (boundary d) ∧ IsPure (boundary d) d ∧ IsNormal (boundary d) := by
  have mem {T} : T ∈ boundary d ↔ #T ≤ d := by simp [boundary]
  have pure : IsPure (boundary d) d := fun T maximal => by
    obtain ⟨U, le, size⟩ := exists_superset_card_eq (mem.1 maximal.1) (by simp)
    rwa [maximal.eq_of_le (mem.2 size.le) le]
  refine ⟨⟨mem.2 d.zero_le, fun _ _ le hT => mem.2 ((card_le_card le).trans (mem.1 hT))⟩, pure, fun S T => ?_⟩
  obtain rfl | ne := eq_or_ne S T
  · exact ⟨.nil, fun _ hU => List.mem_singleton.1 hU ▸ inter_subset_left⟩
  -- Any two different maximal faces are adjacent.
  have some : 0 < #(S.1 \ T.1) := card_pos.2 (sdiff_nonempty.2 fun le => ne (Subtype.ext (Maximal.eq_of_le S.2 T.2.1 le)))
  have total := (card_sdiff_add_card S.1 T.1).trans_le (card_le_univ _)
  rw [pure T T.2, Fintype.card_fin] at total
  have edge : (dualGraph (boundary d)).Adj S T := ⟨ne, .inl (by omega)⟩
  refine ⟨.cons edge .nil, fun U hU => ?_⟩
  obtain rfl | rfl := List.mem_pair.1 hU
  exacts [inter_subset_left, inter_subset_right]

/-- If the dual graph of every link is connected, then the complex is normal. The link of the empty face is the complex
itself. -/
theorem isNormal_of_links {V : Type*} [Fintype V] [DecidableEq V] {K : Family V} (hK : IsComplex K)
    (links : ∀ T ∈ K, (dualGraph (link K T)).Preconnected) : IsNormal K := by
  intro u v
  obtain ⟨T, e⟩ : ∃ T, T = u.1 ∩ v.1 := ⟨_, rfl⟩
  have inU : T ⊆ u.1 := e ▸ inter_subset_left
  have inV : T ⊆ v.1 := e ▸ inter_subset_right
  have down {W} (hW : Maximal (· ∈ K) W) (le : T ⊆ W) : Maximal (· ∈ link K T) (W \ T) := by
    refine ⟨mem_link.2 ⟨sdiff_disjoint, by rw [sdiff_union_of_subset le]; exact hW.1⟩, fun U hU le' => ?_⟩
    have := hW.2 (mem_link.1 hU).2 ((sdiff_union_of_subset le).ge.trans (union_subset_union le' Subset.rfl))
    exact subset_sdiff.2 ⟨subset_union_left.trans this, (mem_link.1 hU).1⟩
  have same (A B : {U | Maximal (· ∈ link K T) U}) : (A.1 ∪ T) \ (B.1 ∪ T) = A.1 \ B.1 := by
    have := disjoint_left.1 (mem_link.1 A.2.1).1
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  let up : dualGraph (link K T) →g dualGraph K :=
    ⟨fun U => ⟨U.1 ∪ T, maximal_of_link U.2⟩, fun {A B} edge => ⟨fun eq => ?_, by simpa only [same] using edge.2⟩⟩
  · obtain ⟨p⟩ := links T (hK.subset_mem inU u.2.1) ⟨_, down u.2 inU⟩ ⟨_, down v.2 inV⟩
    refine ⟨(p.map up).copy (Subtype.ext (sdiff_union_of_subset inU)) (Subtype.ext (sdiff_union_of_subset inV)), fun w hw => ?_⟩
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
    obtain ⟨U, -, rfl⟩ := hw
    exact e ▸ subset_union_right
  · have eq : A.1 ∪ T = B.1 ∪ T := congrArg Subtype.val eq
    simpa [← same, eq] using edge.2

/-- A strip of four triangles whose two ends are pinched together at the vertex 0. -/
def pinched : Family (Fin 5) := ({{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 0}} : Family (Fin 5)).biUnion powerset

theorem maximal_pinched : ∀ T, Maximal (· ∈ pinched) T ↔ T ∈ ({{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 0}} : Family (Fin 5)) := by
  unfold Maximal
  decide +kernel

/-- A connected dual graph is not enough. -/
theorem pinched_not_normal : IsComplex pinched ∧ IsPure pinched 3 ∧ (dualGraph pinched).Connected ∧ ¬IsNormal pinched := by
  have lower : ∀ S T : Finset (Fin 5), T ⊆ S → S ∈ pinched → T ∈ pinched := by decide +kernel
  let a : {T | Maximal (· ∈ pinched) T} := ⟨{0, 1, 2}, (maximal_pinched _).2 (by decide)⟩
  let b : {T | Maximal (· ∈ pinched) T} := ⟨{1, 2, 3}, (maximal_pinched _).2 (by decide)⟩
  let c : {T | Maximal (· ∈ pinched) T} := ⟨{2, 3, 4}, (maximal_pinched _).2 (by decide)⟩
  let d : {T | Maximal (· ∈ pinched) T} := ⟨{3, 4, 0}, (maximal_pinched _).2 (by decide)⟩
  have all (T : {T | Maximal (· ∈ pinched) T}) : T = a ∨ T = b ∨ T = c ∨ T = d := by
    simpa [Subtype.ext_iff, a, b, c, d] using (maximal_pinched _).1 T.2
  refine ⟨⟨by decide +kernel, lower⟩, fun T hT => ?_, ?_, fun normal => ?_⟩
  · rcases all ⟨T, hT⟩ with e | e | e | e <;> exact (congrArg (#·.1) e).trans rfl
  · have ab : (dualGraph pinched).Adj a b := ⟨by decide, .inl (by decide)⟩
    have bc : (dualGraph pinched).Adj b c := ⟨by decide, .inl (by decide)⟩
    have cd : (dualGraph pinched).Adj c d := ⟨by decide, .inl (by decide)⟩
    refine (connected_iff_exists_forall_reachable _).2 ⟨a, fun T => ?_⟩
    rcases all T with rfl | rfl | rfl | rfl
    exacts [.refl _, ab.reachable, ab.reachable.trans bc.reachable, (ab.reachable.trans bc.reachable).trans cd.reachable]
  · -- The only other triangle at 0 is not next to the first one.
    obtain ⟨p, inside⟩ := normal a d
    obtain ⟨T, edge, q, rfl⟩ := p.exists_eq_cons_of_ne (by decide)
    have zero := inside T (List.mem_cons_of_mem _ q.start_mem_support)
    rcases all T with rfl | rfl | rfl | rfl
    exacts [edge.ne rfl, absurd zero (by decide), absurd zero (by decide), absurd edge.2 (by decide)]

end PolyhedronDiameter.Examples
