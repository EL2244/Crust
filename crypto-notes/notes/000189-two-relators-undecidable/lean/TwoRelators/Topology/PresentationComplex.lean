import Shared.Complexity.Computability.Search
import TwoRelators.Groups.FinitelyPresented
import TwoRelators.Topology.PresentationComplex.Acyclic
import TwoRelators.Topology.PresentationComplex.Discs
import TwoRelators.Topology.PresentationComplex.Rose

/-!
# The presentation complex, triangulated

We start from a rose with one circle for each generator, and attach one disc for each relator. The cocycles of the result,
up to coboundaries, are the solutions of the relators, so its fundamental group is the presented group. A balanced
presentation has Euler characteristic one, and so its complex is acyclic if the group is perfect.
-/

noncomputable section

namespace TwoRelators

open Triangulation Complexity
open FreeGroup (evalWord)

variable {G : Type} [Group G] {k : ℕ} {R : List (Word k)} {c : ℕ → ℕ → G}

/-- The triangulated presentation complex. -/
def presentationComplex (R : List (Word k)) : FiniteComplex :=
  R.foldr (fun r K => attachDisc K (relatorLoop r)) (rose k)

namespace presentationComplex

theorem rose_subset : ∀ R : List (Word k), (rose k).faces ⊆ (presentationComplex R).faces
  | [] => subset_rfl
  | _ :: R => (rose_subset R).trans subset_attachDisc

variable (hk : 0 < k)
include hk

theorem isLoop (R : List (Word k)) (r : Word k) : IsLoop (presentationComplex R) (relatorLoop r) :=
  (isLoop_relatorLoop hk r).mono (rose_subset R)

theorem card_le : ∀ R : List (Word k), ∀ s ∈ (presentationComplex R).faces, s.card ≤ 3
  | [] => fun _ hs => (card_le_of_mem_rose hs).trans (by omega)
  | r :: R => (hasDimension_attachDisc (isLoop hk R r) (card_le R)).1

theorem isConnectedTo : ∀ R : List (Word k), (presentationComplex R).IsConnectedTo 0
  | [] => isConnectedTo_rose hk
  | r :: R => isConnectedTo_attachDisc (isConnectedTo R) (isLoop hk R r)

theorem eulerCharacteristic_le : ∀ R : List (Word k), eulerCharacteristic (presentationComplex R) ≤ 1 - k + R.length
  | [] => (eulerCharacteristic_rose k).trans (by simp)
  | r :: R => (eulerCharacteristic_attachDisc (isLoop hk R r)).trans <| by
    have := eulerCharacteristic_le R
    rw [List.length_cons]
    omega

/-- The holonomies of a cocycle around the circles satisfy the relators. -/
theorem relators_hold (hc : (presentationComplex R).IsCocycle c) : ∀ r ∈ R, evalWord (around c) r = 1 := by
  induction R with
  | nil => simp
  | cons r R ih =>
    rw [List.forall_mem_cons, ← holonomy_relatorLoop hk (cocycle_restrict hc (rose_subset _))]
    exact ⟨holonomy_eq_one (isLoop hk R r) hc, ih (cocycle_restrict hc subset_attachDisc)⟩

/-- Every solution of the relators comes from a cocycle. -/
theorem exists_cocycle {x : Fin k → G} (hx : ∀ r ∈ R, evalWord x r = 1) :
    ∃ c, (presentationComplex R).IsCocycle c ∧ around c = x := by
  induction R with
  | nil => exact exists_cocycle_rose x
  | cons r R ih =>
    obtain ⟨hr, hR⟩ := List.forall_mem_cons.1 hx
    obtain ⟨c, hc, rfl⟩ := ih hR
    rw [← holonomy_relatorLoop hk (cocycle_restrict hc (rose_subset R))] at hr
    obtain ⟨c', hc', same⟩ := exists_extension (isLoop hk R r) hc hr
    have same' (u v) (h : {u, v} ∈ (rose k).faces) := same u v (rose_subset R h)
    exact ⟨c', hc', funext fun g => by simp [around, same', petal_mem g.2]⟩

/-- A cocycle is a coboundary if and only if its solution of the relators is the trivial one. -/
theorem isCoboundary_iff (hc : (presentationComplex R).IsCocycle c) :
    (presentationComplex R).IsCoboundary c ↔ ∀ g : Fin k, around c g = 1 := by
  induction R with
  | nil => exact isCoboundary_rose_iff hc
  | cons r R ih =>
    rw [← ih (cocycle_restrict hc subset_attachDisc)]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, fun u v h => hb u v (subset_attachDisc h)⟩, isCoboundary_attachDisc (isLoop hk R r) hc⟩

end presentationComplex

open presentationComplex

theorem presentationComplex_hasDimension (hk : 0 < k) (hR : R ≠ []) : (presentationComplex R).HasDimension 2 := by
  obtain ⟨r, R, rfl⟩ := List.exists_cons_of_ne_nil hR
  exact hasDimension_attachDisc (isLoop hk R r) (card_le hk R)

/-- **The complex is simply connected if and only if the presented group is trivial.** -/
theorem presentationComplex_trivial_iff (hk : 0 < k) (R : List (Word k)) :
    (presentationComplex R).HasTrivialEdgePathGroups ↔ Subsingleton (Presented R) := by
  rw [subsingleton_iff_generators]
  refine ⟨fun h => ?_, fun h G _ c hc => (isCoboundary_iff hk hc).2 fun g => ?_⟩
  · obtain ⟨c, hc, generators⟩ := exists_cocycle (R := R) hk fun _ => Presented.relator
    exact generators ▸ (isCoboundary_iff hk hc).1 (h _ c hc)
  · simpa using congrArg (Presented.toGroup (relators_hold hk hc)) (h g)

/-- **The complex of a balanced presentation of a perfect group is acyclic.** -/
theorem presentationComplex_isAcyclic (hk : 0 < k) (balanced : R.length = k) (perfect : Group.IsPerfect (Presented R)) :
    (presentationComplex R).IsAcyclic := by
  refine isAcyclic_of_eulerCharacteristic (card_le hk R) (isConnectedTo hk R)
    (fun G _ c hc => (isCoboundary_iff hk hc).2 fun g => ?_) (by simpa [balanced] using eulerCharacteristic_le hk R)
  simpa using Abelianization.commutator_subset_ker (Presented.toGroup (relators_hold hk hc))
    (Group.IsPerfect.mem_commutator (g := PresentedGroup.of g))

/-- The complex of a balanced presentation is acyclic only if the group is perfect. -/
theorem presentationComplex_isAcyclic_iff (hk : 0 < k) (balanced : R.length = k) :
    (presentationComplex R).IsAcyclic ↔ Group.IsPerfect (Presented R) := by
  refine ⟨fun h => ?_, presentationComplex_isAcyclic hk balanced⟩
  obtain ⟨c, hc, generators⟩ := exists_cocycle (R := R) (x := fun i => Abelianization.of (.of i : Presented R)) hk
    fun r hr => by rw [← FreeGroup.map_evalWord, Presented.relator hr, map_one]
  have := (isCoboundary_iff hk hc).1 (hasTrivialH₁_of_isAcyclic (card_le hk R) h _ c hc)
  rw [Group.isPerfect_def, ← Abelianization.ker_of, Subgroup.eq_top_iff']
  exact PresentedGroup.generated_by _ _ fun i => (congrFun generators i).symm.trans (this i)

/-- In an acyclic presentation complex, every face lies in a triangle. -/
theorem presentationComplex_pure (hk : 0 < k) (acyclic : (presentationComplex R).IsAcyclic) :
    ∀ s ∈ (presentationComplex R).faces, ∃ t ∈ (presentationComplex R).faces, s ⊆ t ∧ t.card = 3 := by
  have discs (R : List (Word k)) : ∀ s ∈ (presentationComplex R).faces,
      s ∈ (rose k).faces ∨ ∃ t ∈ (presentationComplex R).faces, s ⊆ t ∧ t.card = 3 := by
    induction R with
    | nil => exact fun _ => .inl
    | cons r R ih =>
      intro s hs
      obtain hs | ⟨-, i, hi, t, ht, sub⟩ := (mem_attachDisc (K := presentationComplex R)).1 hs
      · exact (ih s hs).imp_right fun ⟨t, ht, h⟩ => ⟨t, subset_attachDisc ht, h⟩
      have := sector_vertices (isLoop hk R r) hi
      have three : t.card = 3 := by
        simp only [sector, Finset.mem_insert, Finset.mem_singleton] at ht
        obtain rfl | rfl | rfl := ht <;> exact Finset.card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩
      exact .inr ⟨t, mem_attachDisc.2 (.inr ⟨Finset.card_pos.1 (by omega), i, hi, t, ht, subset_rfl⟩), sub, three⟩
  refine fun s hs => (discs R s hs).elim (fun hs => ?_) id
  -- Each circle of the rose is a cycle. The chain that it bounds has a triangle on each of its edges.
  obtain ⟨-, g, hg, h⟩ := mem_rose.1 hs
  obtain ⟨first, second, third⟩ := petal_mem hg
  rw [Finset.pair_comm (2 * g + 2)] at h third
  obtain ⟨c, hc, e⟩ := acyclic (boundary (.single {0, 2 * g + 1, 2 * g + 2} 1)) (by
    rw [boundary_triangle (by omega) (by omega)]
    exact add_mem (sub_mem (single_mem_chains (rose_subset R second)) (single_mem_chains (rose_subset R third)))
      (single_mem_chains (rose_subset R first))) (boundary_boundary _)
  rw [boundary_triangle (by omega) (by omega)] at e
  have edge {u v : ℕ} (ne : u ≠ v) (sub : s ⊆ {u, v}) (h : boundary c {u, v} ≠ 0) :
      ∃ t ∈ (presentationComplex R).faces, s ⊆ t ∧ t.card = 3 :=
    have ⟨t, ht, sub', card⟩ := exists_coface hc h
    ⟨t, ht, sub.trans sub', by rw [card, Finset.card_pair ne]⟩
  have distinct {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∨ b ≠ c ∧ b ≠ d) : ({a, b} : Finset ℕ) ≠ {c, d} := fun e => by
    have := (Finset.ext_iff.1 e a).1 (by simp)
    have := (Finset.ext_iff.1 e b).1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at *
    omega
  obtain h | h | h := h <;> refine edge (by omega) h ?_ <;> simp [e, distinct]

/-! ## Computing it -/

@[computable] theorem Triangulation.ctime_biUnion {α ι β : Type} [Coded ι] [Coded β] [DecidableEq β] {e : α → Tree}
    {s : α → Finset ι} {f : α → ι → Finset β} (hs : CTime e s) (hf : CTime (ext e fun _ => ι) fun p => f p.1 p.2) :
    CTime e fun a => (s a).biUnion (f a) :=
  CTime.congr (f := fun a => ((sorted (s a)).flatMap fun i => sorted (f a i)).toFinset) (by computable)
    fun a => by ext; simp

/-- **An algorithm lists the faces of the complex.** -/
theorem presentationComplex_computable (k : ℕ) :
    TuringComputable fun R : List (Word k) => (presentationComplex R).finite.toFinset := by
  let : Coded FiniteComplex := .comap faceFinset fun _ _ h => FiniteComplex.ext (Set.Finite.toFinset_inj.1 h)
  show TuringComputable (presentationComplex (k := k))
  have faces : TuringComputable faceFinset := CTime.computable (CTime.self (α := FiniteComplex))
  have generate : TuringComputable generatedBy := show TuringComputable fun T => faceFinset (generatedBy T) from
    .congr (f := fun T : Finset (Finset ℕ) => (T.biUnion Finset.powerset).filter (0 < ·.card)) (by computable)
      fun T => by ext; simp [mem_generatedBy, and_comm]
  have attach : TuringComputable fun p : FiniteComplex × List ℕ => attachDisc p.1 p.2 := by
    unfold attachDisc sector Triangulation.ring centre vertex
    computable
  have loop : TuringComputable (relatorLoop (k := k)) := by
    unfold relatorLoop wordPath
    computable
  unfold presentationComplex
  computable

end TwoRelators
