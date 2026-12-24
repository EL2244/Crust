import QuantumSponge.Hashing.Growing
import QuantumSponge.Search

/-! # A call adds at most one record (Appendix B)

The path found is in the tree already. The answer touches one of its children, its parent, or one entry of the database. -/

noncomputable section
namespace QuantumSponge.Scheme
open Finset Function Shared.Quantum
variable {Φ Z M Ω G Msg : Type} {b : ℕ} {C : Scheme Φ Z M Ω G Msg b} {t : ℕ} {μ : Records M Ω G b} {z : Z} {p p' : List M}

theorem Fits.succ (h : C.Fits t μ) : C.Fits (t + 1) μ := ⟨h.1, h.2.imp fun _ h => ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩⟩

theorem found_mem {T : Finset (List M)} (blank : ∀ p, p ∉ T → μ.1 p = (0, none)) (found : C.found z μ = some p) : p = [] ∨ p ∈ T :=
  (Iteration.search_eq_some.1 found).holds.imp_right fun holds => by_contra fun out => by simp [blank p out] at holds

/-- The private database may change at the query point. -/
theorem Fits.update_database [DecidableEq Ω] (h : C.Fits t μ) {U : Finset (Ω × Word b)}
    (same : C.prim.forget z U = C.prim.forget z μ.2) : C.Fits (t + 1) (μ.1, U) := by
  obtain ⟨database, T, tree, blank, small⟩ := h
  have hU : C.prim.IsDatabase U := by rwa [← IdealOracle.isDatabase_forget (z := z), same, IdealOracle.isDatabase_forget]
  have rest : #(C.prim.forget z U) ≤ #μ.2 := same ▸ card_le_card (C.prim.forget_subset z μ.2)
  refine ⟨hU, T, tree, blank, ?_⟩
  show #T + #U ≤ _
  by_cases defined : C.prim.Defined z U
  · have := hU.card_forget defined; omega
  · rw [IdealOracle.forget_of_not_defined defined] at rest; omega

variable [DecidableEq M]

theorem Fits.update_prefix (h : C.Fits t μ) (found : C.found z μ = some p) (pre : p' <+: p) (ne : p' ≠ []) (c : Word b × Option G) :
    C.Fits t (update μ.1 p' c, μ.2) := by
  obtain ⟨database, T, tree, blank, small⟩ := h
  have mem := tree.prefix_mem ((found_mem blank found).resolve_left fun e => ne (List.prefix_nil.1 (e ▸ pre))) pre ne
  exact ⟨database, T, tree, fun q out => (update_of_ne (fun e : q = p' => out (e ▸ mem)) _ _).trans (blank q out), small⟩

theorem Fits.update_child (h : C.Fits t μ) (found : C.found z μ = some p) (inner : ¬C.Terminal p) (m : M) (c : Word b × Option G) :
    C.Fits (t + 1) (update μ.1 (p ++ [m]) c, μ.2) := by
  obtain ⟨database, T, tree, blank, small⟩ := h
  have parent {q a} (mem : q ++ [a] ∈ insert (p ++ [m]) T) : (q = [] ∨ q ∈ T) ∧ ¬C.Terminal q := by
    rcases mem_insert.1 mem with new | old
    · rw [(List.append_inj' new rfl).1]; exact ⟨found_mem blank found, inner⟩
    · exact ⟨tree.parent_mem old, tree.parent_not_terminal old⟩
  refine ⟨database, insert (p ++ [m]) T,
    ⟨by simp [tree.nil_notMem], fun mem => (parent mem).1.imp_right mem_insert_of_mem, fun mem => (parent mem).2⟩, fun q out => ?_, ?_⟩
  · rw [mem_insert, not_or] at out
    exact (update_of_ne out.1 _ _).trans (blank q out.2)
  · have := card_insert_le (p ++ [m]) T
    show _ + #μ.2 ≤ _
    omega

theorem Fits.update_source (h : C.Fits t μ) {y : Word b} {edge : List M × M} (route : C.edgeOf z y μ = some edge)
    (ne : Iteration.source (C.prim.point z) edge ≠ []) (c : Word b × Option G) :
    C.Fits (t + 1) (update μ.1 (Iteration.source (C.prim.point z) edge) c, μ.2) := by
  obtain ⟨p, found, follows⟩ := Option.bind_eq_some_iff.1 route
  rw [Iteration.edgeAt_eq_some] at follows
  generalize C.prim.point z = point at follows ne
  cases point with
  | inl x =>
    obtain ⟨rfl, -, inner⟩ := follows
    exact h.update_child found (by simpa using inner) edge.2 c
  | inr w => exact (h.update_prefix found ⟨_, follows.1⟩ ne c).succ

/-- A path whose registers can be written is short. -/
theorem mem_pathsUpTo_of_fits [Finite M] [Inhabited G] {L : ℕ} (h : ∀ c, C.Fits t (update μ.1 p c, μ.2)) (le : t ≤ L) : p ∈ C.pathsUpTo L :=
  by_contra fun out => by simpa using (h (0, some default)).blank le out

end QuantumSponge.Scheme
