import QuantumSponge.Filing.Trees

/-! # Filing a database by paths

This is the main idea. In a database, a state of the tree is written twice: as an output, and inside the next input. Filed
under the path that leads to it, it is written once. Nothing is lost. -/

noncomputable section
namespace QuantumSponge.Setting
open Finset Shared.Quantum Classical
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G)

/-- The states of some paths, and the entries off the tree. -/
abbrev Table : Type := (S.paths → Option X) × Finset (Ω × X)

/-- Each state of the tree goes to the path that reaches it, and the entries off the tree are set aside. -/
def file (I : Finset (Ω × X)) : S.Table :=
  (fun p => if h : ∃ s, S.Reaches I p s then some h.choose else none, I.filter fun e => ¬S.OnTree I e.1)

/-- The state that a table gives to a path. -/
def stateOf (σ : S.paths → Option X) (p : List M) : Option X := if p = [] then some S.iv else S.extend none σ p

/-- The path is in the tree of the table, or is its root. -/
def Has (σ : S.paths → Option X) (p : List M) : Prop := ∃ s, S.stateOf σ p = some s

def PrefixClosed (T : List M → Prop) : Prop := ∀ p m, T (p ++ [m]) → T p

def Childless (T : List M → Prop) (p : List M) : Prop := ∀ m, ¬T (p ++ [m])

/-- The number of nonempty paths in `T`. -/
def count (T : List M → Prop) : ℕ := #(S.paths.filter T)

variable {S} {I J : Finset (Ω × X)} {σ σ' : S.paths → Option X} {p : List M} {m : M} {s w : X} {x : Ω}

theorem extend_coe {α : Type} (blank : α) (f : S.paths → α) (p : S.paths) : S.extend blank f p = f p := dite_eq_left p.2

theorem extend_eq_some {α : Type} {f : S.paths → Option α} {a : α} :
    S.extend none f p = some a ↔ ∃ h : p ∈ S.paths, f ⟨p, h⟩ = some a := by
  by_cases h : p ∈ S.paths <;> simp [extend, h]

theorem stateOf_coe (p : S.paths) : S.stateOf σ p = σ p := (ite_eq_right (ne_nil_of_mem p.2)).trans (extend_coe _ _ p)

theorem has_nil : S.Has σ [] := ⟨S.iv, ite_eq_left rfl⟩

theorem has_coe {p : S.paths} : S.Has σ p ↔ σ p ≠ none := by rw [Has, stateOf_coe, Option.ne_none_iff_exists']

theorem Has.mem (h : S.Has σ p) (ne : p ≠ []) : p ∈ S.paths := by
  obtain ⟨s, hs⟩ := h
  rw [stateOf, ite_eq_right ne] at hs
  exact (extend_eq_some.1 hs).1

theorem has_congr (h : ∀ hp : p ∈ S.paths, σ ⟨p, hp⟩ = none ↔ σ' ⟨p, hp⟩ = none) : S.Has σ p ↔ S.Has σ' p := by
  by_cases hp : p ∈ S.paths
  · exact (has_coe (p := ⟨p, hp⟩)).trans ((not_congr (h hp)).trans (has_coe (p := ⟨p, hp⟩)).symm)
  · simp [Has, stateOf, extend, hp]

theorem stateOf_file (hI : S.prim.IsDatabase I) : S.stateOf (S.file I).1 p = some s ↔ S.Reaches I p s := by
  by_cases root : p = []
  · simp [stateOf, root, reaches_nil, eq_comm]
  rw [stateOf, ite_eq_right root, extend_eq_some]
  constructor
  · rintro ⟨hp, h⟩
    by_cases ex : ∃ s, S.Reaches I p s
    · exact Option.some.inj ((dite_eq_left ex).symm.trans h) ▸ ex.choose_spec
    · cases (dite_eq_right ex).symm.trans h
  · intro h
    have ex : ∃ s, S.Reaches I p s := ⟨s, h⟩
    exact ⟨h.mem.resolve_left root, (dite_eq_left ex).trans (congrArg some (ex.choose_spec.unique hI h))⟩

theorem file_eq_some (hI : S.prim.IsDatabase I) {p : S.paths} : (S.file I).1 p = some s ↔ S.Reaches I p s := by
  rw [← stateOf_file hI, stateOf_coe]

theorem has_file (hI : S.prim.IsDatabase I) : S.Has (S.file I).1 p ↔ ∃ s, S.Reaches I p s := exists_congr fun _ => stateOf_file hI

theorem mem_file {e : Ω × X} : e ∈ (S.file I).2 ↔ e ∈ I ∧ ¬S.OnTree I e.1 := mem_filter

theorem file_subset : (S.file I).2 ⊆ I := fun _ h => (mem_file.1 h).1

theorem prefixClosed_file (hI : S.prim.IsDatabase I) : PrefixClosed (S.Has (S.file I).1) := fun p m h => by
  obtain ⟨_, h⟩ := (has_file hI).1 h
  obtain ⟨_, ⟨-, s, hs, -⟩, -⟩ := reaches_snoc.1 h
  exact (has_file hI).2 ⟨s, hs⟩

/-- The table determines the database. -/
theorem file_injective (hI : S.prim.IsDatabase I) (hJ : S.prim.IsDatabase J) (e : S.file I = S.file J) : I = J := by
  suffices half : ∀ {I J}, S.prim.IsDatabase I → S.prim.IsDatabase J → S.file I = S.file J → I ⊆ J from
    Subset.antisymm (half hI hJ e) (half hJ hI e.symm)
  rintro I J hI hJ e ⟨x, w⟩ mem
  have same {p s} (h : S.Reaches I p s) : S.Reaches J p s := by rwa [← stateOf_file hJ, ← e, stateOf_file hI]
  by_cases on : S.OnTree I x
  · obtain ⟨p, m, hp, s, hs, rfl⟩ := on
    obtain ⟨x, hx, mem'⟩ := reaches_snoc.1 (same (.snoc hs hp mem))
    rwa [hx.input_unique hJ ⟨hp, s, same hs, rfl⟩] at mem'
  · exact file_subset (S := S) (e ▸ mem_file.2 ⟨mem, on⟩)

/-- |T(I)| + |U(I)| = |I|. -/
theorem Good.card_file (hI : S.Good I) : S.count (S.Has (S.file I).1) + #(S.file I).2 = #I := by
  have db := hI.isDatabase
  have edges (e) (he : e ∈ I.filter fun e => S.OnTree I e.1) : ∃ p m, S.Leads I p m e.1 := by rw [mem_filter] at he; exact he.2
  choose p m leads using edges
  have reached (e he) : S.Reaches I (p e he ++ [m e he]) e.2 := reaches_snoc.2 ⟨_, leads e he, (mem_filter.1 he).1⟩
  rw [← card_filter_add_card_filter_not (s := I) fun e => S.OnTree I e.1]
  refine congrArg (· + #(S.file I).2) (card_bij (fun e he => p e he ++ [m e he]) (fun e he => ?_) (fun e he e' he' same => ?_)
    fun q hq => ?_).symm
  · exact mem_filter.2 ⟨(leads e he).1, (has_file db).2 ⟨_, reached e he⟩⟩
  · obtain ⟨hp, hm⟩ := List.append_inj' same rfl
    refine Prod.ext ((leads e he).input_unique db ?_) ((reached e he).unique db ?_)
    · rw [hp, List.head_eq_of_cons_eq hm]; exact leads e' he'
    · rw [hp, hm]; exact reached e' he'
  · obtain ⟨w, hw⟩ := (has_file db).1 (mem_filter.1 hq).2
    cases hw with
    | nil => exact (S.nil_notMem (mem_filter.1 hq).1).elim
    | @snoc p₀ s m₀ _ hs hp mem =>
      have he : (S.input s m₀, w) ∈ I.filter fun e => S.OnTree I e.1 := mem_filter.2 ⟨mem, _, _, hp, _, hs, rfl⟩
      obtain ⟨e₁, e₂⟩ := hI.edge_unique (leads _ he) ⟨hp, _, hs, rfl⟩
      exact ⟨_, he, by simp only [e₁, e₂]⟩

/-- A tree that is not inside `T` has a leaf outside `T`. -/
theorem exists_leaf {T : List M → Prop} (hT : PrefixClosed T) (hp : p ∈ S.paths) (has : S.Has σ p) (out : ¬T p) :
    ∃ q : S.paths, S.Has σ q ∧ ¬T q ∧ Childless (S.Has σ) q := by
  obtain ⟨q, hq, longest⟩ := (S.paths.filter fun q => S.Has σ q ∧ ¬T q).exists_max_image List.length ⟨p, mem_filter.2 ⟨hp, has, out⟩⟩
  obtain ⟨hq, has, out⟩ := mem_filter.1 hq
  refine ⟨⟨q, hq⟩, has, out, fun m child => ?_⟩
  have := longest (q ++ [m]) (mem_filter.2 ⟨child.mem (by simp), child, fun h => out (hT _ _ h)⟩)
  rw [List.length_append] at this
  exact Nat.not_succ_le_self _ this

end QuantumSponge.Setting
