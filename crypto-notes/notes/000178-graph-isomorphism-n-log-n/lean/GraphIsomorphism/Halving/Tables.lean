import GraphIsomorphism.Configurations.Queries
import Shared.Complexity.PermGroups.Homomorphisms
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Queries as tables

Before a query is handed on, its points are numbered and its colors are renamed, so that it has polynomial size (see
the end of Section 5.4). The new name of a color is the set of tuples that have it in the first configuration.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups

/-- Being a query does not depend on the names of the points or of the colors. -/
theorem IsQuery.transport {V W C C' : Type} [Fintype V] [Fintype W] {χ : List V → C} {ψ : List W → C'} (h : IsQuery χ)
    (φ : W ≃ V) (same : ∀ {u v}, u.length ≤ 7 → v.length ≤ 7 → (ψ u = ψ v ↔ χ (u.map φ) = χ (v.map φ))) :
    IsQuery ψ := by
  have len {u : List W} (le : u.length ≤ 7) : (u.map φ).length ≤ 7 := by simpa using le
  have zip {u v : List W} {p} (hp : p ∈ u.zip v) : Prod.map φ φ p ∈ (u.map φ).zip (v.map φ) := by
    rw [List.zip_map]
    exact List.mem_map_of_mem hp
  refine ⟨⟨fun hu hv eq => ?_, fun hu hv eq p hp q hq => ?_, fun hu hv eq z sub le => ?_, fun {u v} hu hv eq c => ?_⟩,
    fun u v hu hv _ _ le eq => ?_, fun alike => h.differ fun u v hu hv _ _ le eq => ?_⟩
  · simpa using h.coherent.length_eq (len hu) (len hv) ((same hu hv).1 eq)
  · simpa using h.coherent.eq_iff (len hu) (len hv) ((same hu hv).1 eq) _ (zip hp) _ (zip hq)
  · rw [same (by simpa using le) (by simpa using le)]
    simpa [Function.comp_def] using h.coherent.rearrange (len hu) (len hv) ((same hu hv).1 eq) (z.map (Prod.map φ φ))
      (List.forall_mem_map.2 fun _ hp => zip (sub hp)) (by simpa using le)
  · have set {s : List W} (hs : s.length < 7) {w : List W} (hw : w.length ≤ 7) :
        {a | ψ (a :: s) = ψ w}.ncard = {a | χ (a :: s.map φ) = χ (w.map φ)}.ncard := by
      rw [← Set.ncard_image_of_injective _ φ.injective]
      exact congrArg _ <| Set.ext <| φ.surjective.forall.2 fun a =>
        φ.injective.mem_set_image.trans (same (u := a :: s) hs hw)
    by_cases ex : ∃ w, w.length ≤ 7 ∧ ψ w = c
    · obtain ⟨w, hw, rfl⟩ := ex
      rw [set hu hw, set hv hw]
      exact h.coherent.ncard_eq (by simpa using hu) (by simpa using hv) ((same hu.le hv.le).1 eq) _
    · exact congrArg _ (Set.ext fun a => iff_of_false (fun e => ex ⟨a :: u, hu, e⟩) fun e => ex ⟨a :: v, hv, e⟩)
  · exact (same (by omega) (by omega)).2 (h.alike _ _ (hu.map φ.injective) (hv.map φ.injective) (by simp) (by simp)
      (by simpa using le) (by simpa using eq))
  · simpa using (same (by simp; omega) (by simp; omega)).1 (alike _ _ (hu.map φ.symm.injective)
      (hv.map φ.symm.injective) (by simp) (by simp) (by simpa using le) (by simpa using eq))

/-- A tuple of length at most 7, padded with blanks. -/
abbrev Padded (m : ℕ) : Type := Fin 7 → Option (Fin m)

/-- A coloring of the padded tuples. A color is named by a set of tuples. -/
abbrev Table (m : ℕ) : Type := Padded m → Finset (Padded m)

instance (m : ℕ) : Coded (Table m) := inferInstance

/-- A number of points, and the tables of two colorings. -/
abbrev Query : Type := Σ m : ℕ, Table m × Table m

namespace Query

/-- The coloring that a table stands for. -/
def color {m : ℕ} (table : Table m) (u : List (Fin m)) : Finset (Padded m) := table fun i => u[i.1]?

/-- The query keeps its promise and has at most `t` points. -/
def Valid (t : ℕ) (q : Query) : Prop := IsQuery (color q.2.1) ∧ q.1 ≤ t

/-- The answer to a query. -/
def answer (q : Query) : Set (Perm (Fin q.1)) := configIsos 7 (color q.2.1) (color q.2.2)

theorem unpad {X : Type} (n : ℕ) {u : List X} (le : u.length ≤ n) :
    (List.ofFn fun i : Fin n => u[i.1]?).filterMap (fun o => o) = u := by
  induction n generalizing u with
  | zero => simpa using le
  | succ n ih =>
    obtain _ | ⟨a, u⟩ := u
    · simp [List.mem_ofFn]
    · rw [List.ofFn_succ]
      exact congrArg (a :: ·) (ih (Nat.le_of_succ_le_succ le))

end Query

variable {α : Type} {O : α → Oracle} {e : α → Tree} {m t price : α → ℕ}

theorem listed_padded (hm : PTime e m) : Listed e fun a => Padded (m a) := .piConst _ (Listed.fin hm).option

theorem bounded_tables (hm : PTime e m) : Bounded e fun a => Table (m a) × Table (m a) := by
  have := listed_padded hm
  polytime

/-- It is enough to answer queries that are given by tables. -/
theorem Answers.of_tables (h : Computes (fun p => O p.1.1) (sub (ext e fun _ => Query) fun p => p.2.Valid (t p.1))
    (fun p => price p.1.1) fun p => p.1.2.answer) : Answers O e t price := by
  intro α' e' π hπ V C _ _ _ _ χ χ' hV hχ hχ' query le
  classical
  obtain ⟨φ, -, hφ⟩ := hV.exists_equivFin
  have hm := PTime.fintypeCard hV
  have tuples := listed_padded hm
  -- Write down the two tables.
  let read (a) (s : Padded (Fintype.card (V a))) : List (V a) :=
    ((List.ofFn s).filterMap fun o => o).map fun i => (φ a).symm i
  have hread : PTime (ext e' fun a => Padded (Fintype.card (V a))) fun p => read p.1 p.2 := by
    have : PTime (ext e' fun a => Fin (Fintype.card (V a))) fun p => (φ p.1).symm p.2 := PTime.unlam hφ
    polytime
  let table (a) (z : List (V a) → C a) (s : Padded (Fintype.card (V a))) : Finset (Padded (Fintype.card (V a))) :=
    {s' | χ a (read a s') = z (read a s)}
  have same (a z) {u v : List (Fin (Fintype.card (V a)))} (hu : u.length ≤ 7) (hv : v.length ≤ 7) :
      Query.color (table a z) u = Query.color (table a (χ a)) v ↔ z (u.map (φ a).symm) = χ a (v.map (φ a).symm) := by
    simp only [Query.color, table, Finset.ext_iff, Finset.mem_filter_univ, read, Query.unpad 7 hu, Query.unpad 7 hv]
    refine ⟨fun h => ?_, fun eq _ => by rw [← eq]⟩
    have := h fun i => v[i.1]?
    rw [Query.unpad 7 hv] at this
    exact (this.2 rfl).symm
  have tables : PTime e' fun a => (table a (χ a), table a (χ' a)) := by polytime
  -- Ask the query, and undo the numbering in its answer.
  let q (a) : Query := ⟨Fintype.card (V a), table a (χ a), table a (χ' a)⟩
  have answered : Computes (fun a => O (π a)) e' (fun a => price (π a)) fun a => (q a).answer :=
    h.pull (fun a => ⟨⟨π a, q a⟩, (query a).transport (φ a).symm (same a _), le a⟩) (hπ.node (PTree.node hm tables))
  refine answered.finish fun e'' he answer => ?_
  have back : PTime e'' fun a => (φ a).symm := PTree.pull hφ id he
  refine (PTime.permCongrCoset back answer fun _ => isCoset_configIsos ..).congr fun a => Set.ext fun g => ?_
  obtain ⟨g, rfl⟩ := (φ a).symm.permCongr.surjective g
  refine Iff.trans ?_ (φ a).symm.permCongr.injective.mem_set_image.symm
  refine (List.map_surjective_iff.2 (φ a).symm.surjective).forall.trans (forall_congr' fun u => ?_)
  rw [List.length_map]
  refine imp_congr_right fun hu => Iff.trans ?_ (same a (χ' a) (by simpa using hu) hu).symm
  simp only [List.map_map, Function.comp_def, permCongr_apply, symm_symm, apply_symm_apply]
  rfl

/-- A query on at most `t` points has polynomial size. -/
theorem Query.small (ht : PTime e t) : Small e fun a => Query.Valid (t a) := by
  have : Bounded e fun a => Σ m : Fin (t a + 1), Table m × Table m :=
    .sigma (.fin ht.succ) (bounded_tables (by polytime))
  exact this.of_codes (fun _ q => ⟨⟨q.1.1, Nat.lt_succ_of_le q.2.2⟩, q.1.2⟩) fun _ _ => rfl

/-- So has its answer. -/
theorem Query.psize_answer (ht : PTime e t) :
    PSize (fun p : With fun a => Query.Valid (t a) => e p.1.1) fun p => p.1.2.answer := by
  obtain ⟨b, hb, le⟩ : Bounded e fun a => Σ m : Fin (t a + 1), {C : Set (Perm (Fin m)) // IsCoset C} :=
    .sigma (.fin ht.succ) (.cosets (.fin (by polytime)))
  exact (hb.pull (fun p : With fun a => Query.Valid (t a) => p.1.1) .self).of_le fun p =>
    le_trans (Nat.le_succ_of_le (Nat.le_add_left ..))
      (le _ ⟨⟨p.1.2.1, Nat.lt_succ_of_le p.2.2⟩, p.1.2.answer, isCoset_configIsos ..⟩)

/-- There are only finitely many queries on fewer than `m₀` points. -/
theorem Query.ptime_of_lt {q : α → Query} (m₀ : ℕ) (hq : PTime e q) (lt : ∀ a, (q a).1 < m₀) :
    PTime e fun a => (q a).answer :=
  PTime.finiteCases (I := Σ m : Fin m₀, Table m × Table m) (f := fun _ i => Query.answer ⟨i.1, i.2⟩)
    (i := fun a => ⟨⟨(q a).1, lt a⟩, (q a).2⟩) hq fun _ => .const _

end GraphIsomorphism
