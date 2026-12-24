import Shared.Quantum.Permutation.Oracles

/-! # Databases as graphs (Section 9.2)

Once the key is fixed, linked points are identified. This leaves three sets of vertices: the plaintexts, the middle words and
the ciphertexts. A database is then a graph. In the real world it has no edges of the cipher, and it consists of lone edges
and of paths with two edges. Its *reading* κ(D) replaces each path by the edge of the cipher between its ends.

The key does not appear again until `Key.lean`. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Finset Shared.Quantum IdealOracle

/-- `(none, x, y)` is an edge of the cipher. `(some false, x, b)` joins the plaintext `x` to the middle word `b`, and
`(some true, y, b)` joins the ciphertext `y` to it. So the two public rounds are mirror images of each other. -/
abbrev Edge (G : Type) : Type := Option Bool × G × G

/-- `(m, false, x)` is the first end of the edges `(m, x, y)`, and `(m, true, y)` is the second. -/
abbrev Endpoint (G : Type) : Type := Option Bool × Bool × G

abbrev Graph (G : Type) : Type := Finset (Edge G)

/-- Three independent permutations, one for each kind of edge. -/
abbrev triangle (G : Type) : IdealOracle (Option Bool → Equiv.Perm G) (Endpoint G) G (Edge G) :=
  (permutation G).family (Option Bool)

variable {G : Type} {D D' : Graph G} {p : Endpoint G} {m : Option Bool} {s d : Bool} {x y b : G}

/-- The edge from `p` to `y`. -/
abbrev edge (p : Endpoint G) (y : G) : Edge G := (triangle G).entry p y

@[simp] theorem edge_false : edge (m, false, x) y = (m, x, y) := rfl
@[simp] theorem edge_true : edge (m, true, y) x = (m, x, y) := rfl

/-- The other endpoint at the same vertex. -/
@[simp] def link : Endpoint G → Endpoint G
  | (none, s, x) => (some s, false, x)
  | (some s, false, x) => (none, s, x)
  | (some s, true, b) => (some (!s), true, b)

/-- The point `p` is not recorded in `D`. -/
def Free (D : Graph G) (p : Endpoint G) : Prop := ∀ y, edge p y ∉ D

/-- The vertex of `p` lies on no edge. -/
def Isolated (D : Graph G) (p : Endpoint G) : Prop := Free D p ∧ Free D (link p)

/-- `b` is the middle of a path. -/
def Hidden (D : Graph G) (b : G) : Prop := ∃ x y, (some false, x, b) ∈ D ∧ (some true, y, b) ∈ D

theorem Free.mono (h : Free D' p) (sub : D ⊆ D') : Free D p := fun y mem => h y (sub mem)

theorem free_iff : Free D p ↔ ¬(triangle G).Defined p D := not_exists.symm

theorem Free.not_defined (h : Free D p) : ¬(triangle G).Defined p D := free_iff.1 h

/-- The weight of the ideal databases with an entry that a query at `p` would meet. -/
def meeting [Fintype G] [DecidableEq G] (p : Endpoint G) (h : Ket (Graph G)) : ℝ := outcomeProb h fun I => ¬Free I (link p)

/-- A real database is a partial injection in each public round. -/
structure IsReal (D : Graph G) : Prop where
  no_cipher : ∀ x y, (none, x, y) ∉ D
  injective : ∀ s x b x' b', (some s, x, b) ∈ D → (some s, x', b') ∈ D → (x = x' ↔ b = b')

theorem IsReal.mono (h : IsReal D') (sub : D ⊆ D') : IsReal D :=
  ⟨fun x y mem => h.no_cipher x y (sub mem), fun _ _ _ _ _ mem mem' => h.injective _ _ _ _ _ (sub mem) (sub mem')⟩

variable [DecidableEq G]

theorem IsReal.insert_iff (h : IsReal D) (free : Free D (some s, d, x)) :
    IsReal (insert (edge (some s, d, x) y) D) ↔ Free D (some s, !d, y) := by
  obtain ⟨no_cipher, injective⟩ := h
  cases d <;> simp only [Free, Bool.not_false, Bool.not_true, edge_false, edge_true] at free ⊢
  · exact ⟨fun h z mem => by have := h.injective s x y z y; grind, fun _ => ⟨by grind, by grind⟩⟩
  · exact ⟨fun h z mem => by have := h.injective s y x y z; grind, fun _ => ⟨by grind, by grind⟩⟩

/-- Removing a lone edge leaves its ends isolated. -/
theorem IsReal.exists_without_lone (h : IsReal D') (mem : (some s, x, b) ∈ D') (lone : Free D' (some (!s), true, b)) :
    ∃ D, D' = insert (some s, x, b) D ∧ Free D (some s, false, x) ∧ Isolated D (some s, true, b) := by
  have := h.injective
  refine ⟨_, (insert_erase mem).symm, fun z => ?_, fun z => ?_, lone.mono (erase_subset _ _)⟩ <;>
    simp only [edge_false, edge_true, mem_erase] <;> grind

theorem Free.erase_insert (h : Free D (some s, false, x)) : (insert (some s, x, b) D).erase (some s, x, b) = D :=
  Finset.erase_insert (h b)

theorem free_insert_other : Free (insert (some s, x, b) D) (some (!s), d, y) ↔ Free D (some (!s), d, y) := by
  cases d <;> simp [Free]

/-! ## Reading a real database -/

variable [Fintype G]

open Classical in
/-- The ideal database κ(D). A path is read as an encryption, and a lone edge as a query to a public permutation. -/
def reading (D : Graph G) : Graph G :=
  univ.filter fun
    | (none, x, y) => ∃ b, (some false, x, b) ∈ D ∧ (some true, y, b) ∈ D
    | (some s, x, b) => (some s, x, b) ∈ D ∧ ∀ y, (some (!s), y, b) ∉ D

section
omit [DecidableEq G]

@[simp] theorem cipher_mem_reading : (none, x, y) ∈ reading D ↔ ∃ b, (some false, x, b) ∈ D ∧ (some true, y, b) ∈ D := by
  simp [reading]

@[simp] theorem round_mem_reading : (some s, x, b) ∈ reading D ↔ (some s, x, b) ∈ D ∧ ∀ y, (some (!s), y, b) ∉ D := by
  simp [reading]

theorem edge_mem_reading : edge (none, s, x) y ∈ reading D ↔ ∃ b, (some s, x, b) ∈ D ∧ (some (!s), y, b) ∈ D := by
  cases s <;> simp [and_comm]

theorem Free.reading (h : Free D (some s, d, x)) : Free (reading D) (some s, d, x) := fun y mem =>
  h y (by cases d <;> exact (round_mem_reading.1 mem).1)

theorem Free.reading_cipher (h : Free D (some s, false, x)) : Free (EvenMansour.reading D) (none, s, x) := fun _ mem =>
  (edge_mem_reading.1 mem).elim fun b path => h b path.1

/-- A reading has at most one edge of each kind at a vertex … -/
theorem IsReal.injective_reading (h : IsReal D) (m x y x' y') :
    (m, x, y) ∈ reading D → (m, x', y') ∈ reading D → (x = x' ↔ y = y') := by
  have := h.injective
  cases m <;> simp only [cipher_mem_reading, round_mem_reading] <;> grind

/-- … and never edges of two kinds: no two of its entries meet. -/
theorem IsReal.free_link (h : IsReal D) (mem : edge (some s, d, x) y ∈ reading D) :
    Free D (link (some s, d, x)) ∧ Free (reading D) (link (some s, d, x)) := by
  cases d <;> obtain ⟨mem, lone⟩ := round_mem_reading.1 mem
  · refine ⟨fun z => by cases s <;> exact h.no_cipher _ _, fun z path => ?_⟩
    obtain ⟨b, first, second⟩ := edge_mem_reading.1 path
    exact lone z ((h.injective _ _ _ _ _ first mem).1 rfl ▸ second)
  · exact ⟨lone, Free.reading lone⟩

theorem IsReal.reading_eq_self (h : IsReal D) (no_path : ∀ x y, (none, x, y) ∉ reading D) : reading D = D := by
  ext ⟨_ | s, x, b⟩
  · exact iff_of_false (no_path x b) (h.no_cipher x b)
  · simp only [cipher_mem_reading] at no_path
    cases s <;> simp only [round_mem_reading] <;> grind

/-- A point that is recorded in `D` but not in its reading is on a path. -/
theorem IsReal.hidden (h : IsReal D) (recorded : ¬Free D (link (some s, d, x)))
    (free : Free (reading D) (link (some s, d, x))) : Hidden D x := by
  have := h.no_cipher
  cases s <;> cases d <;> simp only [Free, Hidden, link, edge_false, edge_true, round_mem_reading] at * <;> grind

end

/-- Adding a lone edge to a real database adds the same edge to its reading. -/
theorem reading_insert_lone (hx : Isolated D (some s, d, x)) (hy : Isolated D (some s, !d, y)) :
    reading (insert (edge (some s, d, x) y) D) = insert (edge (some s, d, x) y) (reading D) := by
  have lone {x b} (h : Isolated D (some s, true, b)) :
      reading (insert (some s, x, b) D) = insert (some s, x, b) (reading D) := by
    simp only [Isolated, Free, link, edge_true] at h
    ext ⟨_ | _ | _, x', y'⟩ <;> cases s <;> simp <;> grind
  cases d
  exacts [lone hy, lone hx]

/-- Adding a path adds an edge of the cipher. -/
theorem reading_insert_path (h : Isolated D (some s, true, b)) :
    reading (insert (some (!s), y, b) (insert (some s, x, b) D)) = insert (edge (none, s, x) y) (reading D) := by
  simp only [Isolated, Free, link, edge_true] at h
  have := h.1 x
  ext ⟨_ | _ | _, x', y'⟩ <;> cases s <;> simp <;> grind

/-- Removing a path removes an edge of the cipher. -/
theorem IsReal.reading_erase_path (h : IsReal D) (first : (some false, x, b) ∈ D) (second : (some true, y, b) ∈ D) :
    reading ((D.erase (some false, x, b)).erase (some true, y, b)) = (reading D).erase (none, x, y) := by
  have := h.injective
  ext ⟨_ | _ | _, x', y'⟩ <;> simp <;> grind

theorem IsReal.isDatabase (h : IsReal D) : (triangle G).IsDatabase D :=
  isDatabase_family.2 fun m => isDatabase_permutation.2 fun _ mem _ mem' => match m with
    | none => (h.no_cipher _ _ (mem_slice.1 mem)).elim
    | some s => h.injective s _ _ _ _ (mem_slice.1 mem) (mem_slice.1 mem')

theorem IsReal.isDatabase_reading (h : IsReal D) : (triangle G).IsDatabase (reading D) :=
  isDatabase_family.2 fun m => isDatabase_permutation.2 fun _ mem _ mem' =>
    h.injective_reading m _ _ _ _ (mem_slice.1 mem) (mem_slice.1 mem')

theorem IsReal.free_forget (h : IsReal D) (p : Endpoint G) : Free ((triangle G).forget p D) p :=
  free_iff.2 h.isDatabase.not_defined_forget

/-! ## A small database has few vertices in use -/

theorem IsReal.card_le (h : IsReal D) : #D ≤ 2 * #(reading D) := by
  -- An edge is determined by its outer end, which is also an end of an edge of the reading.
  let ends := (univ ×ˢ reading D).image fun (s, m, x, y) => (some s, if m = none ∧ s = true then y else x)
  refine (card_le_card_of_injOn (t := ends) (fun e => (e.1, e.2.1)) ?_ ?_).trans (card_image_le.trans (by simp))
  · rintro ⟨_ | s, x, b⟩ mem
    · exact (h.no_cipher x b mem).elim
    by_cases lone : ∃ y, (some (!s), y, b) ∈ D
    · obtain ⟨y, other⟩ := lone
      exact mem_image.2 ⟨(s, edge (none, s, x) y), mem_product.2 ⟨mem_univ _, edge_mem_reading.2 ⟨b, mem, other⟩⟩,
        by cases s <;> simp⟩
    · exact mem_image.2 ⟨(s, some s, x, b), mem_product.2 ⟨mem_univ _, round_mem_reading.2 ⟨mem, not_exists.1 lone⟩⟩,
        by simp⟩
  · rintro ⟨_ | s, x, b⟩ mem ⟨m, x', b'⟩ mem' same <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    · exact (h.no_cipher _ b mem).elim
    · rw [(h.injective _ _ _ _ _ mem mem').1 rfl]

open Classical in
/-- The isolated vertices on one side of a public round. -/
def isolated (D : Graph G) (s d : Bool) : Finset G := {y | Isolated D (some s, d, y)}

omit [DecidableEq G] in
@[simp] theorem mem_isolated : y ∈ isolated D s d ↔ Isolated D (some s, d, y) := by simp [isolated]

omit [DecidableEq G] in
theorem IsReal.mem_isolated_outer (h : IsReal D) : y ∈ isolated D s false ↔ Free D (some s, false, y) :=
  mem_isolated.trans (and_iff_left fun _ => by cases s <;> exact h.no_cipher _ _)

/-- A lone edge can be continued to any isolated vertex on the other side. -/
theorem IsReal.insert_path_iff (h : IsReal (insert (some s, x, b) D)) (hb : Isolated D (some s, true, b)) :
    IsReal (insert (some (!s), y, b) (insert (some s, x, b) D)) ↔ y ∈ isolated D (!s) false :=
  ((h.insert_iff (free_insert_other.2 hb.2)).trans free_insert_other).trans
    (h.mono (subset_insert _ _)).mem_isolated_outer.symm

theorem IsReal.card_compl_isolated (h : IsReal D) (s d : Bool) : #(isolated D s d)ᶜ ≤ #D := by
  refine (card_le_card fun y used => ?_).trans (card_image_le (f := fun e => if d then e.2.2 else e.2.1))
  by_contra unused
  refine mem_compl.1 used ?_
  cases d
  · exact h.mem_isolated_outer.2 fun _ mem => unused (mem_image.2 ⟨_, mem, rfl⟩)
  · exact mem_isolated.2 ⟨fun _ mem => unused (mem_image.2 ⟨_, mem, rfl⟩), fun _ mem => unused (mem_image.2 ⟨_, mem, rfl⟩)⟩

end QuantumLubyRackoff.EvenMansour
