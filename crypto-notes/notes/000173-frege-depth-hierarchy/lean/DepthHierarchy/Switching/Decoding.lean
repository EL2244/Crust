import DepthHierarchy.Switching.CanonicalTree
/-!
# A long path gives away many uncolored rows (Lemma 14.4, Steps 3 and 4)

Fill the uncolored row of each main table `X` with the constants of a pattern `κ X`, so that it looks like a decoy. If the patterns
happen to satisfy the terms along a long path of the canonical tree, then a decoder who looks for the first compatible term is led
to one uncolored row after another. This is Razborov's encoding argument. The decoder makes choices instead of reading advice.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Classical
variable {V W Table : Type}

/-- What the argument needs to know about the variables `W` of the lifted formula. -/
structure Layout (τ : CNF V) (W Table : Type) where
  /-- The main table from which a value variable gets its value. -/
  home : W → Table
  /-- The literal that a value variable holds if its row is uncolored. -/
  hidden : W → Option (Literal V)
  /-- The constant that it holds if its row is a decoy with the given pattern. -/
  bit : W → Fin 10 → Bool
  /-- A table hides at most three variables. -/
  few : ∀ X, ∃ Y : Finset V, Y.card ≤ 3 ∧ ∀ w l, home w = X → hidden w = some l → l.1 ∈ Y
  /-- As long as no clause is falsified, some decoys have the same values as the uncolored row. -/
  imitate : ∀ π, LocallyConsistent τ π → ∀ X, ∃ p, ∀ w l b,
    home w = X → hidden w = some l → (Image.lit l).Is π b → bit w p = b

namespace Layout
variable {τ : CNF V} (L : Layout τ W Table) (ρ : Projection W V) (κ : Table → Fin 10) (F : DNF W)

/-- `ρ` maps each variable to a constant or to its hidden literal. -/
def Fits : Prop := ∀ w l, ρ w = .lit l → L.hidden w = some l

/-- The tables whose uncolored row the term `t` meets. -/
noncomputable def met (t : List (Literal W)) : Finset Table :=
  (t.toFinset.filter fun l => ∃ x, ρ l.1 = .lit x).image fun l => L.home l.1

/-- The projection `ρ_U`, in which the uncolored rows of the tables outside `U` are filled with the patterns `κ`. -/
noncomputable def fill (U : Finset Table) : Projection W V := fun w =>
  match ρ w with
  | .const c => .const c
  | .lit l => if L.home w ∈ U then .lit l else .const (L.bit w (κ (L.home w)))

/-- `Finds n g U π`: a decoder at the node `π`, who knows the uncolored rows of the tables in `U`, can find `g` more of them in `n`
steps. In each step it looks at the first compatible term. Either one of its literals lies in a new uncolored row, or the decoder
answers the next query. -/
def Finds : (n g : ℕ) → Finset Table → Set (Literal V) → Prop
  | 0, g, _, _ => g = 0
  | _ + 1, 0, _, _ => True
  | n + 1, g + 1, U, π => ∃ t, firstTerm τ (L.fill ρ κ U) F π = some t ∧
      ((∃ X ∈ L.met ρ t, X ∉ U ∧ Finds n g (insert X U) π) ∨
        ∃ y b, nextQuery (L.fill ρ κ U) π t = some y ∧ Finds n (g + 1) U (insert (y, b) π))

variable {L ρ κ F} {t : List (Literal W)} {ts : List (List (Literal W))} {U : Finset Table} {π : Set (Literal V)}

theorem mem_met {X} : X ∈ L.met ρ t ↔ ∃ l ∈ t, (∃ x, ρ l.1 = .lit x) ∧ L.home l.1 = X := by
  simp only [met, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, and_assoc]

theorem met_nil : L.met ρ [] = ∅ := by ext X; simp [mem_met]

theorem met_append (s t : List (Literal W)) : L.met ρ (s ++ t) = L.met ρ s ∪ L.met ρ t := by
  ext X
  simp only [Finset.mem_union, mem_met, List.mem_append, or_and_right, exists_or]

/-- The decoder sees a term as it really is, once it has found all the uncolored rows that the term meets. -/
theorem fill_of_met_subset (h : L.met ρ t ⊆ U) : ∀ l ∈ t, L.fill ρ κ U l.1 = ρ l.1 := by
  intro l hl
  unfold fill
  rcases image : ρ l.1 with c | x
  · rfl
  · exact ite_eq_left (h (mem_met.2 ⟨l, hl, ⟨x, image⟩, rfl⟩))

/-- A path with `h` queries meets at least `h / 3` tables. -/
theorem length_le_met (fits : L.Fits ρ) (p : Path τ ρ F π ts) : ts.length ≤ (L.met ρ ts.flatten).card * 3 := by
  obtain ⟨Y, card, queried⟩ := p.queries
  choose vars three mem using L.few
  refine card ▸ (Finset.card_le_card fun y hy => ?_).trans (Finset.card_biUnion_le_card_mul _ vars 3 fun X _ => three X)
  obtain ⟨⟨l, hl, s, image⟩, -⟩ := queried y hy
  exact Finset.mem_biUnion.2 ⟨_, mem_met.2 ⟨l, hl, ⟨_, image⟩, rfl⟩, mem _ _ _ rfl (fits _ _ image)⟩

/-- Equation (14.3): with the right patterns in the rows that it meets, a compatible term stays compatible. -/
theorem exists_patterns (fits : L.Fits ρ) (compatible : Compatible τ ρ π t) :
    ∃ β : Table → Fin 10, ∀ κ U, (∀ X ∈ L.met ρ t, X ∉ U → κ X = β X) → Compatible τ (L.fill ρ κ U) π t := by
  obtain ⟨π', sub, consistent, holds⟩ := compatible
  choose β imitates using L.imitate π' consistent
  refine ⟨β, fun κ U right => ⟨π', sub, consistent, fun l hl => ?_⟩⟩
  have holds := holds l hl
  unfold fill
  rcases image : ρ l.1 with c | x <;> rw [image] at holds
  · exact holds
  · dsimp only
    split
    next => exact holds
    next unknown =>
      rw [right _ (mem_met.2 ⟨l, hl, ⟨x, image⟩, rfl⟩) unknown]
      exact imitates _ _ _ _ rfl (fits _ _ image) holds

/-- **Decoding.** With the right patterns in the tables that a path meets, the decoder finds as many uncolored rows as there are
such tables. Here `S` holds the tables that were met before the node `π`. -/
theorem finds_of_path (fits : L.Fits ρ) (p : Path τ ρ F π ts) (S : Finset Table) :
    ∃ β : Table → Fin 10, ∀ κ, (∀ X ∈ L.met ρ ts.flatten, X ∉ S → κ X = β X) →
      ∀ g U, S ⊆ U → U.card + g ≤ (S ∪ L.met ρ ts.flatten).card → L.Finds ρ κ F (ts.length + g) g U π := by
  induction p generalizing S with
  | nil =>
    refine ⟨fun _ => 0, fun κ _ g U sub room => ?_⟩
    have := Finset.card_le_card sub
    rw [List.flatten_nil, met_nil, Finset.union_empty] at room
    obtain rfl : g = 0 := by omega
    rfl
  | @cons π t y ts b first query _ later =>
    obtain ⟨β, alive⟩ := exists_patterns fits (firstTerm_compatible first)
    obtain ⟨β', later⟩ := later (S ∪ L.met ρ t)
    rw [List.flatten_cons, met_append, ← Finset.union_assoc]
    refine ⟨fun X => if X ∈ L.met ρ t then β X else β' X, fun κ right g => ?_⟩
    induction g with
    | zero => exact fun _ _ _ => trivial
    | succ g ih =>
      intro U sub room
      -- The term `t` of the path is still compatible, so the decoder finds some term `t'`.
      have alive := alive κ U fun X hX unknown =>
        (right X (Finset.mem_union_left _ hX) fun h => unknown (sub h)).trans (ite_eq_left hX)
      obtain ⟨t', first'⟩ : ∃ t', firstTerm τ (L.fill ρ κ U) F π = some t' :=
        Option.ne_none_iff_exists'.1 fun none => firstTerm_eq_none.1 none t (firstTerm_mem first) alive
      refine ⟨t', first', ?_⟩
      by_cases seen : L.met ρ t' ⊆ U
      · -- It meets no new uncolored row. Then it is `t`, and the decoder follows the path.
        have same := fill_of_met_subset (κ := κ) seen
        obtain rfl := firstTerm_unique first first' alive ((compatible_congr same).1 (firstTerm_compatible first'))
        have := later κ (fun X hX new => (right X (Finset.mem_union_right _ hX) fun h => new (Finset.mem_union_left _ h)).trans
          (ite_eq_right fun h => new (Finset.mem_union_right _ h))) (g + 1) U (Finset.union_subset sub seen) room
        rw [← Nat.add_assoc, Nat.add_right_comm] at this
        exact .inr ⟨y, b, (nextQuery_congr same).trans query, this⟩
      · -- It meets a new one.
        obtain ⟨X, hX, new⟩ := Finset.not_subset.1 seen
        have := Finset.card_insert_le X U
        exact .inl ⟨X, hX, new, ih _ (sub.trans (Finset.subset_insert _ _)) (by omega)⟩

end Layout
end DepthHierarchy.Switching
