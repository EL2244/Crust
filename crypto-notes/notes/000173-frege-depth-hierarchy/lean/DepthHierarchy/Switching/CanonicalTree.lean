import DepthHierarchy.Trees
/-!
# The canonical decision tree of a projected DNF (Definition 14.3)

The tree finds the first term that can still be made true without falsifying a clause of `τ`, and asks about one of its open
variables. It is described here by its paths. If it has no long path, then a shallow tree locally represents the DNF.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Classical
variable {V W : Type}

/-- Some term of `F` is true under the partial assignment `π`. -/
def Satisfies (π : Set (Literal W)) (F : DNF W) : Prop := ∃ t ∈ F, ∀ l ∈ t, l ∈ π

/-- Some decision tree of height at most `h` locally decides `P`. -/
def Shallow (τ : CNF V) (h : ℕ) (P : Set (Literal V) → Prop) : Prop := ∃ T, T.depth ≤ h ∧ LocallyDecides τ T P

section
variable (τ : CNF V) (ρ : Projection W V) (F : DNF W)

/-- Some locally consistent extension of `π` satisfies `t^ρ`. -/
def Compatible (π : Set (Literal V)) (t : List (Literal W)) : Prop :=
  ∃ π', π ⊆ π' ∧ LocallyConsistent τ π' ∧ ∀ l ∈ t, (ρ l.1).Is π' l.2

noncomputable def firstTerm (π : Set (Literal V)) : Option (List (Literal W)) := F.find? (Compatible τ ρ π ·)

/-- The variable `y` occurs in `t^ρ`. -/
def Reads (t : List (Literal W)) (y : V) : Prop := ∃ l ∈ t, ∃ s, ρ l.1 = .lit (y, s)

/-- The variables of `t^ρ` that `π` does not set. -/
def unset (π : Set (Literal V)) (t : List (Literal W)) : Set V := {y | Reads ρ t y ∧ ∀ b, (y, b) ∉ π}

noncomputable def nextQuery (π : Set (Literal V)) (t : List (Literal W)) : Option V :=
  if h : ∃ y, y ∈ unset ρ π t then some h.choose else none

/-- From the node `π`, the canonical tree of `F^ρ` has a path whose queries are caused by the listed terms. -/
inductive Path : Set (Literal V) → List (List (Literal W)) → Prop
  | nil {π} : Path π []
  | cons {π t y ts} (b : Bool) : firstTerm τ ρ F π = some t → nextQuery ρ π t = some y → Path (insert (y, b) π) ts →
      Path π (t :: ts)

/-- The canonical tree of `F^ρ` has height at least `h`. -/
def Deep (h : ℕ) : Prop := ∃ ts, ts.length = h ∧ Path τ ρ F ∅ ts

end

variable {τ : CNF V} {ρ ρ' : Projection W V} {F : DNF W} {π : Set (Literal V)} {t t' : List (Literal W)} {y : V}
  {ts : List (List (Literal W))} {h h' : ℕ} {P Q : Set (Literal V) → Prop}

/-! ## One step of the tree -/

theorem firstTerm_mem (h : firstTerm τ ρ F π = some t) : t ∈ F := List.mem_of_find?_eq_some h

theorem firstTerm_compatible (h : firstTerm τ ρ F π = some t) : Compatible τ ρ π t := by
  simpa using List.find?_some h

theorem firstTerm_eq_none : firstTerm τ ρ F π = none ↔ ∀ t ∈ F, ¬Compatible τ ρ π t := by simp [firstTerm]

/-- If each of two first terms is also compatible under the other projection, then neither comes before the other. -/
theorem firstTerm_unique (h : firstTerm τ ρ F π = some t) (h' : firstTerm τ ρ' F π = some t') (ht : Compatible τ ρ' π t)
    (ht' : Compatible τ ρ π t') : t' = t := by
  unfold firstTerm at h h'
  induction F with grind

theorem nextQuery_unset (h : nextQuery ρ π t = some y) : Reads ρ t y ∧ ∀ b, (y, b) ∉ π := by
  unfold nextQuery at h
  split at h
  next some => cases h; exact some.choose_spec
  next => cases h

theorem compatible_congr (h : ∀ l ∈ t, ρ l.1 = ρ' l.1) : Compatible τ ρ π t ↔ Compatible τ ρ' π t :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun l hl => by rw [h l hl]

theorem nextQuery_congr (h : ∀ l ∈ t, ρ l.1 = ρ' l.1) : nextQuery ρ π t = nextQuery ρ' π t := by
  have : unset ρ π t = unset ρ' π t :=
    Set.ext fun y => and_congr_left fun _ => exists_congr fun l => and_congr_right fun hl => by rw [h l hl]
  simp only [nextQuery, this]

theorem firstTerm_congr (h : ∀ t ∈ F, ∀ l ∈ t, ρ l.1 = ρ' l.1) : firstTerm τ ρ F π = firstTerm τ ρ' F π :=
  List.find?_congr fun t ht => decide_eq_decide.2 (compatible_congr (h t ht))

/-- A compatible term with no variable left to ask about is true. -/
theorem Compatible.satisfied (h : Compatible τ ρ π t) (done : nextQuery ρ π t = none) : ∀ l ∈ t, l ∈ ρ.pull π := by
  obtain ⟨π', sub, consistent, holds⟩ := h
  intro l hl
  have holds := holds l hl
  rw [Projection.mem_pull]
  rcases image : ρ l.1 with c | ⟨y, s⟩ <;> rw [image] at holds
  · exact holds
  · obtain ⟨b, hb⟩ : ∃ b, (y, b) ∈ π := by
      by_contra free
      rw [nextQuery, dite_eq_left ⟨y, ⟨l, hl, s, image⟩, fun b hb => free ⟨b, hb⟩⟩] at done
      cases done
    cases consistent.unique (sub hb) holds
    exact hb

/-! ## Paths -/

theorem Path.causes (p : Path τ ρ F π ts) : ∀ t ∈ ts, t ∈ F ∧ ∃ y, Reads ρ t y := by
  induction p with
  | nil => simp
  | cons b first query _ ih => exact List.forall_mem_cons.2 ⟨⟨firstTerm_mem first, _, (nextQuery_unset query).1⟩, ih⟩

/-- A path survives the removal of terms that cause none of its queries. -/
theorem Path.filter (p : Path τ ρ F π ts) {keep : List (Literal W) → Bool} (h : ∀ t ∈ ts, keep t) :
    Path τ ρ (F.filter keep) π ts := by
  induction p with
  | nil => exact .nil
  | cons b first query _ ih =>
    refine .cons b ?_ query (ih fun t ht => h t (.tail _ ht))
    obtain ⟨compatible, before, after, split, none⟩ := List.find?_eq_some_iff_append.1 first
    exact List.find?_eq_some_iff_append.2 ⟨compatible, before.filter keep, after.filter keep,
      by simp [split, h _ (.head _)], fun s hs => none s (List.mem_filter.1 hs).1⟩

/-- No variable is queried twice. -/
theorem Path.queries (p : Path τ ρ F π ts) :
    ∃ Y : Finset V, Y.card = ts.length ∧ ∀ y ∈ Y, Reads ρ ts.flatten y ∧ ∀ b, (y, b) ∉ π := by
  induction p with
  | nil => exact ⟨∅, by simp⟩
  | @cons π t y ts b _ query _ ih =>
    obtain ⟨Y, card, later⟩ := ih
    obtain ⟨⟨l, hl, image⟩, free⟩ := nextQuery_unset query
    have new : y ∉ Y := fun hy => (later y hy).2 b (Or.inl rfl)
    refine ⟨insert y Y, by simp [new, card], fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨⟨l, List.mem_append_left _ hl, image⟩, free⟩
    · obtain ⟨⟨l, hl, image⟩, free⟩ := later z hz
      exact ⟨⟨l, List.mem_append_right _ hl, image⟩, fun c hc => free c (Or.inr hc)⟩

/-- The canonical tree locally represents `F^ρ`. -/
theorem shallow_of_not_deep (short : ¬Deep τ ρ F h) : Shallow τ h fun π => Satisfies (ρ.pull π) F := by
  suffices ∀ π₀, (¬∃ ts, ts.length = h ∧ Path τ ρ F π₀ ts) → ∃ T : DecisionTree V Bool, T.depth ≤ h ∧
      ∀ π, π₀ ⊆ π → LocallyConsistent τ π → ∀ b, Reaches T π b → (b = true ↔ Satisfies (ρ.pull π) F) from
    (this ∅ short).imp fun T hT => ⟨hT.1, fun π => hT.2 π (Set.empty_subset _)⟩
  clear short
  induction h with
  | zero => exact fun π₀ short => absurd ⟨[], rfl, .nil⟩ short
  | succ h ih =>
    intro π₀ short
    rcases first : firstTerm τ ρ F π₀ with _ | t
    · refine ⟨.leaf false, Nat.zero_le _, ?_⟩
      rintro π sub consistent b ⟨⟩
      exact iff_of_false (by simp) fun ⟨t, ht, holds⟩ => firstTerm_eq_none.1 first t ht ⟨π, sub, consistent, holds⟩
    rcases query : nextQuery ρ π₀ t with _ | y
    · refine ⟨.leaf true, Nat.zero_le _, ?_⟩
      rintro π sub - b ⟨⟩
      exact iff_of_true rfl
        ⟨t, firstTerm_mem first, fun l hl => ρ.pull_mono sub ((firstTerm_compatible first).satisfied query l hl)⟩
    choose next low correct using fun b =>
      ih (insert (y, b) π₀) fun ⟨ts, length, p⟩ => short ⟨t :: ts, by simp [length], .cons b first query p⟩
    refine ⟨.query y next, Nat.succ_le_succ (max_le (low _) (low _)), ?_⟩
    rintro π sub consistent b ⟨c, hc, reaches⟩
    exact correct c π (Set.insert_subset hc sub) consistent b reaches

/-! ## Running trees one after another -/

theorem Shallow.const (p : Prop) : Shallow τ h fun _ => p :=
  ⟨.leaf p, Nat.zero_le _, by rintro π - b ⟨⟩; simp⟩

theorem Shallow.congr (hP : Shallow τ h P) (same : ∀ π, P π ↔ Q π) : Shallow τ h Q :=
  (funext fun π => propext (same π) : P = Q) ▸ hP

theorem Shallow.or (hP : Shallow τ h P) (hQ : Shallow τ h' Q) : Shallow τ (h + h') fun π => P π ∨ Q π := by
  obtain ⟨A, lowA, hA⟩ := hP
  obtain ⟨B, lowB, hB⟩ := hQ
  have both (A : DecisionTree V Bool) : ∃ T : DecisionTree V Bool, T.depth ≤ A.depth + B.depth ∧
      ∀ π b, Reaches T π b → Reaches A π true ∧ true = b ∨ Reaches A π false ∧ Reaches B π b := by
    induction A with
    | leaf a =>
      cases a
      · exact ⟨B, Nat.le_add_left _ _, fun _ _ h => .inr ⟨rfl, h⟩⟩
      · exact ⟨.leaf true, Nat.zero_le _, fun _ _ h => .inl ⟨rfl, h⟩⟩
    | query y next ih =>
      choose T low correct using ih
      refine ⟨.query y T, ?_, fun π b ⟨c, hc, h⟩ =>
        (correct c π b h).imp (.imp_left fun h => ⟨c, hc, h⟩) (.imp_left fun h => ⟨c, hc, h⟩)⟩
      have := low false
      have := low true
      simp only [DecisionTree.depth]; omega
  obtain ⟨T, low, correct⟩ := both A
  refine ⟨T, by omega, fun π hπ b reaches => ?_⟩
  rcases correct π b reaches with ⟨a, rfl⟩ | ⟨a, hb⟩
  · simp [← hA π hπ _ a]
  · simp [← hA π hπ _ a, ← hB π hπ _ hb]

theorem Shallow.any {k : ℕ} {P : Fin k → Set (Literal V) → Prop} (hP : ∀ i, Shallow τ h (P i)) :
    Shallow τ (k * h) fun π => ∃ i, P i π := by
  induction k with
  | zero => exact (Shallow.const False).congr (by simp)
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * h)]
    exact ((hP 0).or (ih fun i => hP i.succ)).congr fun π => (Fin.exists_fin_succ (P := (P · π))).symm

end DepthHierarchy.Switching
