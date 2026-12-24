import ShortCollisions.Runs.Counting

/-!
# Merge trees

A *probe* is a place from which we search backwards: the tail `(d, false)` or the head `(d, true)` of an edge `d`. Some edges merge
into the probe, further edges merge into their tails, and so on. The paper bounds separately how many edges merge into one stem and
how long a merge sequence is. A merge tree records both at once. This file is the combinatorics of an arbitrary relation `merges`.
-/

noncomputable section
namespace ShortCollisions.Deletion

variable {D : Type} (merges : D → D × Bool → Prop) (ok : D → Prop) (b : D × Bool)

/-- The probes that the search from `b` reaches. Each step goes from a probe to the tail of an edge in `ok` that merges into it. -/
def Node : D × Bool → Prop := Relation.ReflTransGen (fun b₁ b₂ => ∃ d, ok d ∧ merges d b₁ ∧ b₂ = (d, false)) b

/-- The search from `b` comes across the edge `d`. -/
def Hangs (d : D) : Prop := ∃ b', Node merges ok b b' ∧ merges d b'

/-- The edges `E` are connected to `b` by merges among themselves. -/
def IsTree (E : Finset D) : Prop := ∀ d ∈ E, Hangs merges (· ∈ E) b d

variable {merges ok b} {merges' : D → D × Bool → Prop} {ok' : D → Prop} {b' : D × Bool} {d : D} {E : Finset D}

theorem Node.step (node : Node merges ok b b') (hd : ok d) (m : merges d b') : Node merges ok b (d, false) :=
  node.tail ⟨d, hd, m, rfl⟩

theorem Node.cases (node : Node merges ok b b') : b' = b ∨ ∃ d, (ok d ∧ Hangs merges ok b d) ∧ b' = (d, false) :=
  node.cases_tail.imp_right fun ⟨_, node, d, hd, m, e⟩ => ⟨d, ⟨hd, _, node, m⟩, e⟩

theorem Node.transfer (node : Node merges ok b b')
    (h : ∀ d b', Node merges ok b b' → ok d → merges d b' → ok' d ∧ merges' d b') : Node merges' ok' b b' := by
  induction node with
  | refl => exact .refl
  | tail node last ih =>
    obtain ⟨d, hd, m, rfl⟩ := last
    exact ih.step (h _ _ node hd m).1 (h _ _ node hd m).2

theorem Node.mono (node : Node merges ok b b') (sub : ∀ d, ok d → ok' d) : Node merges ok' b b' :=
  node.transfer fun d _ _ hd m => ⟨sub d hd, m⟩

theorem Hangs.mono (hangs : Hangs merges ok b d) (sub : ∀ d, ok d → ok' d) : Hangs merges ok' b d :=
  hangs.imp fun _ h => ⟨h.1.mono sub, h.2⟩

/-- A search that leaves its root starts with an edge that merges into the root. -/
theorem Node.first (node : Node merges ok b b') : b' = b ∨ ∃ c, ok c ∧ merges c b ∧ Node merges ok (c, false) b' :=
  node.cases_head.imp Eq.symm fun ⟨_, ⟨c, hc, m, rfl⟩, rest⟩ => ⟨c, hc, m, rest⟩

/-- If the search finds a special edge, then it finds one without passing through any. -/
theorem Hangs.nearest {special : D → Prop} (hangs : Hangs merges ok b d) (hd : ok d) (sd : special d) :
    ∃ c, ok c ∧ special c ∧ Hangs merges (fun c => ok c ∧ ¬special c) b c := by
  by_contra none
  obtain ⟨b', node, m⟩ := hangs
  refine none ⟨d, hd, sd, b', ?_, m⟩
  clear m
  induction node with
  | refl => exact .refl
  | tail _ last ih =>
    obtain ⟨c, hc, m, rfl⟩ := last
    exact ih.step ⟨hc, fun sc => none ⟨c, hc, sc, _, ih, m⟩⟩ m

/-- On the way from `b` to `b'` there is a latest edge `c`. The two halves of the way are complete before it. -/
theorem Node.latest {rank : D → ℕ} (inj : rank.Injective) (node : Node merges ok b b') : b' = b ∨ ∃ c, ok c ∧
    Hangs merges (fun d => ok d ∧ rank d < rank c) b c ∧ Node merges (fun d => ok d ∧ rank d < rank c) (c, false) b' := by
  induction node with
  | refl => exact .inl rfl
  | tail _ last ih =>
    obtain ⟨d, hd, m, rfl⟩ := last
    obtain rfl | ⟨c, hc, lower, upper⟩ := ih
    · exact .inr ⟨d, hd, ⟨_, .refl, m⟩, .refl⟩
    rcases lt_trichotomy (rank d) (rank c) with lt | e | gt
    · exact .inr ⟨c, hc, lower, upper.step ⟨hd, lt⟩ m⟩
    · obtain rfl := inj e
      exact .inr ⟨d, hd, lower, .refl⟩
    · obtain ⟨_, node, mc⟩ := lower
      have earlier (e) (h : ok e ∧ rank e < rank c) : ok e ∧ rank e < rank d := ⟨h.1, h.2.trans gt⟩
      exact .inr ⟨d, hd, ⟨_, ((node.mono earlier).step ⟨hc, gt⟩ mc).trans (upper.mono earlier), m⟩, .refl⟩

/-- A search that finds `n` edges contains a tree of exactly `n`. -/
theorem exists_tree [Fintype D] {n : ℕ} (many : n ≤ count fun d => ok d ∧ Hangs merges ok b d) :
    ∃ E, E.card = n ∧ IsTree merges b E ∧ ∀ d ∈ E, ok d := by
  classical
  induction n with
  | zero => exact ⟨∅, rfl, by simp [IsTree], by simp⟩
  | succ n ih =>
    push_cast at many
    obtain ⟨E, rfl, tree, sub⟩ := ih (by linarith)
    obtain ⟨d, ⟨hd, hangs⟩, outside⟩ : ∃ d, (ok d ∧ Hangs merges ok b d) ∧ d ∉ E := by
      by_contra none
      have := count_mono (q := (· ∈ E)) fun d (h : ok d ∧ Hangs merges ok b d) => not_not.1 fun out => none ⟨d, h, out⟩
      rw [count_mem] at this
      linarith
    obtain ⟨c, hc, new, hangs⟩ := hangs.nearest (special := (· ∉ E)) hd outside
    refine ⟨insert c E, Finset.card_insert_of_notMem new, fun d hd => ?_, fun d hd => ?_⟩ <;>
      rcases Finset.mem_insert.1 hd with rfl | hd
    exacts [hangs.mono fun _ h => Finset.mem_insert_of_mem (not_not.1 h.2),
      (tree d hd).mono fun _ => Finset.mem_insert_of_mem, hc, sub d hd]

/-- Removing an edge `d` splits a tree into the part on which `d` hangs and the part that `d` carries. -/
theorem IsTree.split [DecidableEq D] (tree : IsTree merges b E) (hd : d ∈ E) : ∃ lower ⊆ E.erase d,
    IsTree merges b lower ∧ Hangs merges (· ∈ lower) b d ∧ IsTree merges (d, false) (E.erase d \ lower) := by
  classical
  obtain ⟨lower, mem⟩ : ∃ lower : Finset D, ∀ c, c ∈ lower ↔ c ∈ E.erase d ∧ Hangs merges (· ∈ E.erase d) b c :=
    ⟨(E.erase d).filter (Hangs merges (· ∈ E.erase d) b), fun _ => Finset.mem_filter⟩
  have inside {c} (hangs : Hangs merges (· ∈ E.erase d) b c) : Hangs merges (· ∈ lower) b c :=
    hangs.imp fun _ h => ⟨h.1.transfer fun e _ node he m => ⟨(mem e).2 ⟨he, _, node, m⟩, m⟩, h.2⟩
  have either {b'} (node : Node merges (· ∈ E) b b') :
      Node merges (· ∈ E.erase d) b b' ∨ Node merges (· ∈ E.erase d \ lower) (d, false) b' := by
    induction node with
    | refl => exact .inl .refl
    | tail _ last ih =>
      obtain ⟨c, hc, m, rfl⟩ := last
      by_cases e : c = d
      · subst e; exact .inr .refl
      have hc' : c ∈ E.erase d := Finset.mem_erase.2 ⟨e, hc⟩
      by_cases low : Hangs merges (· ∈ E.erase d) b c
      · exact low.elim fun _ h => .inl (h.1.step hc' h.2)
      · exact .inr ((ih.resolve_left fun node => low ⟨_, node, m⟩).step
          (Finset.mem_sdiff.2 ⟨hc', fun h => low ((mem c).1 h).2⟩) m)
  refine ⟨lower, fun c hc => ((mem c).1 hc).1, fun c hc => inside ((mem c).1 hc).2, ?_, fun c hc => ?_⟩
  · obtain ⟨c, -, e, hangs⟩ := (tree d hd).nearest (special := (· = d)) hd rfl
    rw [show c = d from e] at hangs
    exact inside (hangs.mono fun _ h => Finset.mem_erase.2 ⟨h.2, h.1⟩)
  · obtain ⟨hc, high⟩ := Finset.mem_sdiff.1 hc
    obtain ⟨b', node, m⟩ := tree c (Finset.mem_of_mem_erase hc)
    exact ⟨b', (either node).resolve_left fun node => high ((mem c).2 ⟨hc, b', node, m⟩), m⟩

end ShortCollisions.Deletion
