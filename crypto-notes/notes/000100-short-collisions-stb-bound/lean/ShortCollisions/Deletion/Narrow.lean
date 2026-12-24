import ShortCollisions.MerkleDamgard.Graph

/-!
# Graphs without funnels

The paper asks that few maximal paths lead into each vertex. We ask for the reason why there are few: going back `j` steps from
any vertex, one meets at most `h` merges. The ancestors of the vertex then lie on `h + 1` lines, and the paper's properties
(Monotonicity), (Ancestors) and (Roots) follow.
-/

noncomputable section
namespace ShortCollisions.MD

variable {V Block : Type} {H : V × Block → V} {G G' : V × Block → Prop} {i j h : ℕ}

/-- No two edges of `G` have the same head, so there is only one way back from each vertex. -/
def Unbranched (H : V × Block → V) (G : V × Block → Prop) : Prop := Set.InjOn H {x | G x}

theorem Unbranched.start_eq (line : Unbranched H G) {u u' : V} {m m' : List Block} (walk : IsWalk H G u m)
    (walk' : IsWalk H G u' m') (length : m.length = m'.length) (meet : mdHash H u m = mdHash H u' m') : u = u' := by
  induction m generalizing u u' m' with
  | nil => obtain rfl := List.length_eq_zero_iff.1 length.symm; exact meet
  | cons b m ih =>
    obtain _ | ⟨b', m'⟩ := m'
    · cases length
    · exact congrArg Prod.fst (line walk.1 walk'.1 (ih walk.2 walk'.2 (Nat.succ.inj length) meet))

/-- Among any ancestors of `w` on a line, the furthest one leads to all the others. -/
theorem Unbranched.exists_top (line : Unbranched H G) (U : V → Prop) (i : ℕ) (w : V) :
    ∃ t, ∀ u, U u → Reaches H G i u w → U t ∧ Reaches H G i t u := by
  induction i with
  | zero =>
    refine ⟨w, ?_⟩
    rintro u hu ⟨m, short, -, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 short)
    exact ⟨hu, .refl _ _⟩
  | succ i ih =>
    by_cases far : ∃ t m, U t ∧ m.length = i + 1 ∧ IsWalk H G t m ∧ mdHash H t m = w
    · obtain ⟨t, m', ht, length, walk', meet'⟩ := far
      refine ⟨t, fun u _ ⟨m, short, walk, meet⟩ => ⟨ht, ?_⟩⟩
      rw [← List.take_append_drop (i + 1 - m.length) m'] at walk' meet'
      rw [isWalk_append] at walk'
      rw [mdHash_append] at meet'
      exact ⟨_, by rw [List.length_take]; omega, walk'.1,
        line.start_eq walk'.2 walk (by rw [List.length_drop]; omega) (meet'.trans meet.symm)⟩
    · obtain ⟨t, top⟩ := ih
      refine ⟨t, fun u hu ⟨m, short, walk⟩ => (top u hu ⟨m, ?_, walk⟩).imp_right (·.of_le i.le_succ)⟩
      have : m.length ≠ i + 1 := fun e => far ⟨u, m, hu, e, walk⟩
      omega

variable [Fintype V]

theorem Unbranched.count_ancestors (line : Unbranched H G) (i : ℕ) (v : V) : count (Reaches H G i · v) ≤ i + 1 := by
  refine (count_le_mul (q := fun _ : Fin (i + 1) => True) (k := 1)
    (r := fun k u => ∃ m : List Block, m.length = k ∧ IsWalk H G u m ∧ mdHash H u m = v) ?_ ?_).trans (by simp)
  · exact fun u ⟨m, short, walk⟩ => ⟨⟨m.length, Nat.lt_succ_of_le short⟩, trivial, m, rfl, walk⟩
  · exact fun k _ => count_le_one fun u u' ⟨m, hm, walk, meet⟩ ⟨m', hm', walk', meet'⟩ =>
      line.start_eq walk walk' (hm.trans hm'.symm) (meet.trans meet'.symm)

variable [Fintype Block]

/-- Within `j` steps above any vertex, the graph is unbranched except for `h` edges. -/
def Narrow (H : V × Block → V) (G : V × Block → Prop) (j h : ℕ) : Prop := ∀ v, ∃ merging : V × Block → Prop,
  count merging ≤ h ∧ Unbranched H fun x => G x ∧ Reaches H G j (H x) v ∧ ¬merging x

/-- (Monotonicity) Part of a narrow graph is narrow. -/
theorem Narrow.mono (narrow : Narrow H G j h) (sub : ∀ x, G' x → G x) : Narrow H G' j h := fun v => by
  obtain ⟨merging, few, line⟩ := narrow v
  refine ⟨merging, few, Set.InjOn.mono ?_ line⟩
  exact fun x hx => ⟨sub x hx.1, hx.2.1.mono sub, hx.2.2⟩

/-- The ancestors of `v` lie on `h + 1` lines, which end at `v` and at the tails of the merging edges. -/
theorem Narrow.lines (narrow : Narrow H G j h) (le : i ≤ j) (v : V) : ∃ (G' : V × Block → Prop) (ends : V → Prop),
    Unbranched H G' ∧ (∀ x, G' x → G x) ∧ count ends ≤ h + 1 ∧ ∀ u, Reaches H G i u v → ∃ w, ends w ∧ Reaches H G' i u w := by
  obtain ⟨merging, few, line⟩ := narrow v
  refine ⟨_, fun w => (∃ x, merging x ∧ w = x.1) ∨ w = v, line, fun _ hx => hx.1, ?_, ?_⟩
  · exact (count_le_add fun _ hw => hw).trans
      (add_le_add ((count_le_of_surj Prod.fst fun _ hw => hw).trans few) (count_eq v).le)
  · rintro u ⟨m, short, walk, meet⟩
    induction m generalizing u i with
    | nil => exact ⟨u, .inr meet, .refl _ _⟩
    | cons b m ih =>
      rw [List.length_cons] at short
      by_cases merges : merging (u, b)
      · exact ⟨u, .inl ⟨_, merges, rfl⟩, .refl _ _⟩
      · obtain ⟨w, hw, m', short', walk', meet'⟩ := ih (i := m.length) (by omega) _ le_rfl walk.2 meet
        exact ⟨w, hw, b :: m', by rw [List.length_cons]; omega, ⟨⟨walk.1, ⟨m, by omega, walk.2, meet⟩, merges⟩, walk'⟩, meet'⟩

/-- (Ancestors) Within `i` steps there are at most `i + 1` ancestors on each line. -/
theorem Narrow.count_ancestors (narrow : Narrow H G j h) (le : i ≤ j) (v : V) :
    count (Reaches H G i · v) ≤ (h + 1) * (i + 1) := by
  obtain ⟨G', ends, line, -, few, cover⟩ := narrow.lines le v
  exact (count_le_mul (r := fun w u => Reaches H G' i u w) cover fun w _ => line.count_ancestors i w).trans
    (mul_le_mul_of_nonneg_right few (by positivity))

/-- Any set of ancestors of `v` has `h + 1` members that lead to all the others. -/
theorem Narrow.exists_tops (narrow : Narrow H G j h) (le : i ≤ j) {v : V} {U : V → Prop} (above : ∀ u, U u → Reaches H G i u v) :
    ∃ tops : V → Prop, count tops ≤ h + 1 ∧ (∀ t, tops t → U t) ∧ ∀ u, U u → ∃ t, tops t ∧ Reaches H G i t u := by
  obtain ⟨G', ends, line, sub, few, cover⟩ := narrow.lines le v
  choose top spec using line.exists_top U i
  refine ⟨fun t => U t ∧ ∃ w, ends w ∧ t = top w, (count_le_of_surj top fun _ ht => ht.2).trans few, fun _ ht => ht.1,
    fun u hu => ?_⟩
  obtain ⟨w, hw, reaches⟩ := cover u (above u hu)
  exact ⟨top w, ⟨(spec w u hu reaches).1, w, hw, rfl⟩, (spec w u hu reaches).2.mono sub⟩

theorem IsRoot.eq_of_reaches {V : Type} {H : V × Block → V} {G : V × Block → Prop} {u v : V} (root : IsRoot H G v)
    (reaches : Reaches H G i u v) : u = v := by
  obtain ⟨m, -, walk, meet⟩ := reaches
  induction m generalizing u with
  | nil => exact meet
  | cons b m ih => exact (root _ walk.1 (ih walk.2 meet)).elim

/-- (Roots) There is at most one root on each line. -/
theorem Narrow.count_roots (narrow : Narrow H G j h) (le : i ≤ j) (v : V) :
    (count fun u => IsRoot H G u ∧ Reaches H G i u v) ≤ h + 1 := by
  obtain ⟨tops, few, -, cover⟩ := narrow.exists_tops le (U := fun u => IsRoot H G u ∧ Reaches H G i u v) fun _ hu => hu.2
  refine (count_mono fun u hu => ?_).trans few
  obtain ⟨t, top, reaches⟩ := cover u hu
  exact hu.1.eq_of_reaches reaches ▸ top

end ShortCollisions.MD
