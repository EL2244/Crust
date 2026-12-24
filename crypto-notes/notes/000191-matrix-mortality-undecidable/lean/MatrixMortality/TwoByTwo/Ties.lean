import MatrixMortality.TwoByTwo.Matrices

/-!
# Four primes rule out accidents (Section 5.3)

Marks can cancel at the prime `p_j` only if two of them tie for farthest in the direction `j`. Think of the upper convex
hull of the marks as a fence: its posts are the leading marks, and a tie is a panel. A fence has fewer panels than
posts. Each phase of the walk supplies at most one post. So a path with `σ` switches has ties in at most `σ` of the four
directions.
-/

namespace MatrixMortality.TwoByTwo

open Complexity Finset Classical

variable {f : Point →₀ ℤ} {i j : Fin 4} {x y y' : Point}

/-! ## A fence has fewer panels than posts -/

/-- `y` is a marked point, and no marked point is farther in the direction `j`. -/
def Leads (f : Point →₀ ℤ) (j : Fin 4) (y : Point) : Prop := f y ≠ 0 ∧ ∀ y', f y' ≠ 0 → height j y' ≤ height j y

/-- The posts: the points that lead in some direction. -/
noncomputable def leaders (f : Point →₀ ℤ) : Finset Point := {y ∈ f.support | ∃ j, Leads f j y}

/-- The panels: the directions in which two points lead. -/
noncomputable def ties (f : Point →₀ ℤ) : Finset (Fin 4) := {j | ∃ y y', Leads f j y ∧ Leads f j y' ∧ y.2 < y'.2}

theorem mem_leaders : y ∈ leaders f ↔ ∃ j, Leads f j y := by
  simp only [leaders, mem_filter, Finsupp.mem_support_iff]
  exact and_iff_right_of_imp fun ⟨_, h⟩ => h.1

theorem Leads.unique (h : Leads f j y) (h' : Leads f j y') (noTie : j ∉ ties f) : y = y' := by
  simp only [ties, mem_filter, mem_univ, true_and, not_exists, not_and, not_lt] at noTie
  have second : y.2 = y'.2 := le_antisymm (noTie _ _ h' h) (noTie _ _ h h')
  exact Prod.ext (by simpa [height_apply, second] using le_antisymm (h'.2 y h.1) (h.2 y' h'.1)) second

/-- As the direction turns upward, so does the leader. -/
theorem Leads.snd_le (h : Leads f i y) (h' : Leads f j y') (lt : i < j) : y.2 ≤ y'.2 := by
  have here := h.2 y' h'.1
  have there := h'.2 y h.1
  simp only [height_apply] at here there
  exact le_of_mul_le_mul_left (a := (j.val - i.val : ℤ)) (by linarith) (by omega)

/-- There are fewer ties than leaders. -/
theorem card_ties_le (f : Point →₀ ℤ) : #(ties f) ≤ #(leaders f) - 1 := by
  rcases (ties f).eq_empty_or_nonempty with empty | nonempty
  · simp [empty]
  have ends (j) (h : j ∈ ties f) : ∃ y y', Leads f j y ∧ Leads f j y' ∧ y.2 < y'.2 := (mem_filter.1 h).2
  choose! lower upper hl hu lt using ends
  have rises (i) (hi : i ∈ ties f) (j) (hj : j ∈ ties f) (h : i < j) : (upper i).2 < (upper j).2 :=
    ((hu i hi).snd_le (hl j hj) h).trans_lt (lt j hj)
  -- The upper ends of the panels are distinct, and none of them is the lower end of the first panel.
  obtain ⟨j₀, first, least⟩ := exists_min_image _ id nonempty
  rw [← card_erase_of_mem (mem_leaders.2 ⟨_, hl j₀ first⟩)]
  refine card_le_card_of_injOn upper (fun j hj => mem_erase.2 ⟨fun eq => ?_, mem_leaders.2 ⟨j, hu j hj⟩⟩)
    fun i hi j hj eq => ?_
  · rcases (show j₀ ≤ j from least j hj).eq_or_lt with rfl | later
    · exact (lt _ first).ne' (congrArg Prod.snd eq)
    · exact ((lt _ first).trans (rises _ first j hj later)).ne' (congrArg Prod.snd eq)
  · exact le_antisymm (not_lt.1 fun h => (rises j hj i hi h).ne' (congrArg Prod.snd eq))
      (not_lt.1 fun h => (rises i hi j hj h).ne (congrArg Prod.snd eq))

/-! ## Each phase supplies at most one post -/

/-- The marks of one phase. They are small, and of any two of them, one is ahead in all four directions. -/
structure IsTrail (f : Point →₀ ℤ) : Prop where
  small : ∀ y, |f y| ≤ 17
  ordered : ∀ y y', f y ≠ 0 → f y' ≠ 0 → y ≠ y' → ∃ i, Onward i (y' - y)

theorem isTrail_zero : IsTrail 0 := ⟨by simp, by simp⟩

/-- A trail can be extended backward by one mark. -/
theorem IsTrail.cons {i : ℕ} {c : ℤ} (h : IsTrail f) (small : |c| ≤ 17) (ahead : ∀ y, f y ≠ 0 → Onward i (y - x)) :
    IsTrail (.single x c + f) := by
  have new : f x = 0 := by_contra fun ne => (ahead x ne).height_ne_zero 0 (by simp)
  have behind (y) (ne : f y ≠ 0) : Onward (i + 1) (x - y) := fun j => by
    have := ahead y ne j
    rw [map_sub] at this ⊢
    grind
  constructor <;> simp only [Finsupp.add_apply, Finsupp.single_apply]
  · intro y
    by_cases eq : x = y
    · simpa [← eq, new]
    · simpa [eq] using h.small y
  · intro y y' hy hy' ne
    by_cases eq : x = y
    · exact ⟨i, eq ▸ ahead y' (by grind)⟩
    by_cases eq' : x = y'
    · exact ⟨i + 1, eq' ▸ behind y (by grind)⟩
    · exact h.ordered y y' (by grind) (by grind) ne

/-- A sum of `k` trails has at most `k` leaders: among the unerased marks on one trail, one hides the others in every
direction. -/
theorem card_leaders_le {trails : List (Point →₀ ℤ)} (h : ∀ g ∈ trails, IsTrail g) :
    #(leaders trails.sum) ≤ trails.length := by
  have onTrail (y) (hy : y ∈ leaders trails.sum) : ∃ g ∈ trails, g y ≠ 0 := by
    obtain ⟨j, marked, -⟩ := mem_leaders.1 hy
    contrapose! marked
    clear h hy
    induction trails <;> simp_all
  choose! trail mem marked using onTrail
  refine (card_le_card_of_injOn trail (fun y hy => List.mem_toFinset.2 (mem y hy)) fun y hy y' hy' same => ?_).trans
    (List.toFinset_card_le _)
  by_contra ne
  obtain ⟨i, onward⟩ := (h _ (mem y hy)).ordered y y' (marked y hy) (same ▸ marked y' hy') ne
  obtain ⟨j, leads⟩ := mem_leaders.1 hy
  obtain ⟨j', leads'⟩ := mem_leaders.1 hy'
  have := leads.2 y' leads'.1
  have := leads'.2 y leads.1
  have := And.intro (onward j) (onward j')
  simp only [map_sub] at this
  split at this <;> omega

theorem abs_sum_trails_le {trails : List (Point →₀ ℤ)} (h : ∀ g ∈ trails, IsTrail g) (y : Point) :
    |trails.sum y| ≤ 17 * trails.length := by
  induction trails with
  | nil => simp
  | cons g trails ih =>
    obtain ⟨hg, rest⟩ := List.forall_mem_cons.1 h
    rw [List.sum_cons, Finsupp.add_apply, List.length_cons, Nat.cast_succ]
    linarith [abs_add_le (g y) (trails.sum y), hg.small y, ih rest]

variable {M : CounterMachine 2} {s t : Vertex M} {e : Edge (Vertex M) Move} {π l : List (Edge (Vertex M) Move)}

/-- The number of switches in a sequence of edges. -/
def switches (l : List (Edge (Vertex M) Move)) : ℕ := l.countP fun e => e.src.phase != e.dst.phase

@[simp] theorem switches_nil : switches ([] : List (Edge (Vertex M) Move)) = 0 := rfl

@[simp] theorem switches_append : switches (π ++ l) = switches π + switches l := List.countP_append

theorem switches_cons (he : e ∈ Steady M) (l : List (Edge (Vertex M) Move)) :
    e.src.phase + switches (e :: l) = e.dst.phase + switches l := by
  simp only [switches, List.countP_cons, bne_iff_ne]
  rcases he.2 with h | ⟨h, -⟩ <;> split <;> omega

theorem phase_add_switches (h : IsPath (Steady M) s π t) : s.phase + switches π = t.phase := by
  induction h with
  | nil => rfl
  | cons he _ ih => rw [switches_cons he, ih]

/-- The marks of a path form one trail that goes onward from the start, and one more for each switch. -/
theorem exists_trails (h : IsPath (Steady M) s π t) (x : Point) : ∃ (f : Point →₀ ℤ) (later : List (Point →₀ ℤ)),
    marks x π = (f :: later).sum ∧ later.length = switches π ∧ (∀ g ∈ f :: later, IsTrail g) ∧
      ∀ y, f y ≠ 0 → Onward s.phase (y - x) := by
  induction h generalizing x with
  | nil => exact ⟨0, [], by simp [isTrail_zero]⟩
  | @cons e π t he _ ih =>
    obtain ⟨f, later, sum, length, trails, ahead⟩ := ih (x + e.label.step)
    obtain ⟨trail, trails⟩ := List.forall_mem_cons.1 trails
    set f' := Finsupp.single (x + e.label.step) e.label.mark + f with hf'
    replace trails : ∀ g ∈ f' :: later, IsTrail g := List.forall_mem_cons.2 ⟨trail.cons he.1 ahead, trails⟩
    replace sum : marks x (e :: π) = (f' :: later).sum := by simp [sum, hf', add_assoc]
    have count := switches_cons he π
    rcases he.2 with switch | ⟨same, onward⟩
    · exact ⟨0, f' :: later, by rw [sum]; simp, by rw [List.length_cons]; omega,
        List.forall_mem_cons.2 ⟨isTrail_zero, trails⟩, by simp⟩
    · refine ⟨f', later, sum, by omega, trails, fun y hy => ?_⟩
      by_cases eq : x + e.label.step = y
      · rwa [← eq, add_sub_cancel_left]
      · have := (same ▸ ahead y (by simpa [hf', Finsupp.single_apply, eq] using hy)).add onward
        rwa [← sub_sub, sub_add_cancel] at this

/-- Three switches cannot spoil all four directions. -/
theorem exists_index_notMem {bad : Finset (Fin 4)} (h : #bad ≤ 3) : ∃ j, j ∉ bad := by
  by_contra! all
  simp [eq_univ_of_forall all] at h

/-! ## Without a tie, the farthest mark sets the valuation -/

namespace Choices

variable (C : Choices M)

/-- The term of the farthest mark has a smaller valuation than all the others, so the sum has its valuation. -/
theorem ν_value (ne : f ≠ 0) (small : ∀ y, |f y| < C.p j) (noTie : j ∉ ties f) :
    ∃ k : ℤ, ν (C.p j) (C.value f) = (8 * k : ℤ) := by
  obtain ⟨y, hy, farthest⟩ := exists_max_image f.support (height j) (Finsupp.support_nonempty_iff.2 ne)
  have leads (y') (hy' : y' ∈ f.support) (le : height j y ≤ height j y') : Leads f j y' :=
    ⟨Finsupp.mem_support_iff.1 hy', fun z hz => (farthest z (Finsupp.mem_support_iff.2 hz)).trans le⟩
  have term (y) (hy : y ∈ f.support) : ν (C.p j) (f y • C.μ (-y)) = (8 * -height j y : ℤ) := by
    rw [zsmul_eq_mul, (ν _).map_mul, ν_of_abs_lt (Finsupp.mem_support_iff.1 hy) (small y), zero_add, ν_μ, map_neg]
  rw [value, Finsupp.linearCombination_apply, Finsupp.sum, ← add_sum_erase _ _ hy]
  refine ⟨_, (AddValuation.map_add_eq_of_lt_left _ ?_).trans (term y hy)⟩
  rw [term y hy]
  refine AddValuation.map_lt_sum _ WithTop.coe_ne_top fun y' hy' => ?_
  obtain ⟨other, hy'⟩ := mem_erase.1 hy'
  have behind : ¬height j y ≤ height j y' := fun le => other ((leads y' hy' le).unique (leads y hy le_rfl) noTie)
  rw [term y' hy', WithTop.coe_lt_coe]
  omega

/-- The index `j` is good for `π` if `π` is balanced, or if `b_π ≠ 0` and 8 divides its valuation at `p_j`. -/
def Good (π : List (Edge (Vertex M) Move)) (j : Fin 4) : Prop :=
  Balanced π ∨ ∃ k : ℤ, ν (C.p j) (C.value (marks 0 π)) = (8 * k : ℤ)

/-- **Lemma 5.4.** If a path has `σ` switches, then at most `σ` of the four indices are not good for it. -/
theorem few_not_good (h : IsPath (Steady M) s π t) :
    ∃ bad : Finset (Fin 4), #bad ≤ switches π ∧ ∀ j ∉ bad, C.Good π j := by
  obtain ⟨f, later, sum, length, trails, -⟩ := exists_trails h 0
  have posts := card_leaders_le trails
  have small := abs_sum_trails_le trails
  rw [← sum, List.length_cons, length] at posts small
  refine ⟨ties (marks 0 π), (card_ties_le _).trans (by omega), fun j noTie => ?_⟩
  refine or_iff_not_imp_left.2 fun unbalanced => C.ν_value unbalanced (fun y => (small y).trans_lt ?_) noTie
  have := phase_add_switches h
  have := t.phase_le
  have := C.large j
  have := C.five_le
  omega

/-- **No accidents (5.3).** The map of a path fixes 0 if and only if the path erases all its marks. -/
theorem fixes_zero_iff_balanced (h : IsPath (Steady M) s π t) : C.unwrapped s π t • origin = origin ↔ Balanced π := by
  have entry : C.unwrapped s π t 0 1 = 0 ↔ C.value (marks 0 π) = 0 := by simp [C.unwrapped_path h]
  obtain ⟨bad, few, good⟩ := C.few_not_good h
  obtain ⟨j, hj⟩ := exists_index_notMem (bad := bad) (by have := phase_add_switches h; have := t.phase_le; omega)
  rw [fixes_origin_iff, entry]
  exact ⟨fun zero => (good j hj).resolve_right fun ⟨_, val⟩ => WithTop.top_ne_coe (by rw [← val, zero]; simp),
    fun balanced => by rw [balanced, map_zero]⟩

end Choices

end MatrixMortality.TwoByTwo
