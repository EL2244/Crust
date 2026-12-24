import ShiftConjugacy.Obstruction.SignedSteps
/-!
# The residues are local

The number modulo k of a step RS → SR is read off its orbits of length at most k. So it depends only on the entries of R
and S that lie on short closed walks. This has three uses: long edges do not matter, vertices on no closed walk can be
left out, and the numbers of a block triangular step are the sums of those of its diagonal blocks.
-/
namespace ShiftConjugacy.SignGyration
open Finset Matrix
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- The walk ⋯ → u 0 → v 0 → u 1 → ⋯ follows non-zero entries of R and S in turn, and has period `j`. -/
structure ClosedWalk (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (j : ℕ) (u : ℤ → ι) (v : ℤ → κ) : Prop where
  pos : 0 < j
  period : Function.Periodic u j
  first : ∀ s, R (u s) (v s) ≠ 0
  second : ∀ s, S (v s) (u (s + 1)) ≠ 0

/-- The periodic points from which the number modulo k of the step is read. -/
noncomputable abbrev stepCycles (k : ℕ) (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) :=
  cycles (concat (graph a b (reduce k R)) (graph b a (reduce k S)))

/-- The path `x` passes the vertices with these numbers. -/
def Passes (x : ℤ → Edge ℕ × Edge ℕ) (u v : ℤ → ℕ) : Prop := ∀ s, (x s).1.src = u s ∧ (x s).2.src = v s

variable {k j : ℕ} {a : ι ↪ ℕ} {b : κ ↪ ℕ} {a' : ι' ↪ ℕ} {b' : κ' ↪ ℕ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ}
  {x : ℤ → Edge ℕ × Edge ℕ} {u : ℤ → ι} {v : ℤ → κ}

/-- The edges of a path join the vertices that it passes. -/
theorem edges_of_passes (hx : x ∈ stepCycles k a b R S j) (h : Passes x (a ∘ u) (b ∘ v)) (s : ℤ) :
    ((x s).1.tgt = b (v s) ∧ (x s).1.num < reduce k R (u s) (v s)) ∧
      (x s).2.tgt = a (u (s + 1)) ∧ (x s).2.num < reduce k S (v s) (u (s + 1)) := by
  obtain ⟨mem, next⟩ := (mem_cycles.1 hx).1 s
  obtain ⟨first, second, meet⟩ := mem_concat.1 mem
  obtain ⟨i, j, hi, hj, lt⟩ := mem_graph.1 first
  obtain ⟨j', i', hj', hi', lt'⟩ := mem_graph.1 second
  obtain rfl := a.injective (hi.symm.trans (h s).1)
  obtain rfl := b.injective (hj.symm.trans (meet.trans (h s).2))
  obtain rfl := b.injective (hj'.symm.trans (h s).2)
  obtain rfl := a.injective (hi'.symm.trans (next.trans (h _).1))
  exact ⟨⟨hj, lt⟩, hi', lt'⟩

/-- A periodic point follows a closed walk. -/
theorem exists_closedWalk (hx : x ∈ stepCycles k a b R S j) :
    ∃ u v, Passes x (a ∘ u) (b ∘ v) ∧ ClosedWalk R S j u v := by
  obtain ⟨path, p⟩ := mem_cycles.1 hx
  choose u _ hu _ using fun s => mem_graph.1 (mem_concat.1 (path s).1).1
  choose v _ hv _ using fun s => mem_graph.1 (mem_concat.1 (path s).1).2.1
  have h : Passes x (a ∘ u) (b ∘ v) := fun s => ⟨hu s, hv s⟩
  refine ⟨u, v, h, p.pos, fun s => a.injective ?_, fun s e => ?_, fun s e => ?_⟩
  · rw [← hu, ← hu]; exact congrArg (·.1.src) (Periods.periodic_iff_shift_eq.2 p.self s)
  · simpa [reduce, e] using (edges_of_passes hx h s).1.2
  · simpa [reduce, e] using (edges_of_passes hx h s).2.2

/-- A path of one step is a path of any other that has the same entries along the way. -/
theorem mem_stepCycles_of_entries {R' : Matrix ι' κ' ℤ} {S' : Matrix κ' ι' ℤ} {u' : ℤ → ι'} {v' : ℤ → κ'}
    (hx : x ∈ stepCycles k a b R S j) (h : Passes x (a ∘ u) (b ∘ v)) (h' : Passes x (a' ∘ u') (b' ∘ v'))
    (same : ∀ s, R (u s) (v s) = R' (u' s) (v' s) ∧ S (v s) (u (s + 1)) = S' (v' s) (u' (s + 1))) :
    x ∈ stepCycles k a' b' R' S' j := by
  obtain ⟨path, p⟩ := mem_cycles.1 hx
  refine mem_cycles.2 ⟨fun s => ⟨?_, (path s).2⟩, p⟩
  obtain ⟨first, second⟩ := edges_of_passes hx h s
  simp only [reduce, Matrix.map_apply, same s] at first second
  exact mem_concat.2 ⟨mem_graph.2 ⟨u' s, v' s, (h' s).1, first.1.trans ((h s).2.symm.trans (h' s).2), first.2⟩,
    mem_graph.2 ⟨v' s, u' (s + 1), (h' s).2, second.1.trans ((h _).1.symm.trans (h' _).1), second.2⟩,
    (mem_concat.1 (path s).1).2.2⟩

theorem stepClass_apply :
    stepClass a b R S k = signGyration k (stepCycles k a b R S) (reading name) (reading name ∘ regroup) := rfl

/-- Two steps with the same short periodic points have the same number. -/
theorem stepClass_of_cycles {R' : Matrix ι' κ' ℤ} {S' : Matrix κ' ι' ℤ}
    (h : ∀ j ≤ k, stepCycles k a b R S j = stepCycles k a' b' R' S' j) :
    stepClass a b R S k = stepClass a' b' R' S' k :=
  signGyration_bijOn id (fun j hj => by unfold stepCycles at h; rw [h j hj]; exact Set.bijOn_id _)
    (fun _ _ _ => rfl) fun _ _ _ => rfl

/-! ## Long falls -/

/-- R does not climb, and S climbs by at most one level. -/
structure ClimbsSlowly (level : ι → ℕ) (R S : Matrix ι ι ℤ) : Prop where
  first : ∀ i j, level i < level j → R i j = 0
  second : ∀ i j, level i + 1 < level j → S i j = 0

/-- **Long edges do not matter.** A closed walk that falls more than k levels at once needs more than k steps to climb
back. -/
theorem stepClass_of_levels {level : ι → ℕ} {R S R' S' : Matrix ι ι ℤ} (h : ClimbsSlowly level R S)
    (h' : ClimbsSlowly level R' S') (same : ∀ i j, level i ≤ level j + k → R i j = R' i j ∧ S i j = S' i j) :
    stepClass a a R S k = stepClass a a R' S' k := by
  suffices sub : ∀ {R S R' S' : Matrix ι ι ℤ}, ClimbsSlowly level R S →
      (∀ i j, level i ≤ level j + k → R i j = R' i j ∧ S i j = S' i j) →
      ∀ j ≤ k, stepCycles k a a R S j ⊆ stepCycles k a a R' S' j from
    stepClass_of_cycles fun j hj =>
      Subset.antisymm (sub h same j hj) (sub h' (fun i j l => (same i j l).imp .symm .symm) j hj)
  intro R S R' S' h same j hj x hx
  obtain ⟨u, v, passes, w⟩ := exists_closedWalk hx
  have first s := not_lt.1 (mt (h.first _ _) (w.first s))
  have second s := not_lt.1 (mt (h.second _ _) (w.second s))
  refine mem_stepCycles_of_entries hx passes passes fun s => ?_
  have climb (n : ℕ) : level (u (s + (n + 1 : ℕ))) ≤ level (u (s + 1)) + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (second _).trans (Nat.succ_le_succ ((first _).trans ih))
  have := climb (j - 1)
  rw [Nat.sub_add_cancel w.pos, w.period] at this
  have := first s
  have := second s
  have := w.pos
  exact ⟨(same _ _ (by omega)).1, (same _ _ (by omega)).2⟩

/-! ## Blocks -/

theorem stepCycles_submatrix (e : ι' ↪ ι) (f : κ' ↪ κ) :
    stepCycles k (e.trans a) (f.trans b) (R.submatrix e f) (S.submatrix f e) j ⊆ stepCycles k a b R S j := fun _ hx =>
  let ⟨u, v, h, _⟩ := exists_closedWalk hx
  mem_stepCycles_of_entries (u' := e ∘ u) (v' := f ∘ v) hx h h fun _ => ⟨rfl, rfl⟩

theorem mem_stepCycles_submatrix {e : ι' ↪ ι} {f : κ' ↪ κ} (hx : x ∈ stepCycles k a b R S j)
    (h : Passes x (a ∘ u) (b ∘ v)) (inside : ∀ s, u s ∈ Set.range e ∧ v s ∈ Set.range f) :
    x ∈ stepCycles k (e.trans a) (f.trans b) (R.submatrix e f) (S.submatrix f e) j := by
  choose u' hu using fun s => (inside s).1
  choose v' hv using fun s => (inside s).2
  obtain rfl : e ∘ u' = u := funext hu
  obtain rfl : f ∘ v' = v := funext hv
  exact mem_stepCycles_of_entries (u' := u') (v' := v') hx h h fun _ => ⟨rfl, rfl⟩

/-- **Vertices that are on no closed walk can be left out.** -/
theorem stepClass_submatrix (e : ι' ↪ ι) (f : κ' ↪ κ)
    (inside : ∀ j u v, ClosedWalk R S j u v → ∀ s, u s ∈ Set.range e ∧ v s ∈ Set.range f) :
    stepClass a b R S = stepClass (e.trans a) (f.trans b) (R.submatrix e f) (S.submatrix f e) :=
  funext fun _ => stepClass_of_cycles fun j _ => Subset.antisymm
    (fun _ hx => let ⟨u, v, h, w⟩ := exists_closedWalk hx; mem_stepCycles_submatrix hx h (inside j u v w))
    (stepCycles_submatrix e f)

theorem word_lt_of_head {L : Type} [LinearOrder L] {y y' : ℤ → L} (hj : 0 < j) (h : y 0 < y' 0) :
    word j y < word j y' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [word, List.range_succ_eq_map, List.map_cons]
  exact List.cons_lt_cons_iff.2 (.inl h)

/-- If one set of orbits comes before the other in both readings, their numbers add. -/
theorem signGyration_union {E L : Type} [LinearOrder L] [DecidableEq (ℤ → E)] {P Q : ℕ → Finset (ℤ → E)}
    {f g : (ℤ → E) → ℤ → L}
    (before : ∀ j, ∀ x ∈ P j, ∀ y ∈ Q j, necklace j (f x) < necklace j (f y) ∧ necklace j (g x) < necklace j (g y)) :
    signGyration k (fun j => P j ∪ Q j) f g = signGyration k P f g + signGyration k Q f g := by
  have split j (φ : (ℤ → E) → ZMod k) :
      ∑ x ∈ bases j (P j ∪ Q j) f, φ x = ∑ x ∈ bases j (P j) f, φ x + ∑ x ∈ bases j (Q j) f, φ x := by
    simp only [bases, sum_filter]
    exact sum_union (disjoint_left.2 fun x hP hQ => lt_irrefl _ (before j x hP x hQ).1)
  rw [signGyration, signGyration, signGyration, add_add_add_comm, ← sum_add_distrib]
  refine congrArg₂ _ (split k _) (sum_congr rfl fun j _ => ?_)
  simp only [sign, split]
  refine congrArg₂ _ (sum_congr rfl fun x hx => add_eq_left.2 ?_) (sum_congr rfl fun x hx => add_eq_right.2 ?_) <;>
    refine sum_eq_zero fun y hy => ite_eq_right fun h => ?_
  · exact lt_asymm h.2 (before j x (mem_of_mem_bases hx) y (mem_of_mem_bases hy)).2
  · exact lt_asymm h.1 (before j y (mem_of_mem_bases hy) x (mem_of_mem_bases hx)).1

/-- The first block is numbered before the second. -/
def InOrder (a : ι ⊕ ι' ↪ ℕ) : Prop := ∀ i i', a (.inl i) < a (.inr i')

variable {R' : Matrix ι' κ' ℤ} {S' : Matrix κ' ι' ℤ} {X : Matrix ι κ' ℤ} {Y : Matrix κ ι' ℤ}

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
/-- A walk cannot return from the second block to the first, so a closed walk stays in one of them. -/
theorem ClosedWalk.in_one_block {u v} (w : ClosedWalk (fromBlocks R X 0 R') (fromBlocks S Y 0 S') j u v) :
    (∀ s, u s ∈ Set.range Sum.inl ∧ v s ∈ Set.range Sum.inl) ∨
      ∀ s, u s ∈ Set.range Sum.inr ∧ v s ∈ Set.range Sum.inr := by
  have first s : (u s).isRight → (v s).isRight := by
    have := w.first s
    revert this; cases u s <;> cases v s <;> simp
  have second s : (v s).isRight → (u (s + 1)).isRight := by
    have := w.second s
    revert this; cases u (s + 1) <;> cases v s <;> simp
  by_cases h : ∃ s, (u s).isRight
  · obtain ⟨s₀, h⟩ := h
    have later {s} (h : (u s).isRight) (n : ℕ) : (u (s + n)).isRight := by
      induction n with
      | zero => simpa using h
      | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact second _ (first _ ih)
    have all (n : ℤ) : (u (s₀ + n)).isRight := by
      induction n using Int.induction_on with
      | zero => exact later h 0
      | succ n _ => exact later h (n + 1)
      | pred n ih => have := w.pos; rw [← w.period]; convert later ih (j - 1) using 3; omega
    refine .inr fun s => ?_
    have hu : (u s).isRight := by simpa using all (s - s₀)
    have hv := first s hu
    revert hu hv; cases u s <;> cases v s <;> simp
  · refine .inl fun s => ?_
    have hu := not_exists.1 h s
    have hv := mt (second s) (not_exists.1 h _)
    revert hu hv; cases u s <;> cases v s <;> simp

/-- If no closed walk meets both blocks, the orbits of the step are those of its two diagonal blocks. -/
theorem stepClass_two_blocks {a : ι ⊕ ι' ↪ ℕ} {b : κ ⊕ κ' ↪ ℕ} (ha : InOrder a) (hb : InOrder b) {R S}
    (apart : ∀ j u v, ClosedWalk R S j u v →
      (∀ s, u s ∈ Set.range (Sum.inl : ι → ι ⊕ ι') ∧ v s ∈ Set.range (Sum.inl : κ → κ ⊕ κ')) ∨
      ∀ s, u s ∈ Set.range Sum.inr ∧ v s ∈ Set.range Sum.inr) {R₁ S₁ R₂ S₂}
    (e₁ : R.submatrix Function.Embedding.inl Function.Embedding.inl = R₁)
    (f₁ : S.submatrix Function.Embedding.inl Function.Embedding.inl = S₁)
    (e₂ : R.submatrix Function.Embedding.inr Function.Embedding.inr = R₂)
    (f₂ : S.submatrix Function.Embedding.inr Function.Embedding.inr = S₂) :
    stepClass a b R S k = stepClass (.trans .inl a) (.trans .inl b) R₁ S₁ k +
      stepClass (.trans .inr a) (.trans .inr b) R₂ S₂ k := by
  classical
  have union : stepCycles k a b R S = fun j =>
      stepCycles k (.trans .inl a) (.trans .inl b) R₁ S₁ j ∪ stepCycles k (.trans .inr a) (.trans .inr b) R₂ S₂ j := by
    subst e₁ f₁ e₂ f₂
    refine funext fun j => Subset.antisymm (fun x hx => ?_)
      (union_subset (stepCycles_submatrix _ _) (stepCycles_submatrix _ _))
    obtain ⟨u, v, h, w⟩ := exists_closedWalk hx
    rcases apart j u v w with inside | inside
    · exact mem_union_left _ (mem_stepCycles_submatrix hx h inside)
    · exact mem_union_right _ (mem_stepCycles_submatrix hx h inside)
  rw [stepClass_apply, stepClass_apply, stepClass_apply, union]
  refine signGyration_union fun j x hx y hy => ?_
  obtain ⟨u, v, h, w⟩ := exists_closedWalk hx
  obtain ⟨u', v', h', -⟩ := exists_closedWalk hy
  constructor <;> refine word_lt_of_head w.pos (List.cons_lt_cons_iff.2 (.inl ?_))
  · exact (h _).1.trans_lt ((ha _ _).trans_eq (h' _).1.symm)
  · exact (h _).2.trans_lt ((hb _ _).trans_eq (h' _).2.symm)

/-- **The numbers of a block triangular step are the sums of those of its diagonal blocks.** -/
theorem stepClass_fromBlocks {a : ι ⊕ ι' ↪ ℕ} {b : κ ⊕ κ' ↪ ℕ} (ha : InOrder a) (hb : InOrder b) :
    stepClass a b (fromBlocks R X 0 R') (fromBlocks S Y 0 S') =
      stepClass (.trans .inl a) (.trans .inl b) R S + stepClass (.trans .inr a) (.trans .inr b) R' S' :=
  funext fun _ => stepClass_two_blocks ha hb (R₁ := R) (S₁ := S) (R₂ := R') (S₂ := S')
    (fun _ _ _ w => w.in_one_block) rfl rfl rfl rfl

end ShiftConjugacy.SignGyration
