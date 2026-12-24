import QuantumSponge.Circuit.Memory

/-! # Deciding where the answer comes from -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset Iteration
variable [Family]

section
variable {p : Parameters} (z : p.Point) (y : p.State) (μ : p.Records)

/-- The path that the search finds, or the root if it finds none. -/
def foundPath : Path p.r := (p.scheme.found z μ).getD []

/-- Its state, if its value is `y`. -/
def foundState : p.State := if foundPath z μ = [] then p.iv else Word.setPart p.r y (Word.part p.r p.c z.2)

/-- The path from whose state the answer comes, or the root if it comes from the database. -/
def target : Path p.r := (p.scheme.edgeOf z y μ).elim [] (source (p.scheme.prim.point z))

/-- What is added to that state to give the answer. -/
def offset : p.State := (p.scheme.edgeOf z y μ).elim 0 fun edge => if z.1 then addBlock 0 edge.2 else 0

theorem isLeft_point : (p.scheme.prim.point z).isLeft = !z.1 := by obtain ⟨_ | _, x⟩ := z <;> rfl

theorem sought_point : p.scheme.sought (p.scheme.prim.point z) = Word.part p.r p.c z.2 := by obtain ⟨_ | _, x⟩ := z <;> rfl

theorem live_foundPath : Live μ.1 (foundPath z μ) := by
  unfold foundPath
  cases h : p.scheme.found z μ with
  | none => exact .inl rfl
  | some q => exact (search_eq_some.1 h).holds.elim .inl live_of_label

/-- The query is answered from the tree. -/
abbrev UsesTree : Prop := ¬p.scheme.found z μ = none ∧ (z.1 = true ∧ ¬foundPath z μ = [] ∧ foundState z y μ = z.2 ∨
  ¬z.1 = true ∧ addBlock (foundState z y μ) (Word.resize p.r (foundState z y μ + z.2)) = z.2)

theorem edgeOf_eq : p.scheme.edgeOf z y μ = if UsesTree z y μ then
    some (if z.1 then ((foundPath z μ).dropLast, bin p.r (digit (foundPath z μ) - 1))
      else (foundPath z μ, Word.resize p.r (foundState z y μ + z.2)))
    else none := by
  rw [Scheme.edgeOf]
  obtain found | ⟨q, found⟩ := Option.eq_none_or_eq_some (p.scheme.found z μ)
  · exact (congrArg (Option.bind · _) found).trans (ite_eq_right fun h => h.1 found).symm
  · refine (congrArg (Option.bind · _) found).trans ?_
    have path : foundPath z μ = q := by rw [foundPath, found]; rfl
    have state : p.scheme.stateAt q y (p.scheme.sought (p.scheme.prim.point z)) = foundState z y μ := by
      rw [sought_point, foundState, path, stateAt]
      by_cases root : q = []
      · rw [ite_eq_left root, ite_eq_left root]
      · rw [ite_eq_right root, ite_eq_right root, ite_eq_right id]
    refine Option.ext fun ⟨k, m⟩ => ?_
    rw [Option.bind_some, edgeAt_eq_some, state, Option.ite_none_right_eq_some, UsesTree, path, found]
    generalize foundState z y μ = s
    obtain ⟨_ | _, x⟩ := z
    · have block : Word.resize p.r (s + addBlock s m) = m := funext fun i => by
        rw [Word.resize, Word.bit_of_lt _ (by omega), Pi.add_apply, addBlock, Word.bit_val, CharTwo.add_cancel_left]
      refine ⟨?_, fun ⟨⟨_, h⟩, eq⟩ => ?_⟩
      · rintro ⟨rfl, (rfl : addBlock s m = x), -⟩
        simp [block]
      · cases eq
        exact ⟨rfl, (h.resolve_left (by simp)).2, id⟩
    · refine ⟨?_, fun ⟨⟨_, h⟩, eq⟩ => ?_⟩
      · rintro ⟨rfl, (rfl : s = x)⟩
        simp
      · obtain ⟨-, ne, same⟩ := h.resolve_right (by simp)
        obtain ⟨q, m, rfl⟩ := q.eq_nil_or_concat'.resolve_left ne
        cases eq
        exact ⟨by simp, same⟩

theorem target_eq : target z y μ = if UsesTree z y μ then
    if z.1 then (foundPath z μ).dropLast else foundPath z μ ++ [Word.resize p.r (foundState z y μ + z.2)] else [] := by
  rw [target, edgeOf_eq]
  by_cases h : UsesTree z y μ
  · rw [ite_eq_left h, ite_eq_left h]; obtain ⟨_ | _, x⟩ := z <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- The path found holds an inner part, so the parent of the target stays in the tree whatever is written to the target. -/
theorem live_parent_target : Live μ.1 (target z y μ).dropLast := by
  rw [target_eq]
  split_ifs
  · exact (live_foundPath z μ).prefix ((List.dropLast_prefix _).trans (List.dropLast_prefix _))
  · rw [List.dropLast_concat]; exact live_foundPath z μ
  · exact .inl rfl

end

variable {X α : Parameters → Type} [∀ p, Bits (α p)] {e : ∀ p, X p → α p} {μ : ∀ p : Parameters, X p → p.Records}
  {z : ∀ p : Parameters, X p → p.Point} {y : ∀ p : Parameters, X p → p.State}

theorem Cheap.inner (hy : Cheap e y) : Cheap e fun p x => Word.part p.r p.c (y p x) :=
  hy.wire (fun p => Word.part p.r p.c) fun _ => .pi fun _ => isProj_bit _

theorem Cheap.resize {w : Parameters → ℕ} {y : ∀ p, X p → Word (w p)} (hy : Cheap e y) (v : Parameters → ℕ) :
    Cheap e fun p x => Word.resize (v p) (y p x) := hy.wire (fun p => Word.resize (v p)) fun _ => .pi fun _ => isProj_bit _

theorem Cheap.setInner {g : ∀ p : Parameters, X p → Word p.c} (hy : Cheap e y) (hg : Cheap e g) :
    Cheap e fun p x => Word.setPart p.r (y p x) (g p x) :=
  (hy.pair hg).wire (fun p v => Word.setPart p.r v.1 v.2)
    fun _ => .pi fun i => .ite _ ((isProj_bit _).comp IsProj.id.snd) ((IsProj.apply i).comp IsProj.id.fst)

theorem Cheap.addBlock {m : ∀ p : Parameters, X p → Word p.r} (hy : Cheap e y) (hm : Cheap e m) :
    Cheap e fun p x => addBlock (y p x) (m p x) := hy.add narrow_state.affordable (hm.resize _)

/-- Step 1 is cheap. -/
theorem Knows.found (K : Knows e μ) (hz : Cheap e z) :
    (Locates e (fun p x => tree (μ p x).1) fun p x => foundPath (z p x) (μ p x)) ∧
    Test e fun p x => p.scheme.found (z p x) (μ p x) = none := by
  have forward : Test e fun p x => (p.scheme.prim.point (z p x)).isLeft = true := hz.fst.test.not.congr fun p x _ => by
    beta_reduce; rw [isLeft_point]; simp
  have sought := hz.snd.inner.congr fun p x => (sought_point (z p x)).symm
  exact K.cells.search (fun p => p.scheme.toIteration) forward
    (forward.and (sought.testEq narrow_inner (.const fun p : Parameters => p.scheme.inner p.scheme.iv))) (sought.scalar narrow_inner)

/-- So is the decision in step 3: whether to use the tree, which path, and what to add to its state. -/
theorem Knows.route (K : Knows e μ) (hz : Cheap e z) (hy : Cheap e y) :
    (Test e fun p x => p.scheme.edgeOf (z p x) (y p x) (μ p x) = none) ∧
    (Locates e (fun p x => tree (μ p x).1) fun p x => target (z p x) (y p x) (μ p x)) ∧
    Cheap e fun p x => offset (z p x) (y p x) (μ p x) := by
  obtain ⟨found, fails⟩ := K.found hz
  have shape := K.cells.shape
  have inverse := hz.fst.test
  have state : Cheap e fun p x => foundState (z p x) (y p x) (μ p x) :=
    found.isRoot.choose narrow_state (.const _) (hy.setInner hz.snd.inner)
  have block := (state.add narrow_state.affordable hz.snd).resize fun p => p.r
  have uses : Test e fun p x => UsesTree (z p x) (y p x) (μ p x) := fails.not.and
    ((inverse.and (found.isRoot.not.and (state.testEq narrow_state hz.snd))).or
      (inverse.not.and ((state.addBlock block).testEq narrow_state hz.snd)))
  have last := (found.digit.sub (.numeral 1)).word fun p => p.r
  have zero := Cheap.const (e := e) fun p : Parameters => (0 : p.State)
  refine ⟨uses.not.congr fun p x _ => ?_, (Locates.ite uses (Locates.ite inverse (shape.locatesParent found)
      (shape.locatesChild found (fun p x => (K.cells.mem p x).2 (live_foundPath _ _)) (block.scalar narrow_outer))) shape.locatesRoot).congr
      fun p x => (target_eq _ _ _).symm,
    (uses.choose narrow_state (inverse.choose narrow_state (zero.addBlock last) zero) zero).congr fun p x => ?_⟩
  · beta_reduce
    rw [edgeOf_eq]
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
  · rw [offset, edgeOf_eq]
    split_ifs <;> rfl

end QuantumSponge.Circuit
