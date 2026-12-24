import Mathlib
/-!
# Straight-line programs

A circuit is described by the things that it computes, without numbering its gates. `Step premises w` says that one step
yields `w` from the premises. What has been computed can be used any number of times.
-/
namespace CircuitBounds
variable {α β I : Type}

/-- `Builds Step A cost B`: starting from `A`, at most `cost` steps yield all of `B`. -/
inductive Builds (Step : List α → α → Prop) : Set α → ℕ → Set α → Prop
  | done {A cost B} : B ⊆ A → Builds Step A cost B
  | next {A cost B premises w} : Step premises w → (∀ p ∈ premises, p ∈ A) → Builds Step (insert w A) cost B →
      Builds Step A (cost + 1) B

namespace Builds
variable {Step : List α → α → Prop} {A A' B B' C : Set α} {a b : ℕ} {w : α}

theorem of_mem (h : w ∈ A) : Builds Step A a {w} := .done (Set.singleton_subset_iff.2 h)

theorem step {premises : List α} (h : Step premises w) (known : ∀ p ∈ premises, p ∈ A) : Builds Step A 1 {w} :=
  .next h known (.of_mem (Set.mem_insert _ _))

theorem mono (h : Builds Step A a B) (more : A ⊆ A') (le : a ≤ b) (fewer : B' ⊆ B) : Builds Step A' b B' := by
  induction h generalizing A' b with
  | done sub => exact .done (fewer.trans (sub.trans more))
  | next step known _ ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact .next step (fun p hp => more (known p hp)) (ih (Set.insert_subset_insert more) (by omega) fewer)

theorem le (h : Builds Step A a B) (le : a ≤ b) : Builds Step A b B := h.mono subset_rfl le subset_rfl

theorem weaken (h : Builds Step A a B) (more : A ⊆ A') : Builds Step A' a B := h.mono more le_rfl subset_rfl

theorem subset (h : Builds Step A a B) (fewer : B' ⊆ B) : Builds Step A a B' := h.mono subset_rfl le_rfl fewer

/-- One program after another. The second may use all that was there before, and the results of the first. -/
theorem bind (first : Builds Step A a B) (second : ∀ S, A ⊆ S → B ⊆ S → Builds Step S b C) : Builds Step A (a + b) C := by
  induction first with
  | done sub => exact (second _ subset_rfl sub).le (Nat.le_add_left _ _)
  | next step known _ ih =>
    rw [Nat.add_right_comm]
    exact .next step known (ih fun S old => second S ((Set.subset_insert _ _).trans old))

theorem union (first : Builds Step A a B) (second : Builds Step A b C) : Builds Step A (a + b) (B ∪ C) :=
  first.bind fun _ old hB => (second.weaken old).bind (b := 0) fun _ old hC => .done (Set.union_subset (hB.trans old) hC)

/-- Stages `0, …, m`, each of which is built from the one before. -/
theorem iterate (stage : ℕ → Set α) (m : ℕ) (start : stage 0 ⊆ A)
    (next : ∀ t < m, ∀ S, A ⊆ S → stage t ⊆ S → Builds Step S a (stage (t + 1))) : Builds Step A (m * a) (stage m) := by
  induction m with
  | zero => exact .done start
  | succ m ih =>
    rw [Nat.succ_mul]
    exact (ih fun t lt => next t (by omega)).bind (next m (by omega))

/-- Parts that are built in order, each from all the earlier ones. -/
theorem inOrder {m : ℕ} (part : Fin m → Set α)
    (next : ∀ g S, A ⊆ S → (∀ g' < g, part g' ⊆ S) → Builds Step S a (part g)) : Builds Step A (m * a) (⋃ g, part g) := by
  refine (iterate (fun t => {w | ∃ g : Fin m, g.val < t ∧ w ∈ part g}) m (by simp) fun t lt S old earlier => ?_).subset ?_
  · refine (next ⟨t, lt⟩ S old fun g hg w hw => earlier ⟨g, hg, hw⟩).bind (b := 0) fun S' old new => .done ?_
    rintro w ⟨g, hg, hw⟩
    obtain hg | rfl := Nat.lt_succ_iff_lt_or_eq.1 hg
    exacts [old (earlier ⟨g, hg, hw⟩), new hw]
  · exact Set.iUnion_subset fun g w hw => ⟨g, g.isLt, hw⟩

theorem iUnion [Fintype I] {part : I → Set α} (h : ∀ i, Builds Step A a (part i)) :
    Builds Step A (Fintype.card I * a) (⋃ i, part i) :=
  (inOrder (fun j => part ((Fintype.equivFin I).symm j)) fun _ _ old _ => (h _).weaken old).subset
    ((Fintype.equivFin I).symm.surjective.iUnion_comp part).ge

theorem range [Fintype I] {w : I → α} (h : ∀ i, Builds Step A a {w i}) :
    Builds Step A (Fintype.card I * a) (Set.range w) :=
  Set.iUnion_singleton_eq_range w ▸ iUnion h

/-- A program can be carried out with steps of another kind, if each value `w` is held as a set `code w` and each step can be
imitated at cost `b`. -/
theorem simulate {Step' : List β → β → Prop} {A' : Set β} (h : Builds Step A a B) (code : α → Set β)
    (start : ∀ w ∈ A, code w ⊆ A')
    (imitate : ∀ premises w, Step premises w → ∀ S, A' ⊆ S → (∀ p ∈ premises, code p ⊆ S) → Builds Step' S b (code w)) :
    Builds Step' A' (a * b) {v | ∃ w ∈ B, v ∈ code w} := by
  induction h generalizing A' with
  | done sub => exact .done fun v ⟨w, hw, hv⟩ => start w (sub hw) hv
  | next step known _ ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    refine (imitate _ _ step A' subset_rfl fun p hp => start p (known p hp)).bind fun S old new => ?_
    refine ih ?_ fun premises w step S' more => imitate premises w step S' (old.trans more)
    rintro w (rfl | hw)
    exacts [new, (start w hw).trans old]

end Builds
end CircuitBounds
