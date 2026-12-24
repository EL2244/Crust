import CircuitBounds.Switching.Cells
/-!
# Growing a tree that weakly represents a DNF

The tree is grown from the root. `P` is what the answers so far say about the assignment.
-/
namespace CircuitBounds.Switching
variable {V C : Type}

/-- Once `P` is known, `D` more questions settle `F`. -/
def SimpleGiven (Ψ : Constraints V) (F : DNF V) (P : (V → Bool) → Prop) (D : ℕ) : Prop :=
  ∃ T : Tree V, T.height ≤ D ∧ (∀ β, T.Branch β true → ∃ θ ∈ F, ∀ y, P y → β.Holds y → Term.Holds θ y) ∧
    ∀ β, T.Branch β false → ∀ θ ∈ F, Ψ.OneImplies fun y => P y → β.Holds y → ¬Term.Holds θ y

namespace SimpleGiven
variable {Ψ : Constraints V} {F : DNF V} {P P' : (V → Bool) → Prop} {D D' : ℕ}

theorem isSimple (h : SimpleGiven Ψ F P D) (always : ∀ y, P y) : F.IsSimple Ψ D := by
  obtain ⟨T, height, one, zero⟩ := h
  exact ⟨T, height, fun β hβ => (one β hβ).imp fun θ h => ⟨h.1, fun y => h.2 y (always y)⟩,
    fun β hβ θ hθ => (zero β hβ θ hθ).mono fun y h => h (always y)⟩

theorem mono (h : SimpleGiven Ψ F P D) (more : ∀ y, P' y → P y) : SimpleGiven Ψ F P' D := by
  obtain ⟨T, height, one, zero⟩ := h
  exact ⟨T, height, fun β hβ => (one β hβ).imp fun θ h => ⟨h.1, fun y hy => h.2 y (more y hy)⟩,
    fun β hβ θ hθ => (zero β hβ θ hθ).mono fun y h hy => h (more y hy)⟩

theorem le (h : SimpleGiven Ψ F P D) (le : D ≤ D') : SimpleGiven Ψ F P D' := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

/-- Stop with the output 1. -/
theorem accept {θ : Term V} (mem : θ ∈ F) (holds : ∀ y, P y → θ.Holds y) : SimpleGiven Ψ F P D :=
  ⟨.leaf true, Nat.zero_le _, fun _ _ => ⟨θ, mem, fun y hy _ => holds y hy⟩, nofun⟩

/-- Stop with the output 0. -/
theorem reject (fails : ∀ θ ∈ F, Ψ.OneImplies fun y => P y → ¬Term.Holds θ y) : SimpleGiven Ψ F P D :=
  ⟨.leaf false, Nat.zero_le _, nofun, fun _ _ θ hθ => (fails θ hθ).mono fun _ h hy _ => h hy⟩

/-- Answers that falsify a constraint rule out every term. -/
theorem caught (h : Ψ.OneImplies fun y => ¬P y) : SimpleGiven Ψ F P D :=
  reject fun _ _ => h.mono fun _ h hy => (h hy).elim

theorem ask (a : Atom V) (next : ∀ b, SimpleGiven Ψ F (fun y => P y ∧ a.eval y = b) D) : SimpleGiven Ψ F P (D + 1) := by
  choose T height one zero using next
  refine ⟨.query a T, Nat.succ_le_succ (max_le (height _) (height _)), fun β hβ => ?_, fun β hβ θ hθ => ?_⟩
  · cases hβ with
    | query b rest =>
      obtain ⟨θ, hθ, holds⟩ := one b _ rest
      exact ⟨θ, hθ, fun y hy hβ => holds y ⟨hy, by simpa using (Term.holds_cons.1 hβ).1⟩ (Term.holds_cons.1 hβ).2⟩
  · cases hβ with
    | query b rest =>
      exact (zero b _ rest θ hθ).mono fun y fails hy hβ =>
        fails ⟨hy, by simpa using (Term.holds_cons.1 hβ).1⟩ (Term.holds_cons.1 hβ).2

theorem askAll (questions : List (Atom V))
    (next : ∀ y₀, SimpleGiven Ψ F (fun y => P y ∧ ∀ a ∈ questions, a.eval y = a.eval y₀) D) :
    SimpleGiven Ψ F P (D + questions.length) := by
  induction questions generalizing P with
  | nil => exact (next fun _ => false).mono fun y hy => ⟨hy, nofun⟩
  | cons a rest ih =>
    refine ask a fun b => ih fun y₀ => ?_
    by_cases possible : ∃ y₁, a.eval y₁ = b ∧ ∀ a' ∈ rest, a'.eval y₁ = a'.eval y₀
    · obtain ⟨y₁, rfl, same⟩ := possible
      exact (next y₁).mono fun y ⟨⟨hy, first⟩, others⟩ =>
        ⟨hy, List.forall_mem_cons.2 ⟨first, fun a' mem => (others a' mem).trans (same a' mem).symm⟩⟩
    · exact caught (.inl fun y hy => possible ⟨y, hy.1.2, hy.2⟩)

/-- Three questions reveal the content of a cell, or else show that its constraint is false. -/
theorem askCell (cell : FreeCell Ψ) (next : ∀ a, SimpleGiven Ψ F (fun y => P y ∧ cell.constraint y ∧ cell.content y = a) D) :
    SimpleGiven Ψ F P (D + 3) := by
  refine (askAll cell.questions fun y₀ => ?_).le (Nat.add_le_add_left cell.few D)
  by_cases holds : cell.constraint y₀
  · exact (next (cell.content y₀)).mono fun y ⟨hy, same⟩ =>
      ⟨hy, (cell.determined y y₀ same).2.2 holds, (cell.determined y y₀ same).1⟩
  · exact caught (cell.implied.mono fun y h ⟨_, same⟩ => holds ((cell.determined y y₀ same).2.1 h))

theorem askCells (cell : C → FreeCell Ψ) (S : Finset C)
    (next : ∀ x : C → Content,
      SimpleGiven Ψ F (fun y => P y ∧ ∀ v ∈ S, (cell v).constraint y ∧ (cell v).content y = x v) D) :
    SimpleGiven Ψ F P (D + 3 * S.card) := by
  classical
  induction S using Finset.induction generalizing P with
  | empty => exact (next default).mono fun y hy => ⟨hy, by simp⟩
  | insert v S new ih =>
    rw [Finset.card_insert_of_notMem new]
    refine askCell (cell v) fun a => ih fun x => (next (Function.update x v a)).mono fun y ⟨⟨hy, first⟩, others⟩ => ⟨hy, ?_⟩
    intro u hu
    obtain rfl | hu := Finset.mem_insert.1 hu
    · simpa using first
    · simpa [show u ≠ v from fun e => new (e ▸ hu)] using others u hu

end SimpleGiven
end CircuitBounds.Switching
