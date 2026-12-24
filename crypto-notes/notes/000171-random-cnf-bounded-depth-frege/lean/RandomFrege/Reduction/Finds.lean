import RandomFrege.Search
/-!
# Building searches

Rules for putting a search together from steps, on the assumption that every gate it queries is correct.
-/
namespace RandomFrege
variable {V G α β : Type}

theorem Search.Within.mono {T : Search G α} {s t : ℕ} (h : T.Within s) (le : s ≤ t) : T.Within t := by
  induction h generalizing t with
  | output => exact .output
  | query _ ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    exact .query fun answer => ih answer (by omega)

namespace OrCircuit

/-- With `t` queries, one either meets an incorrect gate or finds an `a` with `P ℓ a`, whatever the labeling `ℓ` is. -/
def Finds (Γ : OrCircuit V G) (t : ℕ) (P : Labeling V G → α → Prop) : Prop :=
  ∃ T : Search G α, T.Within t ∧ ∀ ℓ, T.MeetsNoLie Γ ℓ → P ℓ (T.run Γ ℓ)

/-- With `t` queries, one meets an incorrect gate unless the labeling has the property `P`. -/
abbrev Checks (Γ : OrCircuit V G) (t : ℕ) (P : Labeling V G → Prop) : Prop := Γ.Finds t fun ℓ (_ : Unit) => P ℓ

variable {Γ : OrCircuit V G} {s t : ℕ} {P P' : Labeling V G → α → Prop} {Q : Labeling V G → β → Prop}
  {C : Labeling V G → Prop}

theorem Finds.output (a : α) (h : ∀ ℓ, P ℓ a) : Γ.Finds t P := ⟨.output a, .output, fun ℓ _ => h ℓ⟩

theorem Finds.query (g : G) : Γ.Finds 1 fun ℓ n => Γ.Correct ℓ g ∧ (Γ.inputs g).findIdx ℓ.value = n :=
  ⟨.query g fun answer => .output answer.2, .query fun _ => .output, fun _ h => ⟨h.1, rfl⟩⟩

theorem Finds.imp (h : Γ.Finds t P) (imp : ∀ ℓ a, P ℓ a → P' ℓ a) : Γ.Finds t P' :=
  let ⟨T, within, finds⟩ := h
  ⟨T, within, fun ℓ honest => imp ℓ _ (finds ℓ honest)⟩

theorem Finds.mono (h : Γ.Finds s P) (le : s ≤ t) : Γ.Finds t P :=
  let ⟨T, within, finds⟩ := h
  ⟨T, within.mono le, finds⟩

/-- Run one search, and then another that depends on what it found. -/
theorem Finds.andThen (h : Γ.Finds s P) (next : ∀ a, Γ.Finds t fun ℓ b => P ℓ a → Q ℓ b) : Γ.Finds (t + s) Q := by
  obtain ⟨T, within, finds⟩ := h
  suffices Γ.Finds (t + s) fun ℓ b => T.MeetsNoLie Γ ℓ ∧ (P ℓ (T.run Γ ℓ) → Q ℓ b) from this.imp fun ℓ _ h =>
    h.2 (finds ℓ h.1)
  clear finds
  induction within with
  | output => exact ((next _).mono (Nat.le_add_right ..)).imp fun _ _ h => ⟨trivial, h⟩
  | @query _ g _ _ ih =>
    choose rest within finds using ih
    exact ⟨.query g rest, .query within, fun ℓ ⟨correct, honest⟩ => (finds _ ℓ honest).imp_left (⟨correct, ·⟩)⟩

theorem Finds.and (h : Γ.Finds s P) (check : Γ.Checks t C) : Γ.Finds (t + s) fun ℓ a => P ℓ a ∧ C ℓ :=
  h.andThen fun a => (check.andThen (t := 0) fun _ => .output a fun _ hC hP => ⟨hP, hC⟩).mono (by omega)

theorem checks_correct (g : G) : Γ.Checks 1 fun ℓ => Γ.Correct ℓ g :=
  (Finds.query g).andThen (t := 0) fun _ => .output () fun _ h => h.1

theorem checks_all {l : List α} (h : ∀ a ∈ l, Γ.Checks t fun ℓ => P ℓ a) :
    Γ.Checks (l.length * t) fun ℓ => ∀ a ∈ l, P ℓ a := by
  induction l with
  | nil => exact .output () (by simp)
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    exact ((h.1.and (ih h.2)).mono (Nat.succ_mul ..).ge).imp fun _ _ => List.forall_mem_cons.2

end OrCircuit
end RandomFrege
