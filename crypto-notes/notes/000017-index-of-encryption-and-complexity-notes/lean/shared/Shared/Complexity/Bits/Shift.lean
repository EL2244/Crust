import Shared.Complexity.Bits.Projection

/-! Shifts, the maps in which each output bit is a literal or a constant. -/

noncomputable section

namespace Complexity

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ]

/-- Each output bit is the sum of a constant and a wire that is an input bit or a constant. -/
@[fun_prop] def IsShift (f : α → β) : Prop := ∀ j, ∃ u ∈ inputs α, ∃ c, ∀ x, bit j (f x) = u x + c

theorem IsShift.wire {f : α → β} (h : IsShift f) {w : β → F2} (hw : w ∈ inputs β) :
    ∃ u ∈ inputs α, ∃ c, ∀ x, w (f x) = u x + c := by
  rcases hw with ⟨j, rfl⟩ | ⟨c, rfl⟩
  · exact h j
  · exact ⟨_, const_mem_inputs c, 0, fun _ => (add_zero _).symm⟩

@[fun_prop] theorem IsProj.isShift {f : α → β} (h : IsProj f) : IsShift f :=
  fun j => ⟨_, h j, 0, fun _ => (add_zero _).symm⟩
@[fun_prop] theorem IsShift.id : IsShift fun x : α => x := IsProj.id.isShift
@[fun_prop] theorem IsShift.const (c : β) : IsShift fun _ : α => c := (IsProj.const c).isShift
@[fun_prop] theorem IsShift.comp {g : β → γ} {f : α → β} (hg : IsShift g) (hf : IsShift f) :
    IsShift fun x => g (f x) := fun j => by
  obtain ⟨w, hw, c, e⟩ := hg j
  obtain ⟨u, hu, d, e'⟩ := hf.wire hw
  exact ⟨u, hu, d + c, fun x => by rw [e, e', add_assoc]⟩
@[fun_prop] theorem IsShift.apply {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] (i : ι) :
    IsShift fun x : ∀ i, δ i => x i := (IsProj.apply i).isShift
@[fun_prop] theorem IsShift.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, IsShift fun x => f x i) : IsShift fun x i => f x i := fun j => h j.1 j.2
@[fun_prop] theorem IsShift.fst {f : α → β × γ} (h : IsShift f) : IsShift fun x => (f x).1 := fun j => h (.inl j)
@[fun_prop] theorem IsShift.snd {f : α → β × γ} (h : IsShift f) : IsShift fun x => (f x).2 := fun j => h (.inr j)
@[fun_prop] theorem IsShift.prodMk {f : α → β} {g : α → γ} (hf : IsShift f) (hg : IsShift g) :
    IsShift fun x => (f x, g x) := fun j => j.casesOn hf hg
@[fun_prop] theorem IsShift.ite (c : Prop) [Decidable c] {f g : α → β} (hf : IsShift f) (hg : IsShift g) :
    IsShift fun x => if c then f x else g x := by split_ifs <;> assumption
@[fun_prop] theorem IsShift.add_const [AddCommGroup β] [LinearBits β] {f : α → β} (h : IsShift f) (c : β) :
    IsShift fun x => f x + c := fun j => by
  obtain ⟨u, hu, d, e⟩ := h j
  exact ⟨u, hu, d + bit j c, fun x => by rw [LinearBits.bit_add, e, add_assoc]⟩
@[fun_prop] theorem IsShift.const_add [AddCommGroup β] [LinearBits β] {f : α → β} (c : β) (h : IsShift f) :
    IsShift fun x => c + f x := by simpa only [add_comm c] using h.add_const c
@[fun_prop] theorem IsShift.sumElim {ι κ : Type} [Finite ι] [Finite κ] {f : α → ι → β} {g : α → κ → β}
    (hf : IsShift f) (hg : IsShift g) : IsShift fun x => Sum.elim (f x) (g x) :=
  IsShift.pi fun i => i.casesOn (fun i => (IsShift.apply i).comp hf) fun i => (IsShift.apply i).comp hg
/-- Any function of a single bit is a shift. -/
theorem IsShift.of_F2 (f : F2 → β) : IsShift f := fun j => by
  by_cases h : bit j (f 0) = bit j (f 1)
  · exact ⟨_, const_mem_inputs 0, bit j (f 0), fun x => by rcases F2.eq_zero_or_one x with rfl | rfl <;> simp [h]⟩
  · refine ⟨_, bit_mem_inputs (α := F2) (Classical.choice ⟨()⟩), bit j (f 0), fun x => ?_⟩
    rcases F2.eq_zero_or_one x with rfl | rfl
    · simp
    · rw [bit_F2, add_comm, F2.add_one_eq_of_ne (Ne.symm h)]

end Complexity
