import Foundations.Circuit.Boolean

/-! More closure properties of maps each of whose output bits has a small circuit. -/

noncomputable section

namespace Pke

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s t : ℕ}

theorem LocalCirc.comp_circ {g : β → γ} {f : α → β} (hg : LocalCirc g s) (hf : HasCirc f t) :
    LocalCirc (fun x => g (f x)) (s + t) := fun j => (hg j).comp hf

/-- Branching on a value that ranges over a finite type. -/
theorem LocalCirc.cases {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {f : ν → α → β} {a : α → ν}
    (ha : HasCirc a t) (h : ∀ v, LocalCirc (f v) s) :
    LocalCirc (fun x => f (a x) x) (t + Fintype.card ν * (s + len ν + 2)) := fun j => by
  simpa using HasCirc.cases (f := fun v x => bit j (f v x)) ha fun v => h v j

end Pke
