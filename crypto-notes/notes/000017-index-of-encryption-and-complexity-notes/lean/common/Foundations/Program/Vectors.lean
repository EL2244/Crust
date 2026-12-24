import Foundations.Program.Closure

/-! More closure properties of maps all of whose output bits have parity programs. -/

noncomputable section

namespace Pke

variable {α β : Type} [Bits α] [Bits β] {S T : ℕ}

theorem HasProgs.add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : HasProgs f S) (hg : HasProgs g T) :
    HasProgs (fun x => f x + g x) (S + T + 1) :=
  fun j => ((hf j).add (hg j)).congr fun _ => LinearBits.bit_add j _ _

/-- Branching on a value that ranges over a finite type. -/
theorem HasProgs.cases {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {f : ν → α → β} {a : α → ν} (ha : HasProgs a T)
    (h : ∀ v, HasProgs (f v) S) : HasProgs (fun x => f (a x) x) (Fintype.card ν * (S + len ν * (T + 1)) + 1) :=
  fun j => HasProg.cases (f := fun v x => bit j (f v x)) ha fun v => h v j

end Pke
