/-!
# A check of what a search finds

`foundOk search p` says that `p` holds of some value.  Compiled code takes the result of `search`, which is not trusted: a proof writes
it out and has the kernel check `p` of it (`foundOk_of`).

`searchOk search p` says that `p` holds of the result of `search` itself.  It is the form that note 000002 uses; no theorem of this note does.
-/
namespace Isa

variable {α : Type}

def sought.run (search : Unit → α) (_p : α → Bool) : α := search ()

@[implemented_by sought.run] def sought (search : Unit → α) (p : α → Bool) : α :=
  @Classical.epsilon α ⟨search ()⟩ fun a => p a = true

def foundOk (search : Unit → α) (p : α → Bool) : Bool := p (sought search p)

theorem foundOk_elim {search : Unit → α} {p : α → Bool} (h : foundOk search p = true) : ∃ a, p a = true := ⟨_, h⟩

theorem foundOk_of {search : Unit → α} {p : α → Bool} {a : α} (h : p a = true) : foundOk search p = true :=
  Classical.epsilon_spec (p := fun a => p a = true) ⟨a, h⟩

def searched (search : Unit → α) (_p : α → Bool) : α := search ()

noncomputable def searched.chosen (search : Unit → α) (p : α → Bool) : α :=
  @Classical.epsilon α ⟨search ()⟩ fun a => p a = true

def searchOk (search : Unit → α) (p : α → Bool) : Bool := p (searched search p)

theorem searchOk_elim {search : Unit → α} {p : α → Bool} (h : searchOk search p = true) : ∃ a, p a = true := ⟨_, h⟩

theorem searchOk_of {search : Unit → α} {p : α → Bool} (e : @searched = @searched.chosen) {a : α} (h : p a = true) : searchOk search p = true := by
  unfold searchOk
  rw [e]
  exact Classical.epsilon_spec (p := fun a => p a = true) ⟨a, h⟩

end Isa
