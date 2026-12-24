import Words.Ball
/-! The challenge sampler in the form of a circuit: each byte of the stream comes with a flag that says whether it is kept. -/
namespace HiddenSigRelation
open Standards Standards.Fips204 Words.Ball

/-- Pairs (byte, flag); n is the number of bytes kept so far, of t. -/
def Flags (t : Nat) : Nat → List (Nat × Bool) → Prop
  | n, [] => n = t
  | n, (j, a) :: r => (a = true ↔ (n < t ∧ j ≤ 256 - t + n)) ∧ Flags t (if a then n + 1 else n) r
def kept (l : List (Nat × Bool)) : List Nat := (l.filter (·.2)).map (·.1)

theorem flags_pick {t} (ht : t ≤ 256) (l : List (Nat × Bool)) (n) (h : Flags t n l) :
    pick (256 - t + n) (l.map (·.1)) = kept l ∧ n + (kept l).length = t := by
  induction l generalizing n with
  | nil => exact ⟨rfl, h⟩
  | cons p l ih =>
    obtain ⟨j, _ | _⟩ := p
    · have := h.1
      rw [List.map_cons, pick, if_neg (by simp at this ⊢; omega)]
      exact ih n h.2
    · have := h.1.1 rfl
      obtain ⟨a, b⟩ := ih (n + 1) h.2
      rw [List.map_cons, pick, if_pos (by simp; omega), Nat.add_assoc, a]
      exact ⟨rfl, by rw [← b]; simp [kept]; omega⟩

theorem pick_flags {t} (ht : t ≤ 256) (bs : List Nat) (n) (h : n + (pick (256 - t + n) bs).length = t) :
    ∃ l, l.map (·.1) = bs ∧ Flags t n l := by
  induction bs generalizing n with
  | nil => exact ⟨[], rfl, h⟩
  | cons j bs ih =>
    rw [pick] at h
    split at h
    · obtain ⟨l, a, b⟩ := ih (n + 1) (by rw [← Nat.add_assoc]; rw [List.length_cons] at h; omega)
      exact ⟨(j, true) :: l, by simp [a], by simp; omega, b⟩
    · obtain ⟨l, a, b⟩ := ih n h
      exact ⟨(j, false) :: l, by simp [a], by simp; omega, b⟩

variable [P : ParameterSet] {n : Nat} {ρ : 𝔹 (lam / 4)}

/-- Right flags on n bytes of the stream give the output of SampleInBall. -/
theorem flags_sound {l} (e : l.map (·.1) = further ρ n) (h : Flags τ 0 l) :
    (capped n ρ).map coefficients = some (shuffle τ (signs ρ) 0 (fun _ => 0) (kept l)) := by
  obtain ⟨a, b⟩ := flags_pick (by have := P.range; omega) l 0 h
  rw [capped_eq, ← e, show pick (256 - τ) _ = _ from a, if_pos (by omega)]

/-- If SampleInBall stops within these bytes, right flags exist. -/
theorem flags_complete {c} (h : capped n ρ = some c) : ∃ l, l.map (·.1) = further ρ n ∧ Flags τ 0 l :=
  pick_flags (by have := P.range; omega) _ 0 ((Nat.zero_add _).trans (Option.ite_none_right_eq_some.1 h).1)

end HiddenSigRelation
#print axioms HiddenSigRelation.flags_sound
#print axioms HiddenSigRelation.flags_complete
