import EarlyWarning.Statements.Sanity
import EarlyWarning.Programs.Runs

/-! # A loop that counts down -/

namespace EarlyWarning

variable {ops : Set (ℕ → ℕ → ℕ)} {I : Interface} {In V : Type} {O : I.Oracles} {x : In → ℕ}

/-- A loop whose body takes one step and lowers its condition by one. -/
theorem halts_countdown_iff {c : Operand In V} {i : Instruction ops I In V} {bound : ℕ} (one : i.steps = 1)
    (lowers : ∀ s, c.value x s ≠ 0 → c.value x s < bound → ∃ s', i.run O x s = .pure s' ∧ c.value x s' + 1 = c.value x s)
    (T : ℕ) (s : State V) (small : c.value x s < bound) : Halts O x [.whileDo c [.instruction i]] s T ↔ 2 * c.value x s + 1 ≤ T := by
  induction T using Nat.strong_induction_on generalizing s with | _ T ih =>
  obtain _ | T := T
  · exact iff_of_false nofun (by omega)
  by_cases zero : c.value x s = 0
  · exact iff_of_true ⟨_, .whileDo (by rw [ite_eq_right (not_not.2 zero)]; exact .halt)⟩ (by omega)
  obtain ⟨s', run, lower⟩ := lowers s zero small
  have mem {s''} : s'' ∈ (i.run O x s).support ↔ s'' = s' := by rw [run, Law.support_pure, Finset.mem_singleton]
  constructor
  · intro halts
    obtain ⟨μ, rest⟩ := halts.whileDo
    rw [ite_eq_left zero] at rest
    cases rest with | @instruction _ _ _ T _ rest =>
    have := (ih T (by omega) s' (by omega)).1 ⟨_, rest s' (mem.2 rfl)⟩
    omega
  · intro enough
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + i.steps := ⟨T - 1, by omega⟩
    obtain ⟨μ, rest⟩ := (ih T (by omega) s' (by omega)).2 (by omega)
    exact ⟨_, .whileDo (by rw [ite_eq_left zero]; exact .instruction (μ := fun _ => μ) fun _ h => mem.1 h ▸ rest)⟩

theorem loops_take_steps : LoopsTakeSteps := fun O x s T small => by
  refine halts_countdown_iff (c := .register ()) rfl
    (fun s (pos : s.register () ≠ 0) (small : s.register () < 2 ^ 16) => ⟨_, rfl, ?_⟩) T s small
  show (s.set () ((s.register () * 1 + 65535) % 2 ^ 16)).register () + 1 = s.register ()
  rw [State.set_register, ite_eq_left rfl]
  omega

end EarlyWarning
