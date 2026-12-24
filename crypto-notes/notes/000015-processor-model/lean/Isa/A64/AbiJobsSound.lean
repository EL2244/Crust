import Isa.A64.AbiJobs
import Isa.A64.AbiSound
import Isa.Sym.Sound
/-! # Soundness of `A64.check`: an entry that passes meets the procedure call standard -/
namespace Isa.A64
open Isa Core X86 Sym

theorem checkFrom_at {p : Program} {e : Entry} {f1 f2 w a} : ∀ {n}, checkFrom p e f1 f2 w a n = true →
    ∀ i, i < n → checkAt p e f1 f2 w (16 * (a + i)) = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkFrom, Bool.and_eq_true] at h
    by_cases c : i = n
    · rw [c]; exact h.1
    · exact checkFrom_at h.2 i (by omega)

/-- If the check of an AArch64 entry succeeds, the contracts that it applies are valid, and the two word functions
meet the specification, then the function meets it under the procedure call standard (`Aapcs`). -/
theorem Entry.aapcs {env : Env} {p : Program} {e : Entry} {f1 f2 : Fn} {w : Wiring} {F : Calls} {spec}
    (hl : Loaded env p) (h : check p e f1 f2 w = true)
    (h1 : ∀ u ∈ e.first.uses, u.Valid env p F) (h2 : ∀ u ∈ e.second.uses, u.Valid env p F)
    (hw : WordSpec w (f1.eval F) (f2.eval F) (f1.Pre F) (f2.Pre F) spec) : Aapcs env p e.sig spec := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine aapcs_of_cases e.m h.1.1 h.1.2 fun r hr h0 => ?_
  have := checkFrom_at h.2 (r / 16) (by omega)
  rw [show 16 * (0 + r / 16) = r by omega] at this
  unfold checkAt at this
  split at this
  · rename_i c1 g1 c2 g2 e1 e2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩ := this
    exact aapcsAt_of_check (check_sound hl e1 h1) (check_sound hl e2 h2) ha hw
  · cases this

end Isa.A64
