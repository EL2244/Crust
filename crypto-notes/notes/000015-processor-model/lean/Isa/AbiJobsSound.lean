import Isa.AbiJobs
import Isa.AbiSound
import Isa.Sym.Sound
/-! # Soundness of the check of a System V function -/
namespace Isa
open Core X86 Sym

theorem Entry.checkFrom_at {p : Program} {e : Entry} {f1 f2 w a} : ∀ {n}, e.checkFrom p f1 f2 w a n = true →
    ∀ i, i < n → e.checkAt p f1 f2 w (16 * (a + i) + 8) = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [Entry.checkFrom, Bool.and_eq_true] at h
    by_cases c : i = n
    · rw [c]; exact h.1
    · exact Entry.checkFrom_at h.2 i (by omega)

/-- If the check of an entry succeeds, the contracts that it applies are valid, and the two word functions
meet the specification, then the function meets it under the System V convention (`SysV`). -/
theorem Entry.sysV {env : Env} {p : Program} {e : Entry} {f1 f2 : Fn} {w : Wiring} {F : Calls} {spec}
    (hl : Loaded env p) (h : e.check p f1 f2 w = true)
    (h1 : ∀ u ∈ e.first.uses, u.Valid env p F) (h2 : ∀ u ∈ e.second.uses, u.Valid env p F)
    (hw : WordSpec w (f1.eval F) (f2.eval F) (f1.Pre F) (f2.Pre F) spec) : SysV env p e.sig spec := by
  simp only [Entry.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine Abi.sysV_of_cases e.m h.1.1 h.1.2 fun r hr h8 => ?_
  have := Entry.checkFrom_at h.2 (r / 16) (by omega)
  rw [show 16 * (0 + r / 16) + 8 = r by omega] at this
  unfold Entry.checkAt at this
  split at this
  · rename_i c1 g1 c2 g2 e1 e2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩ := this
    exact Abi.sysVAt_of_check (check_sound hl e1 h1) (check_sound hl e2 h2) ha hw
  · cases this

end Isa
