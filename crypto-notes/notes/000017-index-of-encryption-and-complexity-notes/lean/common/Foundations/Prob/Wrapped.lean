import Mathlib
import Foundations.Prob.Queries

/-! Wrapping every query of an oracle circuit in a circuit. -/

noncomputable section

namespace Pke

variable {Q R Q' R' α β : Type} [Bits Q] [Bits R] [Bits Q'] [Bits R'] [Bits α] [Bits β] {s s' t : ℕ}

/-- The oracle is simulated: each answer is computed from the query and a single answer of another oracle. -/
theorem QueryCirc.wrap [Nonempty Q] {A : (Q' → R') → α → β} (h : QueryCirc A s) {q : Q' → Q} {r : R × Q' → R'}
    (hq : IsProj q) (hr : HasCirc r t) (le : s * (t + 1) ≤ s') :
    QueryCirc (fun O => A fun x => r (O (q x), x)) s' := by
  obtain ⟨circ, p, hp, determined⟩ := h
  obtain ⟨idle⟩ := ‹Nonempty Q›
  have fewer : s ≤ s' := (Nat.le_mul_of_pos_right s t.succ_pos).trans le
  refine ⟨(circ.wrap hq hr).mono le,
    fun j O x => if h : j.1 < s then q (p ⟨j, h⟩ (fun y => r (O (q y), y)) x) else idle, fun j => ?_,
    fun O O' x same => determined _ _ x fun j => ?_⟩
  · dsimp only
    split_ifs with h
    · exact fun δ _ O c hO => hq.comp_circ ((((hp ⟨j, h⟩).wrap hq hr).mono le) δ O c hO)
    · exact (IsProj.const idle).hasCirc.oracleCirc
  · have := same (j.castLE fewer)
    simp only [Fin.val_castLE, j.2, dite_true, Fin.eta] at this
    rw [this]

end Pke
