import NodeHiding.ByteGameRuns
/-! 𝒢 has no box: only halts read it. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding World
open PrunedLedger (Params Scheme Env)
variable {U Q : ℕ} (P : Params) (S : Scheme ℕ) {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)

/-- for halts that do not read the box (never, invalid, splice), the game does not depend on it, so wit is idle -/
theorem box_unread {hl : Halt U} (c : ∀ R cm B B' Y, hl.f R cm B Y ↔ hl.f R cm B' Y) (s v τ ξ) (E : Env U ℕ) (A) :
    ∀ R h B B' n, w.byte P S hl s v τ ξ E A R h B n = w.byte P S hl s v τ ξ E A R h B' n := by
  have m : ∀ h B B' m, (PrunedLedger.moveR P S E h B m).1 = (PrunedLedger.moveR P S E h B' m).1 ∧
      (PrunedLedger.moveR P S E h B m).2.1 = (PrunedLedger.moveR P S E h B' m).2.1 := fun h B B' m => by
    cases m <;> simp only [PrunedLedger.moveR] <;> (try split) <;> first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩
  induction A with
  | out b => intros; rfl
  | wit x y D k ih => intros; exact ih ..
  | move x o k ih =>
    intro R h B B' n
    simp only [byte, (m h B B' _).1, (m h B B' _).2, c _ _ B B',
      fun r a R h' => ih r a R h' (PrunedLedger.moveR P S E h B (x.move s)).2.2 (PrunedLedger.moveR P S E h B' (x.move s)).2.2]
end NodeHiding.HidingResults
