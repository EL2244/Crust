import NodeHiding.SpliceBound
open Classical
noncomputable section
namespace NodeHiding
open PrunedLedger Hide KeyedHops
variable {U Q : ℕ} (P : Params) (S : Scheme ℕ) {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
theorem World.drop_splice {s τ ξ E} (a : Fin Q → St → List Rc × Option Ob) (A) :
    ∀ R h B n, w.run P S splice s τ ξ E (fun q => a q.1 q.2.1) A R h B n = none →
      gameR P S E (sideHalting P True (fun _ => false) true s (w.prog τ a A n) R) h B = true := by
  induction A with
  | out b => intro _ _ _ _; nofun
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n
    simp only [World.run, World.prog]
    by_cases c0 : w.chk τ m o
    swap; · simp only [c0, false_and, not_false_eq_true, if_true, if_false]; nofun
    simp only [c0, true_and, if_true, sideHalting, gameR, askCm_run]
    generalize cmOf _ _ = cm
    by_cases c1 : Agree P R cm m
    swap; · rw [if_pos c1]; nofun
    rw [if_neg (not_not.mpr c1)]
    by_cases c3 : ∃ ch ∈ chains m, ∃ x ∈ forms ch, R.Splice cm x.2
    · rw [if_pos (And.intro c1 c3)]; exact fun _ => rfl
    rw [if_neg (show ¬ ∃ ch ∈ chains m, ∃ x ∈ forms ch, splice.f R cm B x.2 from c3), if_neg fun e : _ ∧ _ => c3 e.2,
      if_pos ⟨c1.1, c1.2.1, fair_of P (hl := splice) (fun _ _ _ _ => And.left) c1.2.2.choose_spec c3⟩]
    simp only [gameR]
    generalize moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
    · exact ih _ _ _ _ _ _
    · exact ih _ _ _ _ _ _
    · split_ifs with d e
      exacts [e.1.elim, ih _ _ _ _ _ _, nofun]
end NodeHiding
