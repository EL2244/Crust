import KeysThatCompose.Formulas.Derivation
import KeysThatCompose.Formulas.RunningTime.Gadgets
import KeysThatCompose.Formulas.RunningTime.Wiring

/-! # The lines and rounds of a derivation are written down in polynomial time -/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Cryptography Derivations Formula

-- Points are deeply nested tables, so the terms for their codes are long.
set_option synthInstance.maxSize 1024

variable {α : Type} {e : α → Tree} {G X : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)]
  {places : α → Finset Position} {known : ∀ a, Finset (Literal (G a))} {x : ∀ a, X a} {A B : ∀ a, Formula (G a)}
  {lines : ∀ a, List (ℕ × Formula (G a))} {r k : α → ℕ} {v : ∀ a, Share (places a)}

/-! ## The timetable -/

@[ptime] theorem ptime_rounds (h : PTime e lines) : PTime e fun a => rounds (lines a) :=
  show PTime e fun a => ((lines a).map fun line => line.1).sum by ptime

@[ptime] theorem ptime_stage (hA : PTime e A) (h : PTime e lines) (hk : PTime e k) :
    PTime e fun a => stage (A a) (lines a) (k a) := by
  simp only [stage, steps]
  ptime

@[ptime] theorem ptime_beginning (hA : PTime e A) (h : PTime e lines) (hk : PTime e k) :
    PTime e fun a => beginning (A a) (lines a) (k a) := by
  unfold beginning steps
  ptime

/-! ## Lines and gates -/

variable [∀ a, Group (G a)] {H : ∀ a, ℕ → Subgroup (G a)} (hG : PGroup e G)
include hG

@[ptime] theorem ptime_labelOf (hA : PTime e A) (hv : PTime e v) : PTime e fun a => (A a).labelOf (v a) := by
  unfold Formula.labelOf
  ptime

@[ptime] theorem ptime_placesIn {l : ∀ a, List (Formula (G a))} (h : PTime e l) : PTime e fun a => placesIn (l a) := by
  unfold placesIn
  ptime

/-- There is one equation for the secret, and one for each half of each conjunction or disjunction. -/
@[ptime] theorem pscheme_scheme (hplaces : PTime e places) (hA : PTime e A) :
    PScheme e fun a => (A a).scheme (places a) := by
  classical
  have := Listed.coeFinset hplaces
  have := Listed.coeFinset (ptime_placesIn hG (l := fun a => [A a]) (by ptime))
  refine .of_forms (E := fun a => Option ({π // π ∈ placesIn [A a]} × Bool))
    (fun a i p => i.elim (p.2 (among (places a) []) + p.1) fun q => if ((A a).part q.1.1).IsLiteral then 0 else
      p.2 (among (places a) q.1.1) + p.2 (among (places a) (q.1.1 ++ [q.2])) +
        ((A a).part q.1.1).either * p.2 (among (places a) (q.1.1 ++ [!q.2])))
    (by ptime) (by ptime) (by ptime) (fun a i p q => ?_) fun a p => ?_
  · cases i <;> simp only [Option.elim, Prod.snd_add, Prod.fst_add, Pi.add_apply] <;> grind
  have splits (B : Formula (G a)) : ∀ s s₀ s₁, B.Splits s s₀ s₁ ↔
      ¬B.IsLiteral → s + s₀ + B.either * s₁ = 0 ∧ s + s₁ + B.either * s₀ = 0 := by
    cases B <;> simp only [Splits, isLiteral_lit, not_isLiteral_and, not_isLiteral_or, either] <;> decide
  have inner {π} (h : ¬((A a).part π).IsLiteral) := ((covers_of_mem (List.mem_singleton_self (A a))).inner h false).1
  rw [Option.forall]
  refine and_congr CharTwo.add_eq_zero.symm ?_
  simp only [Shares, splits, Prod.forall, Subtype.forall, Bool.forall_bool, Option.elim_some, ite_eq_left_iff,
    ← imp_and]
  exact forall_congr' fun π => ⟨fun h _ => h, fun h compound => h (inner compound) compound⟩

@[ptime] theorem ptime_servedBy (hr : PTime e r) (hA : PTime e A) (hB : PTime e B) (hv : PTime e v) :
    PTime e fun a => servedBy (r a) (A a) (B a) (v a) := by
  unfold servedBy
  ptime

@[ptime] theorem ptime_gateOf (hr : PTime e r) (hA : PTime e A) (hB : PTime e B) (hv : PTime e v) :
    PTime e fun a => gateOf (r a) (A a) (B a) (v a) := by
  unfold gateOf
  ptime

@[ptime] theorem ptime_nameOf {g : ∀ a, Gate (G a)} (hplaces : PTime e places) (hr : PTime e r) (hA : PTime e A)
    (hB : PTime e B) (hg : PTime e g) : PTime e fun a => nameOf (places a) (r a) (A a) (B a) (g a) := by
  have := Listed.coeFinset hplaces
  unfold nameOf
  ptime

variable [∀ a, Finite (G a)] (draw : PApprox (ext e fun _ => ℕ) fun p => uniformIn (H p.1 p.2))
  (hplaces : PTime e places) (hknown : PTime e known)
include draw hplaces hknown

@[ptime] theorem pline_line (hA : PTime e A) : PLine e fun a => (A a).line (S := known a) (places a) (H a) := by
  have := Listed.coeFinset hknown
  constructor <;> dsimp only [line] <;> ptime

/-! ## One step -/

variable [∀ a, DecidableEq (G a)] [∀ a, MulAction (G a) (X a)] (hX : PAction e G X) (hx : PTime e x)
  {held : ∀ a, Holding (Share (places a)) (Points (known a) (X a))}
include hX hx

section
variable (hr : PTime e r) (hA : PTime e A) (hB : PTime e B)
include hr hA hB

omit hplaces in
theorem pmove_moveAt :
    PMove (ext e fun _ => Position) fun p => moveAt (known p.1) (H p.1) (x p.1) (r p.1) (A p.1) (B p.1) p.2 :=
  have := Listed.coeFinset hknown
  open Classical in .ite (by ptime) (by ptime) ⟨.var, pliteral_meaning (by ptime) (by ptime) (by ptime)⟩

omit hplaces in
theorem pgadget_gadgetOf : PGadget (ext e fun a => Share (places a)) fun p =>
    gadgetOf (places p.1) (known p.1) (H p.1) (x p.1) (r p.1) (A p.1) (B p.1) p.2 := by
  unfold gadgetOf
  ptime

@[ptime] theorem pline_during (hk : PTime e k) :
    PLine e fun a => during (places a) (known a) (H a) (x a) (r a) (A a) (B a) (k a) := by
  have := Listed.coeFinset hknown
  have := (pmove_moveAt hG draw hknown hX hx hr hA hB).result
  have := (pgadget_gadgetOf (places := places) hG draw hknown hX hx hr hA hB).label
  refine .ite (by ptime) (by ptime) (.ite (by ptime) ?_ ?_) <;> constructor <;> dsimp only [moved, between] <;> ptime

@[ptime] theorem ptime_makeMoves (hheld : PTime e held) :
    PTime e fun a => makeMoves (places a) (known a) (H a) (x a) (r a) (A a) (B a) (held a) := by
  have := Listed.coeFinset hplaces
  have := (pmove_moveAt hG draw hknown hX hx hr hA hB).run
  unfold makeMoves
  ptime

@[ptime] theorem ptime_rearrange (hheld : PTime e held) :
    PTime e fun a => rearrange (places a) (known a) (H a) (x a) (r a) (A a) (B a) (held a) := by
  have := Listed.coeFinset hplaces
  have := Listed.coeFinset hknown
  have := Wreath.paction (S := fun a => Option (known a)) (by ptime) (PAction.pi (.const (Fin 3)) hX)
  unfold rearrange
  ptime

@[ptime] theorem pround_firstRound :
    PRound e fun a => firstRound (places a) (known a) (H a) (x a) (r a) (A a) (B a) := by
  obtain ⟨first, slot, -, -⟩ := pgadget_gadgetOf (places := places) hG draw hknown hX hx hr hA hB
  constructor <;> dsimp only [firstRound] <;> ptime

omit hplaces in
@[ptime] theorem pround_laterRound (hk : PTime e k) :
    PRound e fun a => laterRound (places a) (known a) (H a) (x a) (r a) (A a) (B a) (k a) := by
  have := Listed.coeFinset hknown
  have := (pgadget_gadgetOf (places := places) hG draw hknown hX hx hr hA hB).next
  constructor <;> dsimp only [laterRound] <;> ptime [pinference_keep]

end

/-! ## All steps -/

@[ptime] theorem ptime_beginSteps {l : ∀ a, List (Formula (G a) × ℕ × Formula (G a))} (hl : PTime e l)
    (hheld : PTime e held) : PTime e fun a => beginSteps (places a) (known a) (H a) (x a) (l a) (held a) := by
  have := Listed.coeFinset hplaces
  have := Listed.coeFinset hknown
  have := hX.bounded
  unfold beginSteps beginStep
  ptime

theorem pderivation {test : ∀ a, X a → Bool} (htest : PTime (ext e X) fun p => test p.1 p.2) (hA : PTime e A)
    (hlines : PTime e lines) :
    PDerivation e fun a => derivation (places a) (known a) (H a) (x a) (test a) (A a) (lines a) := by
  constructor <;> dsimp only [derivation, lineAt, roundAt] <;> ptime

end KeysThatCompose.Logic
