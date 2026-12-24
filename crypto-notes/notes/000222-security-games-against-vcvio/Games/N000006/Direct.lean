import Potluck.Unmodified.Rom
import Faest.Proof.IdealAll
import Games.N000006.Assumptions
/-! Note 000006: direct threshold signing contains existential forgery, and the bound over an ideal cipher holds for standard forgers. -/
open Sylvanite Faest Faest.Ctx
namespace Games.N000006

/-- For each hash function, a standard forger wins `Unmodified.game` through the owner as often as the standard game, within its budgets. -/
theorem unmodified_eq (G : Group) (corrupt : List G.Party) (A : DiceForger G.C) :
    (∀ H, (probWith H (Unmodified.game corrupt false (Unmodified.viaOwner (back G.C A))) : ℝ) =
      (((scheme G.C false).euf fun pk => dice (A pk)).eval H true).toReal) ∧
    ∀ q qs, (∀ pk, (∀ t, (dice (A pk)).Cost (tagged t) q) ∧ (dice (A pk)).Cost signs qs) →
      Unmodified.Bounded (Unmodified.viaOwner (back G.C A)) q qs := by
  refine ⟨fun H => ?_, fun q qs h => (Unmodified.containsCma G corrupt _).2 q qs ((bounded_iff _ A _ qs).2 h)⟩
  rw [(Unmodified.containsCma G corrupt _).1, probWith_eq, Scheme.euf, ← game_eq G.C false _ fun l m _ => !(l.map (·.1)).contains m]
  · rfl
  · simp

variable (C : Ctx) (det strong : Bool)

/-- Standard forgers that also ask the cipher. -/
abbrev CipherForger := PK C.P → Prog ((Std C).cipher C.P.lam 128) (Bits × Option Bits)

/-- Such a forger as a forger of the note. -/
def toIdeal (A : CipherForger C) : C.IForger := fun pk =>
  ((A pk).lift (S := (Std C).cipher C.P.lam 128) (S' := C.WSig.cipher C.P.lam 128) fun
    | .inl (.inl q) => Prog.ask (S := C.WSig.cipher C.P.lam 128) (.inl (.ro q))
    | .inl (.inr m) => Prog.ask (S := C.WSig.cipher C.P.lam 128) (.inl (.sign m))
    | .inr c => Prog.ask (S := C.WSig.cipher C.P.lam 128) (.inr c)).bind fun o => .pure (o.1, o.2.getD [])

/-- The standard game over a uniform family of permutations, which the PRG of the scheme uses and the forger can ask. -/
noncomputable def idealWins (A : CipherForger C) : ℝ :=
  (((idealCipher C.Key (BitVec 128)).bind fun π =>
    let E : C.Ciph := ⟨fun k => π k, fun k => (π k).symm⟩
    let X := scheme (C.withE E) det
    rom (unif _) ((if strong then X.suf else X.euf) fun pk => dice ((A pk).given E))) true).toReal

/-- `advIdeal` is the chance in that game. -/
theorem toIdeal_eq (A : CipherForger C) : (C.advIdeal det strong (toIdeal C A) : ℝ) = idealWins C det strong A := by
  refine icm_eq _ (fun E => rom (unif _) ((if strong then (scheme (C.withE E) det).suf else (scheme (C.withE E) det).euf)
    fun pk => dice ((A pk).given E))) fun E => ?_
  have e : (fun pk => (toIdeal C A pk).given E) = back (C.withE E) fun pk => (A pk).given E := by
    funext pk
    simp only [toIdeal, back, Prog.given, Prog.lift_bind, Prog.lift_lift]
    congr; funext x; rcases x with (q | m) | c <;> rfl
  cases strong
  · exact (congrArg (fun B => (((C.withE E).advEUFWire det B : ℚ) : ℝ)) e).trans (euf_eq (C.withE E) det _)
  · exact (congrArg (fun B => (((C.withE E).advSUFWire det B : ℚ) : ℝ)) e).trans (suf_eq (C.withE E) det _)

/-- Hash queries, signing queries and cipher calls are kept. -/
theorem toIdeal_bounded (A : CipherForger C) (q qs t : ℕ) : C.IBounded (toIdeal C A) q qs t ↔ ∀ pk,
    (∀ g, (dice (A pk)).Cost (Sum.elim (tagged g) fun _ => 0) q) ∧ (dice (A pk)).Cost (Sum.elim signs fun _ => 0) qs ∧
      (dice (A pk)).Cost (Sum.elim (fun _ => 0) fun _ => 1) t := by
  have h := fun pk => atMost_lift (S := (Std C).cipher C.P.lam 128) (S' := C.WSig.cipher C.P.lam 128) (Sum.map (Sum.elim .ro .sign) id)
    (fun
      | .inl (.inl q) => Prog.ask (S := C.WSig.cipher C.P.lam 128) (.inl (.ro q))
      | .inl (.inr m) => Prog.ask (S := C.WSig.cipher C.P.lam 128) (.inl (.sign m))
      | .inr c => Prog.ask (S := C.WSig.cipher C.P.lam 128) (.inr c))
    (fun | .inl (.inl _) => Equiv.refl _ | .inl (.inr _) => Equiv.refl _ | .inr _ => Equiv.refl _)
    (fun x => by rcases x with (q | m) | c <;> rfl) (f := fun o : Bits × Option Bits => (o.1, o.2.getD [])) (p := A pk)
  refine forall_congr' fun pk => and_congr (forall_congr' fun g => ?_) (and_congr ?_ ?_) <;>
    refine (h pk _ _).trans ((dice_cost ..).trans (iff_of_eq ?_)) <;> congr <;> funext x <;> rcases x with (x | x) | x <;>
    simp [WQ.isRO, WQ.isSign, tagged, signs]
  split <;> simp [*]

/-- The note's bound over an ideal cipher holds for these forgers. -/
theorem ideal_bound (s : ParamSet) (T : Tables s.params) (b : Bool) (hT : (faest s T b).TablesOK) (A : CipherForger (faest s T b)) (q qs t : ℕ)
    (h : ∀ pk, (∀ g, (dice (A pk)).Cost (Sum.elim (tagged g) fun _ => 0) q) ∧ (dice (A pk)).Cost (Sum.elim signs fun _ => 0) qs ∧
      (dice (A pk)).Cost (Sum.elim (fun _ => 0) fun _ => 1) t) (hs : qs ≤ 2 ^ 64) :
    let C := faest s T b
    idealWins C det strong A ≤ (C.ideal.tree t qs + (1 + 1 / 2 ^ 10) *
      (C.owIdeal det strong (toIdeal C A) + (if C.P.em then C.ideal.inj (C.work t (qs + 1)) else 0) +
        if strong then C.ideal.spr (C.work t (3 * qs + 3)) qs + C.sufStatPart q qs else C.statPart q qs) : ℚ) := by
  intro C
  rw [← toIdeal_eq, Rat.cast_le]
  exact forgeryIdeal s T b hT det strong _ q qs t ((toIdeal_bounded C A q qs t).2 h) hs

end Games.N000006
