import Faest.Main
import Games.N000006.Rom
/-! Note 000006: the forgery games of FAEST on bit strings are the standard games. -/
open Sylvanite Faest Faest.Ctx
namespace Games.N000006
variable (C : Ctx) (det : Bool)

/-- FAEST on bit strings. The signer can fail, which is the signature `none`. -/
noncomputable def scheme : Scheme Query (fun _ => C.Ans) Bits (PK C.P) C.Key (Option Bits) where
  keygen := (dice (S := C.O) C.keyGen).bind fun k => .pure (k.2, k.1)
  sign pk k m := dice (C.signBits det k pk m)
  verify pk m s := s.elim (.pure false) fun s => dice (C.verifyBits pk m s)

/-- Forgers with dice in the standard games. -/
abbrev Std : Faest.Sig := ⟨Query ⊕ Bits, SumR (fun _ => C.Ans) fun _ => Option Bits⟩
abbrev DiceForger := PK C.P → Prog (Std C) (Bits × Option Bits)

/-- A standard forger as a forger of the note. The output `none` becomes the empty string. -/
def back (A : DiceForger C) : C.WForger := fun pk =>
  ((A pk).lift (S := Std C) (S' := C.WSig) fun | .inl q => Prog.ask (S := C.WSig) (.ro q) | .inr m => Prog.ask (S := C.WSig) (.sign m)).bind
    fun o => .pure (o.1, o.2.getD [])

/-- A forger of the note as a standard forger. -/
def forth (A : C.WForger) : DiceForger C := fun pk =>
  ((A pk).lift (S := C.WSig) fun
    | .ro q => Prog.ask (S := Std C) (.inl q)
    | .sign m => Prog.ask (S := Std C) (.inr m)).bind fun o => .pure (o.1, some o.2)

/-- The chance of `true` under the random oracle. -/
noncomputable abbrev wins (c : Comp Query (fun _ => C.Ans) Bool) : ℝ := (rom (unif fun _ => C.Ans) c true).toReal

/-- Every forger of the note comes from a standard forger. -/
theorem back_forth (A : C.WForger) : back C (forth C A) = A := by
  funext pk
  simp only [back, forth, Prog.lift_bind, Prog.lift_lift, Prog.bind_assoc', Prog.lift, Prog.bind, Option.getD_some]
  rw [show (fun a : Bits × Bits => Prog.pure (S := C.WSig) (a.1, a.2)) = Prog.pure from rfl, Prog.bind_pure']
  exact (congrArg (Prog.lift · (A pk)) (funext fun q => by cases q <;> rfl)).trans (lift_ask _)

theorem game_eq (fresh : List (Bits × Option Bits) → Bits × Option Bits → Bool) (f : List (Bits × Option Bits) → Bits → Bits → Bool)
    (e : ∀ l m s, fresh l (m, some s) = f l m s) (A : DiceForger C) :
    dice (S := C.O) (do
      let (k, pk) ← C.keyGen
      let ((msg, σ), signed) ← (back C A pk).simulate (C.wireOracles det k pk) []
      let ok ← C.verifyBits pk msg σ
      pure (ok && f signed msg σ)) = (scheme C det).forge fresh fun pk => dice (A pk) := by
  simp only [Scheme.forge, scheme, bind_assoc, Comp.bind, bind, pure, dice_bind, dice_sim, back, dice_lift, sim_bind, sim_subst, dice, Comp.sim]
  congr; funext k; congr
  · funext q l
    rcases q with q | m
    · rfl
    · simp [Prog.ask, dice, Comp.sim, wireOracles, Scheme.signer, dice_bind, bind_assoc, Comp.bind]
  · funext ⟨⟨m, s⟩, l⟩
    cases s with
    | none =>
      have : Signature.parse C.P [] = none := if_neg (by simp [Params.sigLen])
      simp [verifyBits, this, dice, Comp.bind]
    | some s => simp [e, Bool.and_comm]

/-- `advEUFWire` is the chance of winning the standard game. -/
theorem euf_eq (A : DiceForger C) : (C.advEUFWire det (back C A) : ℝ) = wins C ((scheme C det).euf fun pk => dice (A pk)) := by
  rw [advEUFWire, probROM_eq, game_eq C det _ fun l m _ => !(l.map (·.1)).contains m]
  · rfl
  · simp

/-- The same for strong unforgeability. -/
theorem suf_eq (A : DiceForger C) : (C.advSUFWire det (back C A) : ℝ) = wins C ((scheme C det).suf fun pk => dice (A pk)) := by
  rw [advSUFWire, probROM_eq, game_eq C det _ fun l m s => !l.contains (m, some s)]
  · rfl
  · simp

/-- The weight that counts queries to the hash with tag `t`. -/
def tagged (t : Tag) : Query ⊕ Bits → ℕ := Sum.elim (fun q => if q.tag = t then 1 else 0) fun _ => 0

/-- The note's budgets are the costs of the standard forger. -/
theorem bounded_iff (A : DiceForger C) (q : Tag → ℕ) (qs : ℕ) :
    C.WBounded (back C A) q qs ↔ ∀ pk, (∀ t, (dice (A pk)).Cost (tagged t) (q t)) ∧ (dice (A pk)).Cost signs qs := by
  have h := fun pk => atMost_lift (S' := C.WSig) (S := Std C) (Sum.elim .ro .sign)
    (fun | .inl q => Prog.ask (S := C.WSig) (.ro q) | .inr m => Prog.ask (S := C.WSig) (.sign m))
    (fun | .inl _ => Equiv.refl _ | .inr _ => Equiv.refl _) (fun q => by cases q <;> rfl)
    (f := fun o : Bits × Option Bits => (o.1, o.2.getD [])) (p := A pk)
  refine forall_congr' fun pk => and_congr (forall_congr' fun t => ?_) ?_ <;> refine (h pk _ _).trans ((dice_cost ..).trans (iff_of_eq ?_)) <;>
    congr <;> funext x <;> cases x <;> simp [WQ.isRO, WQ.isSign, tagged, signs]
  split <;> simp [*]

/-- The note's bounds hold for the standard games and all forgers with dice. -/
theorem faest_bounds (s : ParamSet) (T : Tables s.params) (b : Bool) (hT : (faest s T b).TablesOK) (A : DiceForger (faest s T b))
    (q : Tag → ℕ) (qs : ℕ) (hA : ∀ pk, (∀ t, (dice (A pk)).Cost (tagged t) (q t)) ∧ (dice (A pk)).Cost signs qs) (η : ℚ) (hη : 0 ≤ η) :
    let C := faest s T b
    let B := C.adapt det (back C A)
    let euf := wins C ((scheme C det).euf fun pk => dice (A pk))
    let suf := wins C ((scheme C det).suf fun pk => dice (A pk))
    euf ≤ C.eufBoundCapped B q qs η ∧ euf ≤ C.eufBoundMUCapped B q qs η ∧
      suf ≤ C.sufBoundCapped B q qs η ∧ suf ≤ C.sufBoundMUCapped B q qs η := by
  have h := (bounded_iff _ A q qs).2 hA
  simp only [← euf_eq, ← suf_eq, Rat.cast_le]
  exact ⟨eufCma s T b det hT _ q qs h η hη, eufCmaMU s T b det hT _ q qs h η hη, sufCma s T b det hT _ q qs h η hη,
    sufCmaMU s T b det hT _ q qs h η hη⟩

end Games.N000006
