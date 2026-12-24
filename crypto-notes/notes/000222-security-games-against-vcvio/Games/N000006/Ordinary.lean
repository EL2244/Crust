import Potluck.Spec.Binding
import Potluck.Spec.BlackBoxThreshold
import Potluck.Spec.BlackBoxV3
import Potluck.Spec.UnmodifiedDirect
import Games.N000006.Potluck
/-! Note 000006: the games that end the chains from ordinary unforgeability, and hashes of which some are random and the rest fixed. -/
open Sylvanite Faest Faest.Ctx
namespace Games.N000006
variable (C : Ctx) (strong det : Bool)

/-- The hashes that `random` selects are oracles, and `H` gives the others. -/
def chosen {m} (random : Tag → Bool) (H : Query → BitVec m) (q : Query) : Comp Query (fun _ => BitVec m) (BitVec m) :=
  if random q.tag then .ask q else .pure (H q)

/-- `partly`, `probMixed` and `prob5` are chances under the random oracle. -/
theorem partly_eq {m} (random H) (p : Prog (RO m) Bool) :
    (probROM (Binding.partly random H p) : ℝ) = (rom (unif _) ((dice p).subst (chosen random H)) true).toReal := by
  rw [probROM_eq, Binding.partly, dice_lift]; congr; funext q; unfold chosen; split <;> rfl

theorem mixed_eq {m} (H) (p : Prog (RO m) Bool) :
    (BlackBox.probMixed H p : ℝ) = (rom (unif _) ((dice p).subst (chosen BlackBox.isRandom H)) true).toReal ∧
    (BlackBox.V3.prob5 H p : ℝ) = (rom (unif _) ((dice p).subst (chosen (fun t => BlackBox.isRandom t || t = .Hlbl) H)) true).toReal :=
  ⟨partly_eq _ H p, partly_eq (fun t => BlackBox.isRandom t || t = .Hlbl) H p⟩

/-- The textbook game for FAEST′ is the standard game. By the note's `RandomIsChosen`, `rmaGame` is a case of it. -/
theorem cma_eq (A : DiceForger C) : dice (Checks.cmaGame C strong det (back C A)) =
    (if strong then (scheme' C det).suf else (scheme' C det).euf) fun pk => dice (A pk) := by
  have game (fresh : List (Bits × Option Bits) → Bits × Option Bits → Bool)
      (e : ∀ l m s, fresh l (m, some s) = if strong then !l.contains (m, some s) else !(l.map (·.1)).contains m) :
      dice (Checks.cmaGame C strong det (back C A)) = (scheme' C det).forge fresh fun pk => dice (A pk) := by
    simp only [Checks.cmaGame, Scheme.forge, scheme', bind_assoc, Comp.bind, bind, pure, dice_bind, dice_sim, back, dice_lift, sim_bind, sim_subst, dice, Comp.sim]
    congr; funext k; congr
    · funext q l
      rcases q with q | m
      · rfl
      · simp [Prog.ask, dice, Comp.sim, Checks.cmaOracles, Scheme.signer, dice_bind, bind_assoc, Comp.bind, bind, pure]
    · funext ⟨⟨m, s⟩, l⟩
      cases s with
      | none =>
        have : Signature.parse C.P [] = none := if_neg (by simp [Params.sigLen])
        simp [verifyBits', this, dice, Comp.bind]
      | some s => simp [e, Bool.and_comm]
  cases strong <;> simp only [Scheme.euf, Scheme.suf, if_true, if_false, Bool.false_eq_true] at game ⊢ <;> refine game _ fun l m s => ?_ <;>
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (_)] <;> simp

/-- FAEST with `e` more counter bits, which are part of the signature. The signer sets them to zero. -/
noncomputable def wide (e : ℕ) : Scheme Query (fun _ => C.Ans) Bits (PK C.P) C.Key (Option Bits × BitVec e) where
  keygen := (scheme C false).keygen
  sign pk k m := (((scheme C false).sign pk k m).subst fun q => .ask (BlackBox.V3.widen 0#e q)).bind fun σ => .pure (σ, 0#e)
  verify pk m s := ((scheme C false).verify pk m s.1).subst fun q => .ask (BlackBox.V3.widen s.2 q)

/-- `wideSufGame` is strong forgery against it. -/
theorem wide_eq (e) (B : PK C.P → Prog C.WSig (Bits × Bits × BitVec e)) : dice (BlackBox.V3.wideSufGame C e B) =
    (wide C e).suf fun pk => ((dice (B pk)).subst fun
      | .ro q => Comp.ask (R := SumR _ fun _ : Bits => Option Bits × BitVec e) (.inl q)
      | .sign m => .query (R := SumR _ fun _ : Bits => Option Bits × BitVec e) (.inr m) fun s => .pure s.1).bind fun o => .pure (o.1, some o.2.1, o.2.2) := by
  simp only [BlackBox.V3.wideSufGame, Scheme.suf, Scheme.forge, wide, scheme, bind, pure, dice_bind, dice_sim, bind_assoc, Comp.bind, sim_bind, sim_subst,
    Comp.sim, dice, BlackBox.V3.renamed, dice_lift, Option.elim]
  congr; funext k
  rw [show ([] : List (Bits × Option Bits × BitVec e)) = List.map (fun x : Bits × Option Bits => (x.1, x.2, 0#e)) [] from rfl,
    sim_map (List.map fun x : Bits × Option Bits => (x.1, x.2, 0#e)) fun q s => dice (BlackBox.V3.wideOracles C e k.1 k.2 q s), bind_assoc]
  · congr; funext o; simp only [Comp.bind]; congr; funext v; congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true _ v, @decide_eq_true_iff _ (_)]; simp; grind
  · rintro (q | m) l
    · rfl
    · simp [BlackBox.V3.wideOracles, BlackBox.V3.renamed, wireOracles, Scheme.signer, Comp.sim, Comp.bind, bind, pure, dice_lift, dice_bind, subst_bind,
        bind_assoc, dice, Comp.subst, Prog.ask, Comp.ask]

/-- One signature that verifies on two messages, under any key. -/
noncomputable def _root_.Games.Scheme.twoMessages {Q M PK SK S : Type} {R : Q → Type} (X : Scheme Q R M PK SK S) (A : Comp Q R (PK × M × M × S)) : Comp Q R Bool :=
  open Classical in A.bind fun o => (X.verify o.1 o.2.1 o.2.2.2).bind fun v => (X.verify o.1 o.2.2.1 o.2.2.2).bind fun v' =>
    .pure (decide (o.2.1 ≠ o.2.2.1) && v && v')

/-- `Binding.game` is this game for the verifier of FAEST′. -/
theorem binding_eq (A : Binding.Adversary C) :
    dice (Binding.game C A) = (scheme' C det).twoMessages ((dice A).bind fun o => .pure (o.1, o.2.1, o.2.2.1, some o.2.2.2)) := by
  simp only [Binding.game, Scheme.twoMessages, scheme', bind, pure, dice_bind, bind_assoc, Comp.bind, dice, Option.elim]
  congr; funext o; congr; funext v; congr; funext v'; congr 3
  rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (_)]; simp

end Games.N000006
