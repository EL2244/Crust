import Base.Res
import Games.Layer.Subst
import Games.Rational.Problems
import Games.VCVio.Keyed
/-! The systems of note 000010 are stateful VCVio handlers in which stopping counts as failure; `SysClose` compares chances of true. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.Rational
open Skel (Prog Sys SysClose)
namespace Games.N000010
variable {Q A α σ : Type}

/-- A coin of the note as a computation that fails with the missing mass. -/
def draw (d : Skel.Dist α) : OptionT ProbComp α :=
  OptionT.mk (VCVio.ofCoins (toDice (Q := Empty) (fun _ => nofun) none (.coin d fun a => .ret (some a) : Prog Empty Empty (Option α))))

/-- The steps of a system as a handler. Dice are passed on. -/
def handler (st : Step σ Q A) : QueryImpl (unifSpec + hs fun _ : Q => A) (StateT σ (OptionT ProbComp))
  | .inl n => StateT.mk fun s => OptionT.lift ((·, s) <$> (unifSpec.query n : ProbComp _))
  | .inr q => StateT.mk fun s => draw (st s q)

/-- A program of VCVio against a system. -/
def against (S : Sys Q A) (oa : OracleComp (unifSpec + hs fun _ : Q => A) α) : OptionT ProbComp α :=
  draw S.init >>= (simulateQ (handler S.step) oa).run'

theorem Ex_draw (d : Skel.Dist α) (f : α → ENNReal) : Ex (lawOf (draw d).run) (·.elim 0 f) = mean d f := by
  have := (roll_le (S := Faest.Sig.empty) (τ := Unit) nofun () (fun r => r.1.elim 0 f) (fun a => .pure (some a)) (.pure none) d).eq
    (.inr (by simp [dice, Comp.run, Rational.Ex_pure]))
  simp only [dice, Comp.run, Rational.Ex_pure, Option.elim_some] at this
  erw [this, VCVio.law_ofCoins, eval_eq_run, Rational.Ex_map]
  congr; funext q; exact nomatch q

theorem Ex_option {β} (m : OptionT ProbComp α) (k : α → OptionT ProbComp β) (f : β → ENNReal) :
    Ex (lawOf (m >>= k).run) (·.elim 0 f) = Ex (lawOf m.run) (·.elim 0 fun a => Ex (lawOf (k a).run) (·.elim 0 f)) := by
  simp only [OptionT.run_bind, Option.elimM, lawOf, liftM_bind]
  refine (Rational.Ex_bind ..).trans (congrArg _ (funext fun o => ?_))
  cases o
  · exact (congrArg (Ex · _) (liftM_pure ..)).trans (Rational.Ex_pure ..)
  · rfl

theorem run_ofDice (st : Step σ Q A) (d : Dice Q (fun _ => A) α) (s) (f : α × σ → ENNReal) :
    Ex (lawOf ((simulateQ (handler st) (VCVio.ofDice d)).run s).run) (·.elim 0 f) = mean ((ofDice (fun _ => some) d).run st s) f := by
  induction d generalizing s with
  | pure a => exact ((congrArg (Ex · _) (liftM_pure ..)).trans (Rational.Ex_pure ..)).trans (mean_pure ..).symm
  | query q k ih =>
    have : VCVio.ofDice (.query q k) = (liftM ((unifSpec + hs fun _ : Q => A).query (.inr q)) >>= fun r => VCVio.ofDice (k r)) := rfl
    erw [this, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, Ex_option, Ex_draw]
    simp only [ofDice, Prog.run, mean_bind, ← ih]; rfl
  | unif n k ih =>
    have : VCVio.ofDice (.unif n k) = (liftM ((unifSpec + hs fun _ : Q => A).query (.inl n)) >>= fun r => VCVio.ofDice (k r)) := rfl
    erw [this, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, Ex_option]
    have : lawOf ((handler st (.inl n)).run s).run = (PMF.uniformOfFintype (Fin (n + 1))).map fun i => some (i, s) := by
      have : lawOf (unifSpec.query n : ProbComp (Fin (n + 1))) = PMF.uniformOfFintype _ := by ext u; rw [← pr_law]; simp
      rw [← this, ← law_map]; congr 1
    erw [this, Rational.Ex_map, Ex_unif]
    simp only [ofDice, Prog.run, mean_bind, mean_unif, Fin.sum_univ_def, List.length_finRange, Fintype.card_fin, ← ih]
    rfl

/-- The chance of true is that of the same program in the note. -/
theorem against_eq (S : Sys Q A) (oa : OracleComp (unifSpec + hs fun _ : Q => A) Bool) :
    Pr[= true | against S oa] = .ofReal (((ofDice (fun _ => some) (VCVio.toDice oa)).out S).Pr id : ℚ) := by
  obtain ⟨d, rfl⟩ : ∃ d, oa = VCVio.ofDice d := ⟨_, VCVio.toDice_bijective.1 (VCVio.toDice_ofDice _).symm⟩
  have e (p : PMF (Option Bool)) : p (some true) = Ex p (·.elim 0 fun b => .ofReal (ind b : ℚ)) := by
    rw [Ex, tsum_eq_single (some true)]
    · simp [ind]
    · rintro (_ | _ | _) <;> simp [ind]
  rw [OptionT.probOutput_eq, pr_law, e, against, Ex_option, Ex_draw, VCVio.toDice_ofDice, show ∀ d : Skel.Dist Bool, d.Pr id = d.E ind from fun _ => rfl,
    ← mean_eq _ ind ind_nonneg, Prog.out, mean_map, mean_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [← run_ofDice, StateT.run'_eq, map_eq_pure_bind, Ex_option]
  congr; funext o; cases o
  · rfl
  · simp only [Option.elim_some, OptionT.run_pure, lawOf, liftM_pure]; exact Rational.Ex_pure ..

/-- Each program of the note that outputs a bit has a form with dice with the same chance of true against all systems. -/
theorem dice_true (T : Prog Q A Bool) (st : Step σ Q A) (s) :
    ((ofDice (fun _ => some) (toDice (R := fun _ => A) (fun _ => id) false T)).run st s).E (fun r => ind r.1) = (T.run st s).E fun r => ind r.1 := by
  suffices mean ((ofDice (fun _ => some) (toDice (R := fun _ => A) (fun _ => id) false T)).run st s) (fun r => .ofReal (ind r.1 : ℚ)) =
      mean (T.run st s) fun r => .ofReal (ind r.1 : ℚ) by
    rw [mean_eq _ _ fun _ => ind_nonneg _, mean_eq _ _ fun _ => ind_nonneg _, ENNReal.ofReal_eq_ofReal_iff] at this
    · exact_mod_cast this
    all_goals exact_mod_cast E_nonneg _ fun _ => ind_nonneg _
  induction T generalizing s with
  | ret a => rfl
  | ask q k ih => simp only [toDice, ofDice, Prog.run, mean_bind, id, ih]
  | coin d k ih =>
    have rolled {β} (g : β → Dice Q (fun _ => A) Bool) (l m) (v : β → ENNReal)
        (h : ∀ b, mean ((ofDice (fun _ => some) (g b)).run st s) (fun r => .ofReal (ind r.1 : ℚ)) = v b) :
        mean ((ofDice (fun _ => some) (roll g (.pure false) l m)).run st s) (fun r => .ofReal (ind r.1 : ℚ)) =
          Ex ((dice (roll (S := Faest.Sig.empty) (fun b => .pure (some b)) (.pure none) l m)).run nofun ()) fun r => r.1.elim 0 v := by
      induction l generalizing m with
      | nil => simp [roll, ofDice, Prog.run, mean_pure, dice, Comp.run, Rational.Ex_pure, ind]
      | cons p l ih' =>
        simp only [roll, ofDice, Prog.run, mean_bind, mean_unif, dice, Comp.run, Rational.Ex_bind, Ex_unif, Fin.sum_univ_def, List.length_finRange,
          Fintype.card_fin]
        congr; funext i; split
        · simp only [h, dice, Comp.run, Rational.Ex_pure, Option.elim_some]
        · exact ih' _
    have := (roll_le (S := Faest.Sig.empty) (τ := Unit) nofun () (fun r => r.1.elim 0 fun b => mean ((k b).run st s) fun r => .ofReal (ind r.1 : ℚ))
      (fun a => .pure (some a)) (.pure none) d).eq (.inr (by simp [dice, Comp.run, Rational.Ex_pure]))
    simp only [dice, Comp.run, Rational.Ex_pure, Option.elim_some] at this
    simp only [toDice, Prog.run, mean_bind, this]
    exact rolled _ _ _ _ fun b => ih b s

/-- `SysClose δ P S` says that no program of VCVio outputs true against `P` more often than against `S`, up to `δ`. -/
theorem sysClose_iff (δ : ℚ) (P S : Sys Q A) :
    SysClose δ P S ↔ ∀ oa : OracleComp (unifSpec + hs fun _ : Q => A) Bool,
      (Pr[= true | against P oa]).toReal ≤ (Pr[= true | against S oa]).toReal + δ := by
  have nn (d : Skel.Dist Bool) : (0 : ℝ) ≤ (d.Pr id : ℚ) := Rat.cast_nonneg.2 (E_nonneg _ fun _ => ind_nonneg _)
  simp only [against_eq, ENNReal.toReal_ofReal (nn _), ← Rat.cast_add, Rat.cast_le]
  refine ⟨fun h oa => h _ _ _ fun b => by cases b <;> simp [ind], fun h α T g hg => ?_⟩
  let bit (a : α) : Skel.Dist Unit := ⟨[((), g a)], by simpa using (hg a).1, by simpa [lsum] using (hg a).2⟩
  have := h (VCVio.ofDice (toDice (fun _ => id) false (T.bind fun a => .coin (bit a) fun _ => .ret true)))
  simp only [VCVio.toDice_ofDice, Skel.Dist.Pr, Prog.out, E_map, E_bind, id, dice_true, E_run_bind, Prog.run, E_pure] at this ⊢
  simpa [bit, Skel.Dist.E, lsum, ind] using this

/-- So `Realizes` compares the real resource with the simulator on the ideal one. -/
theorem realizes_iff {H B A C A' C' : Type} (δ : ℚ) (R : Comp.Res H B A' C') (S : Comp.Simu A' C' A C) (I : Comp.Res H B A C) :
    Comp.Realizes δ R S I ↔ ∀ oa, (Pr[= true | against R.sys oa]).toReal ≤ (Pr[= true | against (S.on I).sys oa]).toReal + δ :=
  sysClose_iff ..

end Games.N000010
