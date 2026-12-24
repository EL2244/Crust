import Games.N000001.Problems
import Games.Layer.Rolls
import Common.Ladder.Proof.Published
/-! The bound of note 000001 for ML-DSA-65 on ideal draws, with the standard games on both sides. -/
open Sylvanite Common Common.Ladder Classical
namespace Games.N000001
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (full : Bool) (L qh qs : ℕ)

/-- The random oracles: the hash, and further ones. -/
noncomputable def oracles : ∀ x : Bytes ⊕ Z, PMF (Two (fun _ => Out) V x) | .inl _ => unif Out | .inr z => ν z

/-- ML-DSA-65 on ideal draws; the key shows `t₀` if `full`. -/
noncomputable def mldsa : Scheme (Bytes ⊕ Z) (Two (fun _ => Out) V) Bytes ((Rho × Mat) × Vec 6 Fq) ((Rho × Mat) × Pair) (Option Sig) :=
  scheme ((World.romWith ν).mldsa full Stock.key L 55)

/-- Its algorithms draw uniform values only. -/
theorem mldsa_rolls : (mldsa ν full L).Rolls := by
  have box n lo w : Rolled (boxInt n lo w) := (Rolled.unif _).map _
  refine ⟨.sample (.unif _) fun _ => .sample ((box _ _ _).bind fun _ => (box _ _ _).bind fun _ => .pure _) fun _ => .pure _, fun _ k m => ?_, fun k m s => ?_⟩
  · have loop (p : Prog _ (Two (fun _ : Bytes => Out) V) (Option Sig)) (h : Rolls (up p)) (L) : Rolls (up (firstSome p L)) := by
      induction L with
      | zero => exact .pure _
      | succ L ih => rw [firstSome, up_bind]; exact h.bind fun o => by cases o; exacts [ih, .pure _]
    refine .query _ fun _ => .query _ fun o => loop _ ?_ L
    simp only [Stock.attempt, challengeOf]
    exact (box _ _ _ _ _).bind fun _ => .bind (.bind (.query _ .pure) fun _ => .bind (.query _ .pure) fun _ => .pure _) fun _ => .pure _
  · cases s
    exacts [.pure _, .query _ fun _ => .query _ fun _ => .query _ fun _ => .query _ fun _ => .pure _]

/-- SelfTargetMSIS in its published form, with the challenges as the oracle's range and VCVio's rule that the input was asked. -/
theorem stmsis_ball [Nonempty Ball] (ζ D) : stmsisOne uniformBall ζ D =
    (selfTarget (unif _) (unif Ball) (fun A t h y r => fits ζ A t h y r) (fun a =>
      ((named D a).subst fun q => .query q fun y : Ball => .pure y.1).bind fun o => .query o.1 fun _ => .pure o) true).toReal := by
  have ball : uniformBall = (unif Ball).map Subtype.val := (dif_pos (Finset.nonempty_coe_sort.1 ‹_›)).trans (unif_finset _ _)
  rw [selfTarget_ask, stmsis_eq, ball]
  simp only [selfTarget', rom_map, subst_bind, Comp.subst, Comp.bind]

variable (A : Forger (Bytes ⊕ Z) (Two (fun _ => Out) V) Bytes ((Rho × Mat) × Vec 6 Fq) (Option Sig))

/-- The note's key-only forger, made from `A`. -/
noncomputable def chosen : Chosen (V := V) := fun k =>
  back (Γ := (World.romWith ν).mldsa full Stock.key L 55) ⟨[], 0, fun _ => false⟩ A (k.1, shown full k.2)

/-- The advantages of the note's three solvers in the standard games. -/
noncomputable def lweTerm : ℝ :=
  let D := fun x : (Rho × Mat) × Vec 6 Fq => rom (fun _ => unif Out) (bit (up (aside ν (toMlwe (.romWith ν) true 55 (toKeyOnly ν L (chosen ν full L A)) x.1 x.2))))
  (adv (lweReal (unif _) (boxInt 5 (-4) 8) ((boxInt 6 (-4) 8).map modq) (fun s a => a.2.app (modq s)) D) (lweIdeal (unif _) (unif _) D)).toReal
noncomputable def targetTerm : ℝ :=
  (selfTarget (unif _) uniformBall (fits 724481) (fun a => (named (toOne fun a t => aside ν (toStmsis (.romWith ν) true (toKeyOnly ν L (chosen ν full L A)) a t)) a).bind
    fun o => .query o.1 fun _ => .pure o) true).toReal
noncomputable def sisTerm : ℝ :=
  (sis (unif _) (fun (a : Rho × Mat) (y : Vec 5 Fq × Vec 6 Fq) => decide (y ≠ 0 ∧ a.2.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048184 ∧ size (centred y.2) ≤ 1048184))
    (fun a => rom (fun _ => unif Out) (up (aside ν (toMsisStrong ν Stock.key L (chosen ν full L A) a)))) true).toReal

/-- Each standard forger with `qh` hash queries and `qs` signing queries is bounded by MLWE, SelfTargetMSIS and, in the strong form, MSIS. -/
theorem mldsa_bound (hh : ∀ k, (A k).Cost (fun x => (x matches .inl (.inl _)).toNat) qh) (hs : ∀ k, (A k).Cost signs qs) :
    let core := lweTerm ν full L A + targetTerm ν full L A + stockLoss L qh qs + oracleLoss (qh + (L + 2) * qs + 3)
    (rom (oracles ν) ((mldsa ν full L).euf A) true).toReal ≤ core ∧
    (rom (oracles ν) ((mldsa ν full L).suf A) true).toReal ≤ core + sisTerm ν full L A := by
  intro core
  have counts : (chosen ν full L A).Counts qh qs := fun k =>
    ⟨(back_calls ..).2 (hh _), (back_calls ..).2 ((show signs = fun x => (Sum.isRight x).toNat from funext fun x => by cases x <;> rfl) ▸ hs _)⟩
  obtain ⟨h₁, h₂⟩ := stockFromPublished.1 Z V ν L qh qs _ counts
  have l := (le_abs_self _).trans_eq (mlwe_eq World.rom _ (.refl _) fun a t => aside ν (toMlwe (.romWith ν) true 55 (toKeyOnly ν L (chosen ν full L A)) a t))
  have t := stmsis_eq uniformBall 724481 (toOne fun a t => aside ν (toStmsis (.romWith ν) true (toKeyOnly ν L (chosen ν full L A)) a t))
  have s := msis_eq World.rom _ (.refl _) 1048184 1048184 fun a => aside ν (toMsisStrong ν Stock.key L (chosen ν full L A) a)
  rw [← selfTarget_ask] at t
  simp only [World.rom, law_random] at l s
  have e := euf_back (Γ := (World.romWith ν).mldsa full Stock.key L 55) (.random (oracles ν)) ⟨[], 0, fun _ => false⟩ A
  have f := suf_back (Γ := (World.romWith ν).mldsa full Stock.key L 55) (.random (oracles ν)) ⟨[], 0, fun _ => false⟩ A
  have env : Env.random (oracles ν) = (World.romWith ν).env := congrArg Env.random (funext fun x => by cases x <;> rfl)
  erw [law_random (Q := Bytes ⊕ Z), env] at e f
  have hide := hiddenLow Z V ν Stock.key L 55 (back (Γ := (World.romWith ν).mldsa full Stock.key L 55) ⟨[], 0, fun _ => false⟩ A)
  replace l : _ ≤ lweTerm ν full L A := l
  replace t : _ = targetTerm ν full L A := t
  replace s : _ = sisTerm ν full L A := s
  have c₁ := h₁.trans (add_le_add (add_le_add (add_le_add l t.le) le_rfl) le_rfl)
  have c₂ := h₂.trans (add_le_add (add_le_add (add_le_add (add_le_add l t.le) le_rfl) le_rfl) s.le)
  cases full
  · exact ⟨e.trans (hide.1.trans_le c₁), f.trans (hide.2.trans_le c₂)⟩
  · exact ⟨e.trans c₁, f.trans c₂⟩

end Games.N000001
