import Games.Layer.Cost
import Games.Rational.Lattice
import Games.VCVio.Keyed
import Games.VCVio.Lattice
/-! The lattice problems of note 000007 and of the machine part of note 000001 in VCVio's generic forms. Ring, laws and tests of validity are
the note's on both sides. -/
open OracleComp Sylvanite References.Oracle Games.Rational Classical
namespace Games.Lattice

/-- A finite rational coin as a program of VCVio. The missing mass goes to `a₀`. -/
noncomputable def draw {α : Type} (a₀ : α) (d : Rational.Dist α) : ProbComp α :=
  VCVio.ofCoins (toDice (Q := Empty) (R := fun e => nomatch e) (fun e => nomatch e) a₀ (.coin d (.ret (A := Empty))))

theorem law_draw {α : Type} (a₀ : α) (d : Rational.Dist α) : lawOf (draw a₀ d) = law a₀ d := by
  have e : ∀ (l : List (α × ℚ)) m, (dice (roll (S := Faest.Sig.empty) .pure (.pure a₀) l m)).eval (fun e => nomatch e) =
      ((dice (roll (S := ⟨Empty, fun _ => Empty⟩) .pure (.pure a₀) l m)).run nofun ()).map Prod.fst := fun l => by
    induction l with
    | nil => simp [roll, dice, Comp.eval, Comp.run, PMF.pure_map]
    | cons a l ih =>
      intro m
      simp only [roll, dice, Comp.eval, Comp.run, PMF.map_bind]
      congr; funext i; split
      · simp [dice, Comp.eval, Comp.run, PMF.pure_map]
      · exact ih _
  exact (VCVio.law_ofCoins _).trans (e _ _)

theorem adv_toReal (p p' : PMF Bool) : (adv p p').toReal = |(p true).toReal - (p' true).toReal| := by
  have a := p.apply_ne_top true; have b := p'.apply_ne_top true
  rw [adv]
  rcases le_total (p true) (p' true) with h | h
  · rw [tsub_eq_zero_of_le h, sup_eq_right.2 zero_le, ENNReal.toReal_sub_of_le h b, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono b h))]
  · rw [tsub_eq_zero_of_le h, sup_eq_left.2 zero_le, ENNReal.toReal_sub_of_le h a, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono a h))]

/-- The advantage against MLWE is, up to its sign, the advantage of an explicit adversary of VCVio. -/
theorem mlwe_toVCVio (D : Mat → List Fq → Rational.Dist Bool) (A₀ s₀ t₀) :
    NoisyLearning.advantage ⟨draw A₀ matLaw, draw s₀ (small l), draw t₀ ((small k).map polysQ), fun s A => matVec A (polysQ s), draw t₀ wide⟩
      (fun x => draw false (D x.1 (flat x.2))) = |(advMLWE D : ℝ)| := by
  rw [VCVio.lwe_eq, mlwe_eq D A₀ s₀ t₀]
  simp only [law_draw]
  exact adv_toReal ..

/-- A solver of a search problem such as MSIS, as an adversary of VCVio, does at least as well. -/
theorem search_toVCVio {A S : Type} (a₀ : A) (s₀ : S) (pA : Rational.Dist A) (valid) (B : A → Rational.Dist S) :
    ENNReal.ofReal (search pA valid B : ℚ) ≤ SIS.advantage ⟨draw a₀ pA, valid⟩ fun a => draw s₀ (B a) := by
  rw [VCVio.sis_eq]; simp only [law_draw]; exact search_le ..

/-- The same for SelfTargetMSIS, with one more query. -/
theorem target_toVCVio {A T X O Z : Type} [DecidableEq X] [Fintype O] [Nonempty O] [SampleableType O] (u : List O) (hn : u.Nodup) (ha : ∀ y, y ∈ u)
    (a₀ : A × T) (o₀ : X × Z) (pA : Rational.Dist (A × T)) (valid) (B : A × T → Prog X O (X × Z)) :
    ENNReal.ofReal (target pA u valid B : ℚ) ≤ SelfTargetMSIS.advantage (problem := ⟨draw a₀ pA, valid⟩)
      ⟨fun a => VCVio.ofDice ((toDice (R := fun _ => O) (fun _ => id) o₀ (B a)).bind fun o => .query o.1 fun _ => .pure o)⟩ := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary O))
  rw [VCVio.selfTarget_eq]
  simp only [law_draw, VCVio.toDice_ofDice, dice_bind, dice]
  erw [selfTarget_ask, ← entry_eq u hu hn ha]
  exact target_le u hu ..

theorem ask_toVCVio {A T X O Z : Type} [DecidableEq X] [Fintype O] [Nonempty O] [SampleableType O] (a₀ : A × T) (pA : Rational.Dist (A × T)) (valid)
    (B : A × T → Dice X (fun _ => O) (X × Z)) : selfTarget' (law a₀ pA) (PMF.uniformOfFintype O) valid (fun a => dice (B a)) true =
      SelfTargetMSIS.advantage (problem := ⟨draw a₀ pA, valid⟩) ⟨fun a => VCVio.ofDice ((B a).bind fun o => .query o.1 fun _ => .pure o)⟩ := by
  rw [VCVio.selfTarget_eq]
  simp only [law_draw, VCVio.toDice_ofDice, dice_bind, dice]
  erw [selfTarget_ask]

/-- `succSTM`, where the instance holds the table of SampleInBall beside the matrix. The solver keeps its budget, with one more query. -/
theorem stm_toVCVio [SampleableType Y] (B : Sb → Mat → List Fq → Prog Bytes Y Sol) (a₀ o₀) :
    let S := fun a : (Sb × Mat) × List Fq => (toDice (R := fun _ => Y) (fun _ => id) o₀ ((B a.1.1 a.1.2 a.2).map
      fun x => (x.μ ++ Sig.Encode.w1Encode x.w1, x))).bind fun o => .query o.1 fun _ => .pure o
    ENNReal.ofReal (succSTM B : ℚ) ≤ SelfTargetMSIS.advantage (problem := ⟨draw a₀ ((unifT Sb).bind fun sb => matLaw.bind fun A => flatT.map ((sb, A), ·)),
      fun a t h y (x : Sol) => decide (h = x.μ ++ Sig.Encode.w1Encode x.w1) && decide (x.Ok a.2 t ((⟨fun _ => a.2, a.1⟩ : Env).chal y))⟩)
      ⟨fun a => VCVio.ofDice (S a)⟩ ∧ ∀ a n, (B a.1.1 a.1.2 a.2).Budget (fun _ => 1) n → (dice (S a)).QBound (n + 1) := by
  refine ⟨?_, fun a n h => ?_⟩
  · exact (stm_le B a₀ o₀).trans_eq (ask_toVCVio ..)
  · have e {α β} (T : Prog Bytes Y α) (f : α → β) (n) (h : T.Budget (fun _ => 1) n) : (T.map f).Budget (fun _ => 1) n := by
      induction T generalizing n with
      | ret => trivial
      | ask q k ih => exact ⟨h.1, fun a => ih a _ (h.2 a)⟩
      | coin d k ih => exact fun b s => ih b _ (h b s)
    rw [dice_bind]
    exact cost_bind (toDice_cost _ _ _ _ _ (e _ _ _ h)) fun _ => cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩

end Games.Lattice
