import Games.Layer.Hybrid
import Games.N000010.Prf
/-! From the game in which all values are real or random to `Frm.Sec.prf`. -/
open Sylvanite Classical Games.Rational
open Frm hiding run
namespace Games.N000010
variable {K Pb In Out HX HY : Type}

/-- No coin is tossed. -/
def Coinless {Q A α : Type} : Prog Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, Coinless (k a)
  | .coin .. => False

/-- The inverse of `answer`. -/
def reading : ∀ q : HX ⊕ In ⊕ In, HY ⊕ Out ⊕ Out → Option (SumR (fun _ => HY) (SumR (fun _ => Out) fun _ => Out) q)
  | .inl _ => Sum.getLeft?
  | .inr (.inl _) => fun a => a.getRight?.bind Sum.getLeft?
  | .inr (.inr _) => fun a => a.getRight?.bind Sum.getRight?

/-- `turn` as code of the note. -/
noncomputable def relay (U : Skel.Dist Out) (j : ℕ) (T : Log In fun _ => Out) :
    HX ⊕ In → Prog (HX ⊕ In ⊕ In) (HY ⊕ Out ⊕ Out) ((HY ⊕ Out) × Log In fun _ => Out)
  | .inl x => ofDice reading (.query (.inl x) fun y => .pure (.inl y, T))
  | .inr m => match T.get m with
    | some o => .ret (.inr o, T)
    | none =>
      if T.length < j then .coin U fun o => .ret (.inr o, ⟨m, o⟩ :: T)
      else if T.length = j then ofDice reading (.query (.inr (.inr m)) fun o => .pure (.inr o, ⟨m, o⟩ :: T))
      else ofDice reading (.query (.inr (.inl m)) fun o => .pure (.inr o, ⟨m, o⟩ :: T))

/-- The adversary of the note that puts the challenge at new input number `j` of `C`. -/
noncomputable def back (U : Skel.Dist Out) (j : ℕ) (C : Dice (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) Bool) :
    Prog (HX ⊕ In ⊕ In) (HY ⊕ Out ⊕ Out) Bool :=
  ((ofDice untag C).via (relay U j) []).map Prod.fst

theorem Coinless.total {Q A α : Type} {T : Prog Q A α} (h : Coinless T) : Total T := by
  induction T with
  | ret => trivial
  | ask q k ih => exact fun a => ih a (h a)
  | coin => exact h.elim

theorem Coinless.det {Q A α : Type} {T : Prog Q A α} (h : Coinless T) (a₀) : (dice (toDice (R := fun _ => A) (fun _ => id) a₀ T)).Det := by
  induction T with
  | ret => exact .pure _
  | ask q k ih => exact .query _ _ fun a => ih a (h a)
  | coin => exact h.elim

theorem back_plays {U : Skel.Dist Out} (hU : U.mass = 1) (o₀ j) (C : Dice (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) Bool) :
    Plays True answer (back U j C) (oneOf (law o₀ U) j (dice C)) := by
  have read {α} := ofDice_plays (x := True) (α := α) (answer (HX := HX) (HY := HY) (In := In) (Out := Out)) reading (by rintro (_ | _ | _) _ <;> rfl)
  refine (Plays.via (e := tag) (ofDice_plays tag untag (by rintro (_ | _) _ <;> rfl) C) ?_ []).bind fun _ => .ret _
  rintro T (x | m)
  · exact read _
  simp only [relay, turn]
  cases Log.get T m with
  | some o => exact .ret _
  | none =>
    dsimp only
    split_ifs
    · intro σ τ φ st h H s f
      simp only [run, Comp.bind, Comp.run, mean_bind, mean_pure, Rational.Ex_bind, Rational.Ex_pure]
      exact ((mean_law o₀ U _).eq hU).symm ▸ .refl _
    all_goals exact read _

variable (F : Alg K Pb In Out HX HY) (U : Skel.Dist Out) (k₀ : K) (o₀ : Out) (u : List HY) (hu : u ≠ [])
  (C : Pb → Dice (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) Bool)

/-- For a function without coins, the advantage with `n` evaluations is the sum of `n` advantages in the game of the note. -/
theorem prf_back (hg : F.gen.mass = 1) (hU : U.mass = 1) (he : ∀ k m, Coinless (F.eval k m)) {n} (h : ∀ p, (dice (C p)).Cost signs n) :
    (real F k₀ o₀ u hu fun p => dice (C p)).toReal - (ideal F U k₀ o₀ u hu fun p => dice (C p)).toReal =
      ∑ j ∈ Finset.range n, (((Sec.prf F U).single F u (fun p => back U j (C p)) true -
        (Sec.prf F U).single F u (fun p => back U j (C p)) false : ℚ) : ℝ) := by
  have nn (B b) : (0 : ℝ) ≤ ((Sec.prf F U).single F u B b : ℚ) := Rat.cast_nonneg.2 (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
  refine (oneOf_sum _ _ _ _ _ _ (fun k m => (he k m).det o₀) h).trans (Finset.sum_congr rfl fun j _ => ?_)
  have := single_of F U k₀ o₀ u hu (fun p => back U j (C p)) hg hU (fun k _ m => (he k m).total)
    fun p σ τ φ st h H s f _ => (back_plays hU o₀ j (C p) σ τ φ st h H s f).eq trivial
  simp only [real] at this
  simp only [← this, ENNReal.toReal_ofReal (nn _ _), Rat.cast_sub]

/-- Hash queries are kept, and evaluations bound evaluations and challenges counted together. -/
theorem back_budget (w m n j) {C : Dice (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) Bool} (h : (dice C).Cost (Sum.elim (fun _ => w) fun _ => m) n) :
    (back U j C).Budget (Sum.elim (fun _ => w) fun _ => m) n := by
  refine Comp.budget_map (Skel.Prog.Budget.via ?_ (ofDice_budget _ _ _ _ h) _) _
  rintro T (x | d)
  · exact ofDice_budget _ _ _ _ (cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩)
  simp only [relay]
  cases T.get d with
  | some o => trivial
  | none =>
    dsimp only
    split_ifs
    · exact fun _ _ => trivial
    all_goals exact ofDice_budget _ _ _ _ (cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩)

/-- The function `x · H(m)` tosses no coin. -/
theorem bls_coinless {K G G₁ : Type} [Lean.Grind.CommRing K] [Mod K G] [Mod K G₁] (gen : Skel.Dist K) (g : G) (enc : G → In → HX) (k m) :
    Coinless ((Ev.bls (G₁ := G₁) gen g enc).alg.eval k m) := fun _ => trivial

/-- With coins the sum can fail. A function that answers with a fresh fair bit is safe in the game of the note, and a repeated input gives it away. -/
theorem coins_matter : let U := unif [false, true]
    let F : Alg Unit Unit Unit Bool Unit Unit := ⟨.pure (), id, fun _ _ => .coin U .ret⟩
    let C : Dice (Unit ⊕ Unit) (SumR (fun _ => Unit) fun _ => Bool) Bool := .query (.inr ()) fun a : Bool => .query (.inr ()) fun b : Bool => .pure (a == b)
    (∀ B, (Sec.prf F U).single F [()] B true = (Sec.prf F U).single F [()] B false) ∧
      real F () false [()] nofun (fun _ => dice C) = 2⁻¹ ∧ ideal F U () false [()] nofun (fun _ => dice C) = 1 := by
  intro U F C
  have m : U.mass = 1 := Skel.Dist.mass_unif nofun
  have const {α : Type} (p : PMF α) (c) : (Ex p fun _ => c) = c := by simp [Ex, ENNReal.tsum_mul_right]
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · have one {τ} (h t f) : Ex ((dice (toDice (Q := Unit) (R := fun _ => Unit) (fun _ => id) false (F.eval () ()))).run (σ := τ) h t) f =
        2⁻¹ * (f (false, t) + f (true, t)) := by
      have := (roll_le (S := ⟨Unit, fun _ => Unit⟩) h t f .pure (.pure false) U).eq (.inl m)
      simp only [dice, Comp.run, Rational.Ex_pure, U, mean_unif] at this
      exact this.symm.trans (by simp)
    simp only [real, rom, withKey, apply_true, Comp.run, Rational.Ex_map, Rational.Ex_bind, C, dice, Comp.subst, run_bind, one, Rational.Ex_pure, const]
    simp [ind, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel]
  · simp only [ideal, rom, withTable, apply_true, Comp.run, Rational.Ex_map, Rational.Ex_bind, C, dice, Comp.sim, Comp.bind, Rational.Ex_pure, const]
    refine (Rational.Ex_map ..).trans ?_
    simp [ro, Log.get, Rational.Ex_pure, ind, const]

end Games.N000010
