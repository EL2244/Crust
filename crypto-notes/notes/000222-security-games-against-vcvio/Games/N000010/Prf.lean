import Frm.GameSecEx
import Games.Layer.Challenge
import Games.Rational.Problems
/-! The game `Frm.Sec.prf` of note 000010, with one challenge, versus the game in which all values are real or random. -/
open Sylvanite Classical Games.Rational
open Frm hiding run
namespace Games.N000010
variable {K Pb In Out HX HY : Type}

/-- A program that stops answers false, so the chance of true is kept whether or not it stops. -/
theorem toDice_true {Q A σ τ : Type} {R : Q → Type} {e : ∀ q, R q → A} {φ : σ → τ} {st h} (H : Answers True e φ st h) (T : Prog Q A Bool) (s)
    (f : Bool × τ → ENNReal) (hf : ∀ t, f (false, t) = 0) :
    mean (T.run st s) (fun r => f (r.1, φ r.2)) = Ex ((dice (toDice e false T)).run h (φ s)) f := by
  induction T generalizing s with
  | ret a => simp only [toDice, dice, run, Comp.run, mean_pure, Rational.Ex_pure]
  | ask q k ih =>
    simp only [toDice, dice, run, Comp.run, mean_bind, Rational.Ex_bind, ih]
    exact (H s q fun r => Ex ((dice (toDice e false (k r.1))).run h r.2) f).eq trivial
  | coin d k ih =>
    simp only [run, mean_bind, ih, toDice]
    exact (roll_le (S := ⟨Q, R⟩) _ _ _ (fun b => toDice e false (k b)) _ d).eq (.inr (by simp [dice, Comp.run, Rational.Ex_pure, hf]))

def answer : ∀ q : HX ⊕ In ⊕ In, SumR (fun _ => HY) (SumR (fun _ => Out) fun _ => Out) q → HY ⊕ Out ⊕ Out
  | .inl _ => .inl
  | .inr (.inl _) => fun o => .inr (.inl o)
  | .inr (.inr _) => fun o => .inr (.inr o)

variable (F : Alg K Pb In Out HX HY) (U : Skel.Dist Out) (k₀ : K) (o₀ : Out) (u : List HY) (hu : u ≠ [])
  (B : Pb → Prog (HX ⊕ In ⊕ In) (HY ⊕ Out ⊕ Out) Bool)

/-- The adversary with the challenge answered by the function if `b`, and by a value of its own if not. -/
noncomputable def solver (b : Bool) (p : Pb) : Comp (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) Bool :=
  challenged (law o₀ U) b (dice (toDice answer false (B p)))

/-- The chances of true with the function and with a random function. -/
noncomputable def real (C : Pb → Comp (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) Bool) : ENNReal :=
  rom (fun _ => entry u hu) (withKey (law k₀ F.gen) F.pub (fun k m => dice (toDice (fun _ => id) o₀ (F.eval k m))) C) true
noncomputable def ideal (C : Pb → Comp (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) Bool) : ENNReal :=
  rom (fun _ => entry u hu) (withTable (law k₀ F.gen) F.pub (law o₀ U) C) true

variable (hg : F.gen.mass = 1) (hU : U.mass = 1) (he : ∀ k, F.gen.Supp k → ∀ m, Total (F.eval k m))
include hg hU he

theorem single_of {c : Pb → Challenged HX (fun _ => HY) In Out} (hc : ∀ p (σ τ : Type) (φ : σ → τ) st h, Answers True answer φ st h → ∀ s f, (∀ t, f (false, t) = 0) →
    mean ((B p).run st s) (fun r => f (r.1, φ r.2)) = Ex ((c p).run h (φ s)) f) (b) :
    ENNReal.ofReal ((Sec.prf F U).single F u B b : ℚ) = real F k₀ o₀ u hu fun p => challenged (law o₀ U) b (c p) := by
  have L := lazy_answers (x := True) (Q := HX) u hu
  simp only [real, apply_true, rom, withKey, Comp.run, Rational.Ex_map, Rational.Ex_bind]
  rw [← (mean_law k₀ F.gen _).eq hg, Sec.single]
  refine (mean_eq _ _ fun _ => E_nonneg _ fun _ => ind_nonneg _).symm.trans
    ((mean_mono_supp (x := True) _ fun k hk => Eq.subst (motive := Le True _) ?_ (.refl _)).eq trivial)
  simp only [Skel.Dist.Pr, Skel.Prog.out, E_map, E_bind, E_pure, E_run_map, id]
  rw [← mean_eq _ _ fun _ => ind_nonneg _, mean_run_via]
  simp only [challenged, run_subst, run_bind, run_sim, Rational.Ex_bind, Rational.Ex_map, Comp.run, Rational.Ex_pure]
  refine Eq.trans ?_ (hc (F.pub k) _ _ (Prod.map id (List.map fun p : HX × HY => (⟨p.1, p.2⟩ : Σ _ : HX, HY))) (wrap ((Sec.prf F U).oracles F k b) (lazy u)) _
    ?_ (([], none), []) _ fun _ => by simp only [Bool.false_and, ind, Bool.false_eq_true, if_false, Rat.cast_zero, ENNReal.ofReal_zero])
  · congr; funext r; congr 3
    rw [Bool.eq_iff_iff]
    simp only [Sec.Void, Sec.prf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not, Prod.map, id]
    exact and_congr_right' ⟨fun h c e m => (@decide_eq_false_iff_not _ (_)).1 h ⟨_, _, _, e, rfl, m⟩,
      fun h => (@decide_eq_false_iff_not _ (_)).2 fun ⟨_, _, _, e, c, m⟩ => h _ e (c ▸ m)⟩
  · rintro ⟨⟨l, c⟩, τ⟩ (x | m | m) f
    · simpa only [Prod.map, id, answer, wrap, Sec.oracles, challenger, Comp.call, Skel.Prog.map, Skel.Prog.bind, run, mean_map, mean_bind, mean_pure, Comp.run, Comp.ask,
        Rational.Ex_map, Rational.Ex_bind, Rational.Ex_pure] using L τ x fun r => f (.inl r.1, (l, c), r.2)
    · simpa only [Prod.map, id, answer, wrap, Sec.oracles, challenger, Skel.Prog.map, mean_run_bind, run, mean_map, mean_pure, Comp.run,
        Rational.Ex_map, Rational.Ex_bind, Rational.Ex_pure] using
        toDice_plays _ o₀ _ (fun _ => he k hk m) _ _ _ _ _ L τ fun r => f (.inr (.inl r.1), (m :: l, c), r.2)
    · rcases c with _ | c
      · cases b
        · simpa only [Prod.map, id, answer, wrap, Sec.oracles, Sec.once, Sec.prf, challenger, Skel.Prog.map, Skel.Prog.bind, run, mean_map, mean_bind, mean_pure, Comp.run,
            Rational.Ex_map, Rational.Ex_bind, Rational.Ex_pure, Bool.false_eq_true, if_false, hU, eq_self] using
            mean_law o₀ U fun o => f (.inr (.inr o), (l, some (m, o)), τ.map fun p => ⟨p.1, p.2⟩)
        · simpa only [Prod.map, id, answer, wrap, Sec.oracles, Sec.once, Sec.prf, challenger, Skel.Prog.map, mean_run_bind, run, mean_map, mean_pure, Comp.run,
            Rational.Ex_map, Rational.Ex_bind, Rational.Ex_pure, if_true] using
            toDice_plays _ o₀ _ (fun _ => he k hk m) _ _ _ _ _ L τ fun r => f (.inr (.inr r.1), (l, some (m, r.1)), r.2)
      · simp only [Prod.map, id, answer, wrap, Sec.oracles, Sec.once, challenger, Skel.Prog.map, Skel.Prog.bind, run, mean_map, mean_pure, Comp.run, Rational.Ex_map, Rational.Ex_pure]
        exact .refl _

theorem single_real (b) : ENNReal.ofReal ((Sec.prf F U).single F u B b : ℚ) = real F k₀ o₀ u hu (solver U o₀ B b) :=
  single_of F U k₀ o₀ u hu B hg hU he (fun p _ _ _ _ _ H => toDice_true H (B p)) b

/-- The advantage with one challenge is the difference of two advantages in telling the function from a random function. -/
theorem prf_eq : (((Sec.prf F U).single F u B true - (Sec.prf F U).single F u B false : ℚ) : ℝ) =
    ((real F k₀ o₀ u hu (solver U o₀ B true)).toReal - (ideal F U k₀ o₀ u hu (solver U o₀ B true)).toReal) -
      ((real F k₀ o₀ u hu (solver U o₀ B false)).toReal - (ideal F U k₀ o₀ u hu (solver U o₀ B false)).toReal) := by
  have nn (b) : (0 : ℝ) ≤ ((Sec.prf F U).single F u B b : ℚ) := Rat.cast_nonneg.2 (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
  have : ideal F U k₀ o₀ u hu (solver U o₀ B true) = ideal F U k₀ o₀ u hu (solver U o₀ B false) := withTable_challenged ..
  simp only [← single_real F U k₀ o₀ u hu B hg hU he, ENNReal.toReal_ofReal (nn _), this]
  push_cast; ring

omit hg hU he in
/-- Hash queries are kept, and so are evaluations and challenges counted together. -/
theorem solver_cost (w m n) (p) (h : (B p).Budget (Sum.elim (fun _ => w) fun _ => m) n) (b) :
    (solver U o₀ B b p).Cost (Sum.elim (fun _ => w) fun _ => m) n := challenged_cost _ (toDice_cost _ _ _ _ _ h) b

omit hg hU he in
/-- The premises hold for the function `x · H(m)` of the note. -/
theorem bls_premises {K G G₁ : Type} [Lean.Grind.CommRing K] [Mod K G] [Mod K G₁] {gen : Skel.Dist K} (hg : gen.mass = 1) (g : G) (enc : G → In → HX)
    {u : List G₁} (hu : u ≠ []) : let F := (Ev.bls (G₁ := G₁) gen g enc).alg
    F.gen.mass = 1 ∧ ((unif u).map some).mass = 1 ∧ ∀ k m, Total (F.eval k m) :=
  ⟨hg, (E_map ..).trans (Skel.Dist.mass_unif hu), fun _ _ _ => trivial⟩

end Games.N000010
