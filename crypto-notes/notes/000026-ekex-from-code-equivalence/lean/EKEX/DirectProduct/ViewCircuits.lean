import EKEX.DirectProduct.Circuits
import EKEX.DirectProduct.RareAnswers
import EKEX.DirectProduct.RatioCoin
import EKEX.DirectProduct.Replacement

/-! # What the bound for one run says about a batch

A view circuit takes the view of one run, draws the other runs around it, and executes Eve. It rarely answers, so the bound for
rare answers applies to it. -/

noncomputable section
namespace EKEX
open Complexity Finset Function RatioCoin
variable {P : Protocol} {R : RunModel P} {O : Observers} {T₀ τ σ U V : ℝ} {slack : ℕ}

/-- A circuit can draw a batch, and the bound for one run holds for procedures of the sizes `U` and `V`. -/
structure RunModel.Hides (R : RunModel P) (O : Observers) (T₀ τ σ U V : ℝ) (slack : ℕ := 1) : Prop where
  slack_pos : 0 < slack
  efficient : R.Efficient slack
  oneRun : R.OneRun O T₀ τ σ
  range : InRange T₀ τ σ U V

theorem RunModel.Hides.len_le (h : R.Hides O T₀ τ σ U V slack) : len (R.View × Bool) ≤ 2 ^ 60 := by
  have := h.efficient.view_len
  rw [len_prod, len_bool]
  omega

/-- **Acceptance**, with the square root bounded by a tangent of slope `ε`. -/
theorem RunModel.Hides.acceptance (h : R.Hides O T₀ τ σ U V slack) {K : P.Messages × P.String → Law Bool} (A : O.AmplifiesTest K U V slack)
    (π : Pattern R) {ε τ' : ℝ} (pos : 0 < ε) (large : leak τ σ U V / 2 + 0.00007 + ε ≤ τ') :
    π.Acceptance (fun y => (K y).pr (· = true)) fun ρ => τ' * ρ + 0.29 * (σ * U) ^ 2 / ε := by
  classical
  intro ideal F J views a o ρ given rare
  have rarely : O.Rarely given given U V := fun θ h0 h1 => by
    refine ⟨_, A _ _ h.len_le (π.samples_testInput h.slack_pos h.efficient F views o θ ideal J a), ?_⟩
    simp only [Pattern.testInput, Law.pr_eq, Law.ex_bind, Law.ex_map, ex_law, ex_coin h0 h1, given, Pattern.mean, Pattern.value]
    refine ⟨fun z => ?_, fun z => ?_⟩ <;> rw [← Law.ex_const_mul] <;> refine Law.ex_congr _ fun b => ?_ <;>
      by_cases balanced : R.Balanced fun i => if i ∈ J then b i else update a o z.2 i <;>
      simp [balanced, Law.ex_const_mul, apply_ite weight, show weight none = 0 from rfl, show weight (some false) = 1 from rfl]
  have nonneg : 0 ≤ ρ := le_trans (Law.ex_nonneg _ _ fun b => by
    unfold Pattern.value
    split_ifs
    exacts [Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _, le_rfl]) (rare R.realRun.nonempty.some)
  have bound := (abs_le.mp (rarely.bounds h.oneRun h.range nonneg rare).2).2
  have tangent : 1.07 * (σ * U) * √ρ - ε * ρ ≤ 0.29 * (σ * U) ^ 2 / ε := by
    rw [le_div_iff₀ pos]
    have := congrArg (ε ^ 2 * ·) (Real.sq_sqrt nonneg)
    linarith [sq_nonneg (ε * √ρ - 0.535 * (σ * U)), sq_nonneg (σ * U)]
  dsimp only
  linarith [mul_le_mul_of_nonneg_right large nonneg]

variable {guesses : P.Messages → Law (List P.String)} {n : ℕ}

/-- **Prediction.** The weight `ω` is at most `cap` and vanishes outside the event `E`. The view circuit draws the target bits given
`E`, so it answers more often and needs less amplification. -/
theorem RunModel.Hides.prediction (h : R.Hides O T₀ τ σ U V slack) (A : O.AmplifiesCounts guesses n U V slack)
    (short : ∀ m, ∀ l ∈ (guesses m).support, l.length < 2 ^ 256) (π : Pattern R) {M e : ℕ} {F J : Finset (Fin P.runs)}
    {views : Fin P.runs → R.View} {o j : Fin P.runs} {ω : P.String → ℝ} {E : P.String → Prop} [DecidablePred E] {cap ρ : ℝ}
    (few : #J ≤ n) (scale : e ≤ 1500) (pos : 0 < cap) (likely : 1 ≤ 2 ^ 20 * (unif P.String).pr E)
    (event : HasCirc (fun t => decide (E t)) (2 ^ 40)) (biased : Samples (fun t => coin (ω t / cap)) (2 ^ 70))
    (bounded : ∀ t, R.Even π.hidden M t → 0 ≤ ω t ∧ ω t ≤ if E t then cap else 0)
    (rare : ∀ v, (π.weighted guesses M (insert j F) (update views j v) 1 fun t l => |leaning J o e t l|) ≤ ρ) :
    |π.advantage guesses M F views j ω (leaning J o e)| ≤ cap * (leak τ σ U V * ρ + 2.14 * (σ * U) * (√((unif P.String).pr E) * √ρ)) := by
  have runs := h.efficient.runs
  have possible : 0 < (unif P.String).pr E := by linarith
  obtain ⟨post, cheap, answers⟩ := exists_leaning (i := #J + 1) (by have := card_le_univ J; rw [Fintype.card_fin] at this; omega) scale
  let mean (φ : P.String → List P.String → ℝ) (v : R.View) : ℝ :=
    π.weighted guesses M (insert j F) (update views j v) ω φ / (cap * (unif P.String).pr E)
  have rarely : O.Rarely (fun z : R.View × Bool => mean (fun t l => |leaning J o e t l|) z.1)
      (fun z => (if z.2 then 1 else -1) * mean (leaning J o e) z.1) U V := fun θ h0 h1 => by
    let pre := π.predictorInput (insert j F) views j θ M E fun t => ω t / cap
    have total (z : R.View × Bool) (w : Option Bool → ℝ) (zero : w none = 0) (φ : P.String → List P.String → ℝ) :
        ((pre z).ex fun y => (guesses y.1.1).ex fun l => w y.2 * φ y.1.2 l) = θ * (w (some (!z.2)) * mean φ z.1) := by
      simp only [pre, Pattern.predictorInput, Law.ex_bind, Law.ex_map, ex_coin h0 h1, Law.ex_const_mul, mean]
      rw [Law.ex_cond possible, ← div_div, ← mul_assoc, mul_div_assoc', mul_div_assoc', Pattern.weighted, ← Law.ex_const_mul,
        ← Law.ex_div_const _ _ cap]
      refine congrArg (· / _) (Law.ex_congr _ fun t => ?_)
      by_cases even : R.Even π.hidden M t
      swap
      · simp [even, zero]
      obtain ⟨lower, upper⟩ := bounded t even
      by_cases holds : E t
      · rw [ite_eq_left holds] at upper
        simp [even, holds, zero, ex_coin (div_nonneg lower pos.le) ((div_le_one pos).mpr upper), Pattern.lists]
        ring
      · simp [holds, le_antisymm (upper.trans_eq (ite_eq_right holds)) lower]
    refine ⟨_, A J o few _ pre post h.len_le (π.samples_predictorInput h.slack_pos h.efficient _ _ _ _ _ likely event biased) cheap, ?_⟩
    have counted {m l} (hl : l ∈ (guesses m).support) (t v) :
        (Nat.ofBits fun k : Fin 256 => (matching J o t l v).testBit k) = matching J o t l v :=
      (Nat.ofBits_testBit ..).trans (Nat.mod_eq_of_lt (List.countP_le_length.trans_lt (short m l hl)))
    refine ⟨fun z => ?_, fun z => ?_⟩
    · refine Eq.trans ?_ ((total z (|weight ·|) abs_zero fun t l => |leaning J o e t l|).trans (by cases z.2 <;> simp [weight]))
      exact Law.ex_congr (pre z) fun y => Law.ex_congr_support (guesses _) fun l hl =>
        (answers _ _).1.trans (by simp only [counted hl, leaning])
    · refine Eq.trans ?_ ((total z weight rfl (leaning J o e)).trans (by cases hz : z.2 <;> simp [weight, hz]))
      exact Law.ex_congr (pre z) fun y => Law.ex_congr_support (guesses _) fun l hl =>
        (answers _ _).2.trans (by simp only [counted hl, leaning])
  have smaller (v) : mean (fun t l => |leaning J o e t l|) v ≤ ρ / (unif P.String).pr E := by
    simp only [mean]
    rw [← div_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ (rare v)) possible.le
    rw [div_le_iff₀' pos, Pattern.weighted, Pattern.weighted, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun t => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Law.ex_nonneg _ _ fun _ => abs_nonneg _)
    split_ifs with even
    · exact (bounded t even).2.trans (by split_ifs <;> simp [pos.le])
    · simp
  have nonneg : 0 ≤ ρ := le_trans (Law.ex_nonneg _ _ fun t =>
    mul_nonneg (by split_ifs <;> simp) (Law.ex_nonneg _ _ fun _ => abs_nonneg _)) (rare (views j))
  have bound := (rarely.bounds h.oneRun h.range (div_nonneg nonneg possible.le) fun z => smaller z.1).1
  have blind : (R.idealRun.ex fun z => (if z.2 then 1 else -1) * mean (leaning J o e) z.1) = 0 := by
    simp [RunModel.idealRun, Law.ex_prod, ex_unif_bool]
  rw [blind, sub_zero] at bound
  simp only [mean, mul_div_assoc' (if _ then _ else _ : ℝ), Law.ex_div_const] at bound
  rw [abs_div, abs_of_pos (mul_pos pos possible), div_le_iff₀ (mul_pos pos possible), Real.sqrt_div nonneg] at bound
  refine bound.trans_eq ?_
  obtain ⟨s, hs, eq⟩ : ∃ s, 0 < s ∧ (unif P.String).pr E = s ^ 2 := ⟨_, Real.sqrt_pos.mpr possible, (Real.sq_sqrt possible.le).symm⟩
  rw [eq, Real.sqrt_sq hs.le]
  field_simp

/-- Whether some guess is right on `J` can be read from the counts. -/
theorem Observers.AmplifiesCounts.test (A : O.AmplifiesCounts guesses n U V slack) (short : ∀ m, ∀ l ∈ (guesses m).support, l.length < 2 ^ 256)
    (o : Fin P.runs) {J : Finset (Fin P.runs)} (few : #J ≤ n) :
    O.AmplifiesTest (fun y : P.Messages × P.String => (guesses y.1).map fun l => decide (∃ x ∈ l, ∀ i ∈ J, x i = y.2 i)) U V slack := by
  intro α _ pre small samples
  have flag : IsProj fun b : Bool => if b then some false else none := fun
    | .inl _ => .inl ⟨(), funext fun b => by cases b <;> rfl⟩
    | .inr _ => .inr ⟨0, funext fun b => by cases b <;> rfl⟩
  have any : HasCirc (fun y : (Bool → Fin 256 → Bool) × Option Bool => if ∃ v k, y.1 v k = true then y.2 else none) (2 ^ 70) :=
    (HasCirc.ifThenElse ((HasCirc.decideExists (s := 0) (f := fun (i : Bool × Fin 256) (y : (Bool → Fin 256 → Bool) × Option Bool) => y.1 i.1 i.2)
      fun _ => IsProj.hasCirc (by fun_prop)).congr fun _ => decide_eq_decide.mpr (by rw [Prod.exists]))
      (IsProj.id.snd.hasCirc (s := 0)) ((IsProj.const none).hasCirc (s := 0))).mono (by simp [len_answer])
  have := A J o few α (fun x => (pre x).map fun y => (y.1, if y.2 then some false else none))
    (fun y => .pure (if ∃ v k, y.1 v k = true then y.2 else none)) small
    (samples_then samples IsProj.id ((IsProj.id.snd.fst.prodMk (flag.comp IsProj.id.snd.snd)).hasCirc (s := 0)) le_rfl)
    ⟨0, Nat.zero_le _, _, any.comp_proj IsProj.id.fst, fun y E =>
      (abs_eq_zero.mpr (sub_eq_zero.mpr (congrArg (Law.pr · E) (law_const (Ω := Fin 0 → Bool)
        (if ∃ v k, y.1 v k = true then y.2 else none))))).trans_le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))⟩
  refine Eq.subst (motive := (O.Amplifies · U V)) (funext fun x => ?_) this
  simp only [Law.map_bind, Law.map_map, Law.bind_pure_comp]
  refine Law.bind_congr _ fun y => Law.map_congr_support _ fun l hl => ?_
  have nonzero (v) : (∃ k : Fin 256, (matching J o y.1.2 l v).testBit k = true) ↔ 0 < matching J o y.1.2 l v := by
    conv_rhs => rw [← Nat.mod_eq_of_lt (a := matching J o y.1.2 l v) (List.countP_le_length.trans_lt (short _ l hl)), ← Nat.ofBits_testBit]
    simp [ofBits_eq_sum, Nat.pos_iff_ne_zero]
  have some : (∃ v, 0 < matching J o y.1.2 l v) ↔ ∃ x ∈ l, ∀ i ∈ J, x i = y.1.2 i := by
    simp only [matching, List.countP_pos_iff, decide_eq_true_eq]
    exact ⟨fun ⟨_, x, hx, h, _⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨_, x, hx, h, rfl⟩⟩
  simp only [nonzero, some]
  cases y.2 <;> simp

end EKEX
