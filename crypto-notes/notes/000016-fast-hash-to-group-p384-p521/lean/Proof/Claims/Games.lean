import Proof.Claims.Lines
import Proof.Claims.Count
import Proof.Claims.Derive
import Proof.Game.Target
import Proof.Game.Domain

/-! # Claims on games -/
namespace HashToGroup
open Finset in
theorem success_eq {α Ω : Type} [Fintype Ω] [Nonempty Ω] (attempt : Ω → Option α) :
    ENNReal.ofReal (success attempt) = #{ω | (attempt ω).isSome} / Fintype.card Ω := by
  rw [success, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), PMF.map_apply, tsum_fintype]
  simp [sum_ite, div_eq_mul_inv, @eq_comm _ true]

open HashToGroup.Game in
theorem success_mul_mean {α Ω : Type} [Fintype Ω] [Nonempty Ω] (attempt : Ω → Option α) (k : ℕ) :
    .ofReal (success attempt) * meanTries attempt k ≤ 1 := by
  have h0 : (Fintype.card Ω : ENNReal) ≠ 0 := by simp
  rw [success_eq, ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.inv_mul_cancel h0 (by simp)]
  exact mul_le_mul_right (meanTries_le attempt k) _

open HashToGroup.Game in
theorem mean_le {α Ω : Type} [Fintype Ω] [Nonempty Ω] (attempt : Ω → Option α) (k : ℕ) {δ c : ℝ}
    (h : |success attempt - 1 / 2| ≤ δ) (hc : 1 ≤ (2 + 1 / c) * (1 / 2 - δ) ∧ 0 < c) :
    meanTries attempt k ≤ .ofReal (2 + 1 / c) := by
  have h0 : 0 ≤ 2 + 1 / c := by have := hc.2; positivity
  have h1 : 1 ≤ (2 + 1 / c) * success attempt :=
    hc.1.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h).1]) h0)
  calc _ ≤ .ofReal ((2 + 1 / c) * success attempt) * meanTries attempt k :=
        le_mul_of_one_le_left zero_le (by rwa [ENNReal.one_le_ofReal])
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul h0, mul_assoc]
        exact mul_le_of_le_one_right zero_le (success_mul_mean attempt k)

theorem findSome_eq_retry {α Ω : Type} (attempt : Ω → Option α) :
    ∀ (k : ℕ) (c : Fin k → Ω), (List.ofFn c).findSome? attempt = HashToGroup.Proof.retry attempt k c
  | 0, _ => rfl
  | k + 1, c => by
    rw [List.ofFn_succ, List.findSome?_cons, HashToGroup.Proof.retry, ← findSome_eq_retry attempt k]
    cases attempt (c 0) <;> rfl

namespace Claim
open Standards Sp800186 HashToGroup.Game

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

section Games
variable {I M X Y Z : Type} {R : I → Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {f : X → Y} {S : Simulator M X Y} {ε : ℝ}

/-- The chance that A wins a single-stage game on out (f (h m)) differs by at most q ε from the chance that A
composed with S wins it on out (F m). Here q counts the questions of both game and adversary. -/
theorem composition (h : Indifferentiable f S ε) (out : Y → Z) (G : SecurityGame R M Z) (A : Adversary R M X)
    {q : ℕ} (hq : (against G A).Asks q) : |win (out ∘ f) G A - win out G (A.compose S)| ≤ q * ε :=
  HashToGroup.Game.composition h out G A hq

/-- A question of the adversary becomes at most c questions; those of the game stay. -/
theorem composition_cost {G : SecurityGame R M Z} {A : Adversary R M X} {a b c n : ℕ}
    (hS : ∀ m s, (S.step m s).Asks c) (h : (against G A).Cost (weights (a * c) b) n) :
    (against G (A.compose S)).Cost (weights a b) n :=
  compose_cost hS h

theorem composition_384 (out : E384.Point → Z) (G : SecurityGame R M Z) (A : Adversary R M _) {q : ℕ}
    (hq : (against G A).Asks q) :
    let A' := A.compose (samplerSim fun P coins => (INVERT_BYTES E384 48 256 P.1 coins).getD 0)
    |win (out ∘ onBytes E384 48) G A - win out G A'| ≤ q * 2 ^ (-196.176 : ℝ) ∧ (against G A').Asks q :=
  composition_one (indifferentiable_bits M).1 (simulator_asks_once M _) out G A hq

theorem composition_521 (out : E521.Point → Z) (G : SecurityGame R M Z) (A : Adversary R M _) {q : ℕ}
    (hq : (against G A).Asks q) :
    let A' := A.compose (samplerSim fun P coins => (INVERT_BYTES E521 66 320 P.1 coins).getD 0)
    |win (out ∘ onBytes E521 66) G A - win out G A'| ≤ q * 2 ^ (-264.493 : ℝ) ∧ (against G A').Asks q :=
  composition_one (indifferentiable_bits M).2 (simulator_asks_once M _) out G A hq

/-- Other forms of the output, in a game that does not tell them apart. -/
theorem composition_forms (h : Indifferentiable f S ε) (out : Y → Z) {r : Z → Z → Prop} {form : X → Z}
    (hr : ∀ x, r (form x) (out (f x))) {G : SecurityGame R M Z} (hG : Respects r G) (A : Adversary R M X) {q : ℕ}
    (hq : (against G A).Asks q) : |win form G A - win out G (A.compose S)| ≤ q * ε := by
  rw [win_congr (c' := out ∘ f) hr hG]; exact composition h out G A hq

/-- Triples, in a game that treats all triples of a point alike. The claims of totality give hc for both maps. -/
theorem composition_triple {f : X → E.Point} {S : Simulator M X E.Point} (h : Indifferentiable f S ε)
    {form : X → Triple p} (hc : ∀ x, Represents E (form x) (f x)) {G : SecurityGame R M (Triple p)}
    (hG : Respects (fun T T' => ∃ P, Represents E T P ∧ Represents E T' P) G) (A : Adversary R M X) {q : ℕ}
    (hq : (against G A).Asks q) :
    |win form G A - win (fun P => P.1.elim (0, 1, 0) fun xy => (xy.1, xy.2, 1)) G (A.compose S)| ≤ q * ε := by
  refine composition_forms h _ (fun x => ⟨_, hc x, ?_⟩) hG A hq
  obtain ⟨_ | ⟨x, y⟩, _⟩ := f x
  exacts [⟨rfl, one_ne_zero, rfl⟩, ⟨(mul_one _).symm, (mul_one _).symm, one_ne_zero⟩]

/-- Affine coordinates by form C, in any game. -/
theorem composition_affine {S : Simulator M _ E.Point} (h : Indifferentiable (onBytes E L) S ε)
    (G : SecurityGame R M (Option (GF p × GF p))) (A : Adversary R M _) {q : ℕ} (hq : (against G A).Asks q) :
    |win (fun bytes => some (formC E (mix (halves L bytes)))) G A - win (·.1) G (A.compose S)| ≤ q * ε := by
  have e : (fun bytes => some (formC E (mix (halves L bytes)))) = (·.1) ∘ onBytes E L :=
    funext fun b => (forms E _).2.1.symm.trans (Represents.affine_eq (total E b).1)
  rw [e]; exact composition h _ G A hq

/-- An instance of composition: the chance to find a message that lands in a given set. -/
theorem target (h : Indifferentiable f S ε) (hS : ∀ m s, (S.step m s).Asks 1) (B : Finset Y)
    (A : Adversary (fun _ : Unit => M) M X) {q : ℕ} (hA : (A.step () A.init).Asks q) :
    win f (targetGame B) A ≤ (q + 1) * (B.card / Fintype.card Y + ε) :=
  target_le h hS B A hA

open scoped Classical in
/-- An instance: whoever names the logarithm of a hash finds the logarithm of any given point Q. The solver runs
A and S and draws at most q + 1 numbers, so that the reduction is as efficient as the simulator is. -/
theorem logarithm [AddCommGroup Y] (h : Indifferentiable f S ε) (hS : ∀ m s, (S.step m s).Asks 1) {P : Y} {n : ℕ}
    [NeZero n] (hn : Fintype.card Y = n) (hP : addOrderOf P = n) (Q : Y)
    (A : Adversary (fun _ : Unit => M × ℤ) M X) {q : ℕ} (hA : (A.step () A.init).Asks q) :
    let solver := logSolver n P Q (A.compose S)
    win f (logGame P) A ≤ (solver.bind fun k => .ret (decide (Q = k • P))).accept randomOracle (fun _ => none)
      + (q + 1) * ε ∧ solver.Asks (q + 1) :=
  ⟨log_le h hn hP Q A hA, logSolver_asks n P Q (one_mul q ▸ compose_asks hS (s := (A.init, S.init)) hA)⟩

/-- One oracle that also serves other inputs e' m', with answers of the same length. Only the questions on the
inputs e m count. A game and its adversary together are such a D. -/
theorem separation {M' W : Type} [DecidableEq M'] [DecidableEq W] (h : Indifferentiable f S ε) {e : M → W}
    {e' : M' → W} (he : e.Injective) (he' : e'.Injective) (hd : ∀ m m', e m ≠ e' m')
    (D : Prog ((M ⊕ M) ⊕ M') (Both (Answer M X Y) fun _ => X) Bool) {q : ℕ} (hq : D.Cost (weights 1 0) q) :
    |D.accept (sharedWorld f e e') (fun _ => none)
      - D.accept (beside (idealWorld S) randomOracle) ((S.init, fun _ => none), fun _ => none)| ≤ q * ε :=
  indifferentiable_shared h he he' hd D hq

/-- An independent oracle of any kind does not help, however often it is asked. -/
theorem independent {Q σ : Type} {A : Q → Type} (O : Oracle Q A σ) (s : σ) (h : Indifferentiable f S ε)
    (D : Prog ((M ⊕ M) ⊕ Q) (Both (Answer M X Y) A) Bool) {q : ℕ} (hq : D.Cost (weights 1 0) q) :
    |D.accept (beside (realWorld f) O) (fun _ => none, s)
      - D.accept (beside (idealWorld S) O) ((S.init, fun _ => none), s)| ≤ q * ε :=
  indifferentiable_beside O s h D hq

/-- Tags keep inputs apart if and only if neither begins (or ends) the other. -/
theorem prefixes (a b : List Byte) : ((∀ m m', a ++ m ≠ b ++ m') ↔ ¬a <+: b ∧ ¬b <+: a) ∧
    ((∀ m m', m ++ a ≠ m' ++ b) ↔ ¬a <:+ b ∧ ¬b <:+ a) :=
  ⟨prefixes_separate a b, suffixes_separate a b⟩

/-- With no bound on the cost of the simulator, the least error is the bias. -/
theorem least_error [Nonempty M] (f : X → Y) :
    (∃ S : Simulator M X Y, Indifferentiable f S ε) ↔ bias f ≤ ε := by
  rw [bias_congr (.refl X) (.refl Y) (f := f) (f' := f) fun _ => rfl]; exact exists_simulator_iff f ε

/-- A simulator without memory and with c questions a step has error at least (1 − |Y|/|X|)/(c + 3) a question. -/
theorem memory [Subsingleton S.State] (m : M) {c : ℕ} (hc : (S.step m S.init).Asks c) (h : Indifferentiable f S ε) :
    1 - (Fintype.card Y : ℝ) / Fintype.card X ≤ (c + 3) * ε :=
  memoryless_loses m hc h

/-- The retry loop has the law of a program that draws a coin for each try, stops at the first success and then
draws the top bits. It makes at most k tries, and at most 1 / success on average. -/
theorem retry_cost {Ω : Type} [Fintype Ω] [Nonempty Ω] (k : ℕ) (attempt : Ω → Option (GF p × GF p)) :
    (uniform (Coins p L k Ω)).map (retry L k attempt) = (((tries k).run (tryOracle attempt) 0).bind fun r =>
        (uniform (Pad p L × Pad p L)).map fun pad => r.1.bind (write L · pad)) ∧
      (tries (α := GF p × GF p) k).Asks k ∧ .ofReal (success attempt) * meanTries attempt k ≤ 1 := by
  refine ⟨?_, tries_asks k, ?_⟩
  · have e := congrArg (PMF.bind · fun o => (uniform (Pad p L × Pad p L)).map fun pad => o.bind (write L · pad))
      (tries_law attempt k 0)
    simp only [PMF.bind_map, Function.comp_def] at e
    rw [e]
    refine (uniform_prod _).trans (congrArg _ (funext fun c => congrArg _ (funext fun pad => ?_)))
    rw [← findSome_eq_retry]; rfl
  · exact success_mul_mean attempt k

omit [Admissible E] in
/-- The inverse with bits as coins is such a loop. -/
theorem retry_bytes (k P coins) : INVERT_BYTES E L k (some P) coins =
    retry L k (fun c : Bool × Vector Byte L => (TRY E P (c.1, half c.2.toList)).map unmix) coins := by
  simp only [INVERT_BYTES, INVERT, retry, Option.bind_eq_bind, Option.bind_some]
  rw [show (List.ofFn fun i => ((coins.1 i).1, (half (coins.1 i).2.toList : GF p))) =
    (List.ofFn coins.1).map fun c => (c.1, half c.2.toList) by simp [List.map_ofFn, Function.comp_def], List.findSome?_map]
  rfl

/-- Two tries on average. -/
theorem mean_tries (k : ℕ) :
    (∀ P, E384.OnCurve (some P) → P ≠ P0 E384 → meanTries (TRY E384 P) k ≤ .ofReal (2 + 1 / 2 ^ 191)) ∧
    ∀ P, E521.OnCurve (some P) → P ≠ P0 E521 → meanTries (TRY E521 P) k ≤ .ofReal (2 + 1 / 2 ^ 259) :=
  ⟨fun P h hP0 => mean_le _ k (success_384 P h hP0) (by norm_num), fun P h hP0 => mean_le _ k (success_521 P h hP0) (by
    rw [show (262 : ℕ) = 259 + 3 from rfl, pow_add]
    have : (2 : ℝ) ≤ 2 ^ 259 := le_self_pow₀ one_le_two (by norm_num)
    generalize (2 : ℝ) ^ 259 = t at this
    exact ⟨by field_simp; nlinarith, by linarith⟩)⟩

end Games
end Claim
end HashToGroup
