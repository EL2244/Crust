import Spec.Distance
import Spec.Composition
import Spec.Separation
import Spec.Tries
import Spec.Points
import Spec.Sums
import Spec.SymbolAsm
import Spec.SymbolText
import NistP.Edge.QuietDef
import Spec.Baselines
import Spec.InPower
import Spec.Portable
import Gen.Counts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # The claims, without proof

Solution.lean proves theorems of the same names and statements. -/
namespace HashToGroup.Claim
open Standards Sp800186 HashToGroup.Game
open Sec1 (clog2)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

/-! ## The curves and the constants -/

theorem admissible : Admissible E384 ∧ Admissible E521 := sorry

theorem order : N E384 = P384.n ∧ N E521 = P521.n ∧ clog2 P384.p = 8 * 48 ∧ clog2 P521.p + 7 = 8 * 66 := sorry

/-- Hasse's bound. -/
theorem trace_le : τ E ^ 2 ≤ 4 * p := sorry

theorem onCurve_iff (x y : GF p) : E.OnCurve (some (x, y)) ↔ y ^ 2 = g E x := sorry

theorem sqrt (h : p % 8 = 7) (A : GF p) :
    (SQRT A).1 = IS_SQUARE A ∧ (IS_SQUARE A ↔ IsSquare A) ∧
      (SQRT A).2 ^ 2 = (if IS_SQUARE A then A else -A) ∧ IsSquare (SQRT A).2 := sorry

/-! ## The tiling -/

theorem no_root (x : GF p) : g E x ≠ 0 := sorry

theorem tiling : 3 * ETA E ^ 2 = 4 - E.b ^ 2 ∧ g E (X0 E) = ETA E ^ 3 ∧ g E (X1 E) = -ETA E ^ 3 ∧
    ∀ W ≠ 0, g E (X1 E - ETA E / W) = -g E (X0 E + ETA E * W) / W ^ 3 := sorry

/-- In every field with a root α of g, the Möbius map cycles the three roots. -/
theorem cycle {K : Type} [Field K] (ι : GF p →+* K) (α : K) (h : α ^ 3 - 3 * α + ι E.b = 0) :
    let μ (x : K) := ι (X1 E) - ι (ETA E) / ((x - ι (X0 E)) / ι (ETA E))
    μ (μ (μ α)) = α ∧ ∀ x, x ^ 3 - 3 * x + ι E.b = (x - α) * (x - μ α) * (x - μ (μ α)) := sorry

/-- ETA is the root that is a square. -/
theorem eta_unique (η : GF p) : η = ETA E ↔ 3 * η ^ 2 = 4 - E.b ^ 2 ∧ IsSquare η := sorry

theorem tiles (r : GF p) (hr : r ≠ 0) :
    (IsSquare (g E (X0 E + ETA E * r ^ 2)) ↔ ¬IsSquare (g E (X1 E - ETA E / r ^ 2))) ∧
    (IsSquare (g E (X0 E + ETA E * -r ^ 2)) ↔ IsSquare (g E (X1 E - ETA E / -r ^ 2))) := sorry

/-! ## DERIVE -/

/-- Every input gives a valid triple of a point other than the identity. -/
theorem total (bytes : Vector Byte (2 * L)) :
    Represents E (DERIVE E L bytes) (onBytes E L bytes) ∧ onBytes E L bytes ≠ 0 := sorry

theorem total_onPairs (h : GF p × GF p) : Represents E (formB E (mix h)) (onPairs E h) ∧ onPairs E h ≠ 0 := sorry

/-- The abscissa is x or x′ for W = −s² or t², as the text says. -/
theorem abscissa (s t : GF p) :
    let good := IS_SQUARE (g E (X0 E - ETA E * s ^ 2))
    let W := if good then -s ^ 2 else t ^ 2
    let other := if good then odd s else !IS_SQUARE (g E (X0 E + ETA E * W))
    (affine (formB E (s, t))).map (·.1) = some (if other then X1 E - ETA E / W else X0 E + ETA E * W) := sorry

theorem onto (hL : clog2 p ≤ 8 * L) (P : E.Point) (hP : P ≠ 0) : ∃ bytes, onBytes E L bytes = P := sorry

theorem forms (st : GF p × GF p) :
    formA E st = formB E st ∧ affine (formB E st) = some (formC E st) ∧ formC' E st = formC E st ∧
      (formD E st).2 ≠ 0 ∧ (formD E st).1 / (formD E st).2 = (formC E st).1 := sorry

theorem form_AC (st : GF p × GF p) : formAC E st = formC E st := sorry

theorem neg_t (s t : GF p) (ht : t ≠ 0) : point E (formB E (s, -t)) = -point E (formB E (s, t)) := sorry

/-! ## The count -/

theorem not_good : (2 * {s | ¬IsSquare (g E (X0 E - ETA E * s ^ 2))}.ncard : ℤ) = p - 1 + 2 * τ E := sorry

/-- The two sources of a point, and the third of P0. -/
theorem count (x y : GF p) (h : E.OnCurve (some (x, y))) :
    let bad := {s | ¬IsSquare (g E (X0 E - ETA E * s ^ 2))}.ncard
    let parity (y0 : GF p) := if IS_SQUARE y0 then (p + 1) / 2 else (p - 1) / 2
    let W₁ := (x - X0 E) / ETA E
    let W₂ := ETA E / (X1 E - x)
    let s₂ := CNEG (SQRT W₂).2 (!odd (SQRT W₂).2)
    preimages (onPairs E) ⟨some (x, y), h⟩ =
      (if IS_SQUARE W₁ ∧ W₁ ≠ 0 then bad else parity y) + (if IS_SQUARE W₂ then bad else parity (y * W₂ * s₂)) +
        if (x, y) = P0 E then bad else 0 := sorry

theorem count_P0 (P : E.Point) (hP0 : P.1 = some (P0 E)) : (2 * preimages (onPairs E) P : ℤ) = 3 * p - 1 + 4 * τ E := sorry

theorem count_identity : preimages (onPairs E) 0 = 0 := sorry

theorem count_bounds (P : E.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E)) :
    p - 1 + 2 * min (τ E) 0 ≤ preimages (onPairs E) P ∧ preimages (onPairs E) P ≤ p - 1 + 2 * max (τ E) 1 := sorry

/-- The distance from the count alone. -/
theorem bias_onPairs : bias (onPairs E) ≤ |(τ E : ℝ)| / (2 * p) + 8 / p := sorry

/-- What reading bytes adds. -/
theorem bias_onBytes (hL : clog2 p ≤ 8 * L) :
    bias (onBytes E L) ≤ bias (onPairs E) + 2 * (1 - p / 2 ^ clog2 p) := sorry

theorem bias_numbers : bias (onBytes E384 48) ≤ 1 / 2 ^ 195 ∧ bias (onBytes E521 66) ≤ 1 / 2 ^ 263 := sorry

/-- The probability of a point relative to 1/N. -/
theorem pointwise (P : E.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E)) :
    |(preimages (onPairs E) P : ℝ) / p ^ 2 * N E - 1| ≤ (|(τ E : ℝ)| + 13) / p := sorry

theorem pointwise_384 (P : E384.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E384)) :
    |(preimages (onPairs E384) P : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 1 / 2 ^ 194 := sorry

theorem pointwise_521 (P : E521.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E521)) :
    |(preimages (onPairs E521) P : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 1 / 2 ^ 262 := sorry

/-! ## The mixing step -/

theorem mixing (h : GF p × GF p) : unmix (mix h) = h ∧ mix (unmix h) = h := sorry

/-- A fixed half or equal halves. -/
theorem on_lines (a : GF p) (P : E.Point) :
    ∀ f ∈ [fun h => onPairs E (a, h), fun h => onPairs E (h, a), fun h => onPairs E (h, h)],
      preimages f P ≤ if P.1 = some (P0 E) then 3 else 2 := sorry

/-! ## The inverse -/

theorem not_abscissa (y : GF p) : ¬E.OnCurve (some (X1 E, y)) := sorry

theorem try_sound (P : GF p × GF p) (h : E.OnCurve (some P)) (c st) (e : TRY E P c = some st) :
    affine (formB E st) = some P := sorry

theorem try_exact (P : GF p × GF p) (h : E.OnCurve (some P)) (hP0 : P ≠ P0 E) :
    Exact (TRY E P) {st | affine (formB E st) = some P} := sorry

theorem try3_exact (P : GF p × GF p) (h : E.OnCurve (some P)) :
    Exact (TRY3 E P) {st | affine (formB E st) = some P} := sorry

theorem success_near_half (P) (h : E.OnCurve (some P)) (hP0 : P ≠ P0 E) :
    |success (TRY E P) - 1 / 2| ≤ (2 * |(τ E : ℝ)| + 1) / (2 * p) := sorry

theorem success_384 (P) (h : E384.OnCurve (some P)) (hP0 : P ≠ P0 E384) :
    |success (TRY E384 P) - 1 / 2| ≤ 1 / 2 ^ 194 := sorry

theorem success_521 (P) (h : E521.OnCurve (some P)) (hP0 : P ≠ P0 E521) :
    |success (TRY E521 P) - 1 / 2| ≤ 1 / 2 ^ 262 := sorry

/-- What is written is read back, whatever the top bits. -/
theorem write_read (hL : clog2 p ≤ 8 * L) (h : GF p × GF p) (pad) :
    (write L h pad).map (halves L) = some h := sorry

theorem round_trip (hL : clog2 p ≤ 8 * L) {k} (P : E.Point) (coins bytes) (e : INVERT E L k P.1 coins = some bytes) :
    onBytes E L bytes = P := sorry

theorem invert_numbers :
    inverseBias (fun P : E384.Point => INVERT E384 48 256 P.1) ≤ 1 / 2 ^ 195 + 1 / 2 ^ 255 ∧
    inverseBias (fun P : E521.Point => INVERT E521 66 320 P.1) ≤ 1 / 2 ^ 263 + 1 / 2 ^ 319 := sorry

/-- For every point but P0, the halves are uniform among the preimages, up to the failure of all tries. -/
theorem invert_fibre (hL : clog2 p ≤ 8 * L) (k : ℕ) (P) (h : E.OnCurve (some P)) (hP0 : P ≠ P0 E) :
    biasOn (fun coins => (INVERT E L k (some P) coins).map (halves L)) {h' | onPairs E h' = ⟨_, h⟩}
      ≤ (1 - success (TRY E P)) ^ k := sorry

theorem invert_fibre_numbers :
    (∀ P h, P ≠ P0 E384 → biasOn (fun coins => (INVERT E384 48 256 (some P) coins).map (halves 48))
      {h' | onPairs E384 h' = ⟨some P, h⟩} ≤ 1 / 2 ^ 255) ∧
    ∀ P h, P ≠ P0 E521 → biasOn (fun coins => (INVERT E521 66 320 (some P) coins).map (halves 66))
      {h' | onPairs E521 h' = ⟨some P, h⟩} ≤ 1 / 2 ^ 319 := sorry

/-! ## Indifferentiability -/

section
variable (M : Type) [DecidableEq M]

theorem indifferentiable_384 :
    Indifferentiable (M := M) (onBytes E384 48) (samplerSim fun P coins => (INVERT E384 48 256 P.1 coins).getD 0)
      (1 / 2 ^ 195 + 1 / 2 ^ 255) := sorry

theorem indifferentiable_521 :
    Indifferentiable (M := M) (onBytes E521 66) (samplerSim fun P coins => (INVERT E521 66 320 P.1 coins).getD 0)
      (1 / 2 ^ 263 + 1 / 2 ^ 319) := sorry

theorem simulator_asks_once {X Y Ω : Type} [Fintype Ω] [Nonempty Ω] (sample : Y → Ω → X) (m : M) (s) :
    ((samplerSim sample).step m s).Asks 1 := sorry

end

/-! ## Games that use the construction -/

section Games
variable {I M X Y Z : Type} {R : I → Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {f : X → Y} {S : Simulator M X Y} {ε : ℝ}

/-- The chance that A wins a single-stage game on out (f (h m)) differs by at most q ε from the chance that A
composed with S wins it on out (F m). Here q counts the questions of both game and adversary. -/
theorem composition (h : Indifferentiable f S ε) (out : Y → Z) (G : SecurityGame R M Z) (A : Adversary R M X)
    {q : ℕ} (hq : (against G A).Asks q) : |win (out ∘ f) G A - win out G (A.compose S)| ≤ q * ε := sorry

/-- A question of the adversary becomes at most c questions; those of the game stay. -/
theorem composition_cost {G : SecurityGame R M Z} {A : Adversary R M X} {a b c n : ℕ}
    (hS : ∀ m s, (S.step m s).Asks c) (h : (against G A).Cost (weights (a * c) b) n) :
    (against G (A.compose S)).Cost (weights a b) n := sorry

theorem composition_384 (out : E384.Point → Z) (G : SecurityGame R M Z) (A : Adversary R M _) {q : ℕ}
    (hq : (against G A).Asks q) :
    let A' := A.compose (samplerSim fun P coins => (INVERT_BYTES E384 48 256 P.1 coins).getD 0)
    |win (out ∘ onBytes E384 48) G A - win out G A'| ≤ q * 2 ^ (-196.176 : ℝ) ∧ (against G A').Asks q := sorry

theorem composition_521 (out : E521.Point → Z) (G : SecurityGame R M Z) (A : Adversary R M _) {q : ℕ}
    (hq : (against G A).Asks q) :
    let A' := A.compose (samplerSim fun P coins => (INVERT_BYTES E521 66 320 P.1 coins).getD 0)
    |win (out ∘ onBytes E521 66) G A - win out G A'| ≤ q * 2 ^ (-264.493 : ℝ) ∧ (against G A').Asks q := sorry

/-- Other forms of the output, in a game that does not tell them apart. -/
theorem composition_forms (h : Indifferentiable f S ε) (out : Y → Z) {r : Z → Z → Prop} {form : X → Z}
    (hr : ∀ x, r (form x) (out (f x))) {G : SecurityGame R M Z} (hG : Respects r G) (A : Adversary R M X) {q : ℕ}
    (hq : (against G A).Asks q) : |win form G A - win out G (A.compose S)| ≤ q * ε := sorry

/-- Triples, in a game that treats all triples of a point alike. The claims of totality give hc for both maps. -/
theorem composition_triple {f : X → E.Point} {S : Simulator M X E.Point} (h : Indifferentiable f S ε)
    {form : X → Triple p} (hc : ∀ x, Represents E (form x) (f x)) {G : SecurityGame R M (Triple p)}
    (hG : Respects (fun T T' => ∃ P, Represents E T P ∧ Represents E T' P) G) (A : Adversary R M X) {q : ℕ}
    (hq : (against G A).Asks q) :
    |win form G A - win (fun P => P.1.elim (0, 1, 0) fun xy => (xy.1, xy.2, 1)) G (A.compose S)| ≤ q * ε := sorry

/-- Affine coordinates by form C, in any game. -/
theorem composition_affine {S : Simulator M _ E.Point} (h : Indifferentiable (onBytes E L) S ε)
    (G : SecurityGame R M (Option (GF p × GF p))) (A : Adversary R M _) {q : ℕ} (hq : (against G A).Asks q) :
    |win (fun bytes => some (formC E (mix (halves L bytes)))) G A - win (·.1) G (A.compose S)| ≤ q * ε := sorry

/-- An instance of composition: the chance to find a message that lands in a given set. -/
theorem target (h : Indifferentiable f S ε) (hS : ∀ m s, (S.step m s).Asks 1) (B : Finset Y)
    (A : Adversary (fun _ : Unit => M) M X) {q : ℕ} (hA : (A.step () A.init).Asks q) :
    win f (targetGame B) A ≤ (q + 1) * (B.card / Fintype.card Y + ε) := sorry

open scoped Classical in
/-- An instance: whoever names the logarithm of a hash finds the logarithm of any given point Q. The solver runs
A and S and draws at most q + 1 numbers, so that the reduction is as efficient as the simulator is. -/
theorem logarithm [AddCommGroup Y] (h : Indifferentiable f S ε) (hS : ∀ m s, (S.step m s).Asks 1) {P : Y} {n : ℕ}
    [NeZero n] (hn : Fintype.card Y = n) (hP : addOrderOf P = n) (Q : Y)
    (A : Adversary (fun _ : Unit => M × ℤ) M X) {q : ℕ} (hA : (A.step () A.init).Asks q) :
    let solver := logSolver n P Q (A.compose S)
    win f (logGame P) A ≤ (solver.bind fun k => .ret (decide (Q = k • P))).accept randomOracle (fun _ => none)
      + (q + 1) * ε ∧ solver.Asks (q + 1) := sorry

/-- One oracle that also serves other inputs e' m', with answers of the same length. Only the questions on the
inputs e m count. -/
theorem separation {M' W : Type} [DecidableEq M'] [DecidableEq W] (h : Indifferentiable f S ε) {e : M → W}
    {e' : M' → W} (he : e.Injective) (he' : e'.Injective) (hd : ∀ m m', e m ≠ e' m')
    (D : Prog ((M ⊕ M) ⊕ M') (Both (Answer M X Y) fun _ => X) Bool) {q : ℕ} (hq : D.Cost (weights 1 0) q) :
    |D.accept (sharedWorld f e e') (fun _ => none)
      - D.accept (beside (idealWorld S) randomOracle) ((S.init, fun _ => none), fun _ => none)| ≤ q * ε := sorry

/-- An independent oracle of any kind does not help, however often it is asked. -/
theorem independent {Q σ : Type} {A : Q → Type} (O : Oracle Q A σ) (s : σ) (h : Indifferentiable f S ε)
    (D : Prog ((M ⊕ M) ⊕ Q) (Both (Answer M X Y) A) Bool) {q : ℕ} (hq : D.Cost (weights 1 0) q) :
    |D.accept (beside (realWorld f) O) (fun _ => none, s)
      - D.accept (beside (idealWorld S) O) ((S.init, fun _ => none), s)| ≤ q * ε := sorry

/-- Tags keep inputs apart if and only if neither begins (or ends) the other. -/
theorem prefixes (a b : List Byte) : ((∀ m m', a ++ m ≠ b ++ m') ↔ ¬a <+: b ∧ ¬b <+: a) ∧
    ((∀ m m', m ++ a ≠ m' ++ b) ↔ ¬a <:+ b ∧ ¬b <:+ a) := sorry

/-- With no bound on the cost of the simulator, the least error is the bias. -/
theorem least_error [Nonempty M] (f : X → Y) :
    (∃ S : Simulator M X Y, Indifferentiable f S ε) ↔ bias f ≤ ε := sorry

/-- A simulator without memory and with c questions a step has error at least (1 − |Y|/|X|)/(c + 3) a question. -/
theorem memory [Subsingleton S.State] (m : M) {c : ℕ} (hc : (S.step m S.init).Asks c) (h : Indifferentiable f S ε) :
    1 - (Fintype.card Y : ℝ) / Fintype.card X ≤ (c + 3) * ε := sorry

/-- The retry loop has the law of a program that draws a coin for each try, stops at the first success and then
draws the top bits. It makes at most k tries, and at most 1 / success on average. -/
theorem retry_cost {Ω : Type} [Fintype Ω] [Nonempty Ω] (k : ℕ) (attempt : Ω → Option (GF p × GF p)) :
    (uniform (Coins p L k Ω)).map (retry L k attempt) = (((tries k).run (tryOracle attempt) 0).bind fun r =>
        (uniform (Pad p L × Pad p L)).map fun pad => r.1.bind (write L · pad)) ∧
      (tries (α := GF p × GF p) k).Asks k ∧ .ofReal (success attempt) * meanTries attempt k ≤ 1 := sorry

omit [Admissible E] in
/-- The inverse with bits as coins is such a loop. -/
theorem retry_bytes (k P coins) : INVERT_BYTES E L k (some P) coins =
    retry L k (fun c : Bool × Vector Byte L => (TRY E P (c.1, half c.2.toList)).map unmix) coins := sorry

/-- Two tries on average. -/
theorem mean_tries (k : ℕ) :
    (∀ P, E384.OnCurve (some P) → P ≠ P0 E384 → meanTries (TRY E384 P) k ≤ .ofReal (2 + 1 / 2 ^ 191)) ∧
    ∀ P, E521.OnCurve (some P) → P ≠ P0 E521 → meanTries (TRY E521 P) k ≤ .ofReal (2 + 1 / 2 ^ 259) := sorry

end Games

/-! ## The cubic, lines and special inputs -/

/-- The cubic is irreducible. Over any extension field the map x ↦ x′ has order 3 and takes a root to another root. -/
theorem cubic : Irreducible (Polynomial.X ^ 3 - 3 * Polynomial.X + Polynomial.C E.b) ∧
    ∀ (K : Type) [Field K] (φ : GF p →+* K) (x : K),
      let turn (x : K) := φ (X1 E) - φ (ETA E) ^ 2 / (x - φ (X0 E))
      (x ≠ φ (X0 E) → x ≠ φ (X1 E) → turn (turn (turn x)) = x) ∧
        (x ^ 3 - 3 * x + φ E.b = 0 → turn x ^ 3 - 3 * turn x + φ E.b = 0 ∧ turn x ≠ x) := sorry

theorem first_abscissa : {t | IsSquare (g E (X0 E + ETA E * t ^ 2))}.ncard = (p - 1) / 2 := sorry

/-- Every line in a direction along which both s and t move. -/
theorem on_line (h0 h1 d0 d1 : GF p) (hs : d0 + d1 ≠ 0) (ht : d0 + 2 * d1 ≠ 0) (P : E.Point) :
    preimages (fun j => onPairs E (h0 + j * d0, h1 + j * d1)) P ≤ if P.1 = some (P0 E) then 3 else 2 := sorry

/-- With s fixed and good the output is one of two opposite points. -/
theorem fixed_s (s t : GF p) (good : IS_SQUARE (g E (X0 E - ETA E * s ^ 2))) :
    point E (formB E (s, t)) = if odd t then -point E (formB E (s, 0)) else point E (formB E (s, 0)) := sorry

/-- With t fixed the output is the same for all s that are not good. -/
theorem fixed_t (s s' t : GF p) (h : ¬IS_SQUARE (g E (X0 E - ETA E * s ^ 2)))
    (h' : ¬IS_SQUARE (g E (X0 E - ETA E * s' ^ 2))) : formB E (s, t) = formB E (s', t) := sorry

theorem t_zero (s : GF p) :
    affine (formB E (s, 0)) = some (P0 E) ↔ s = 0 ∨ ¬IS_SQUARE (g E (X0 E - ETA E * s ^ 2)) := sorry

/-- The two degenerate lines through the origin. -/
theorem through_origin (P : E.Point) (hP0 : P.1 = some (P0 E)) :
    preimages (fun h => onPairs E (h, -h)) P = (p + 1) / 2 ∧ preimages (fun h => onPairs E (h, -h)) (-P) = (p - 1) / 2 ∧
      (2 * preimages (fun h => onPairs E (-2 * h, h)) P : ℤ) = p + 1 + 2 * τ E := sorry

theorem zero_input : affine (DERIVE E L 0) = some (P0 E) := sorry

/-- On P-521, a second half that is the complement of the first gives s = 0. -/
theorem complement_521 (X : Vector Byte 66) :
    (mix (halves (p := P521.p) 66 (X ++ X.map (~~~·)))).1 = 0 ∧
      (affine (DERIVE E521 66 (X ++ X.map (~~~·)))).map (·.1) = some (X0 E521) := sorry

/-- On P-384 it fixes s at a good value, so that the output is one of two opposite points, other than ±P0. -/
theorem complement_384 (X : Vector Byte 48) :
    let s : GF P384.p := .ofNat _ (2 ^ 384 - 1)
    let Q := point E384 (formB E384 (s, 0))
    IS_SQUARE (g E384 (X0 E384 - ETA E384 * s ^ 2)) ∧ Q.1.map (·.1) ≠ some (X0 E384) ∧
      (mix (halves (p := P384.p) 48 (X ++ X.map (~~~·)))).1 = s ∧
      (onBytes E384 48 (X ++ X.map (~~~·)) = Q ∨ onBytes E384 48 (X ++ X.map (~~~·)) = -Q) := sorry

/-- A fixed half or equal halves, counted on byte strings. -/
theorem on_lines_384 (A : Vector Byte 48) (P : E384.Point) :
    ∀ f ∈ [fun X => onBytes E384 48 (A ++ X), fun X => onBytes E384 48 (X ++ A), fun X => onBytes E384 48 (X ++ X)],
      preimages (α := Vector Byte 48) f P ≤ if P.1 = some (P0 E384) then 6 else 4 := sorry

theorem on_lines_521 (A : Vector Byte 66) (P : E521.Point) :
    ∀ f ∈ [fun X => onBytes E521 66 (A ++ X), fun X => onBytes E521 66 (X ++ A), fun X => onBytes E521 66 (X ++ X)],
      preimages (α := Vector Byte 66) f P ≤ if P.1 = some (P0 E521) then 512 else 384 := sorry

/-! ## Further counts, and what is attained -/

theorem count_neg_P0 (P : E.Point) (hP0 : P.1 = some (P0 E)) : preimages (onPairs E) (-P) = p - 1 + τ E := sorry

theorem success_P0 : success (TRY E (P0 E)) = (p + τ E) / (2 * p) := sorry

theorem bias_onPairs_lt (h : 0 < τ E) : bias (onPairs E) < (2 * τ E + 3) / (4 * p) := sorry

theorem count_attained :
    (∀ n ∈ [(P384.p : ℤ) - 1, P384.p - 1 + 2 * τ E384], ∃ P : E384.Point,
      P.1 ≠ some (P0 E384) ∧ preimages (onPairs E384) P = n) ∧
    ∀ n ∈ [(P521.p : ℤ) - 1, P521.p - 1 + 2 * τ E521], ∃ P : E521.Point,
      P.1 ≠ some (P0 E521) ∧ preimages (onPairs E521) P = n := sorry

/-- The exact distance of the two reduced halves from a uniform pair, for the prime of an admissible curve. -/
theorem bias_halves (E : Weierstrass (GF p)) [Admissible E] (hL : clog2 p ≤ 8 * L)
    (h : (2 ^ clog2 p) ^ 2 ≤ 2 * p ^ 2) :
    bias (halves (p := p) L) = (2 * p - 2 ^ clog2 p) ^ 2 * (1 / p ^ 2 - 1 / (2 ^ clog2 p) ^ 2) := sorry

/-! ## The exponents as decimals -/

theorem exponents_384 :
    (τ E384 : ℝ) ∈ Set.Icc (2 ^ (189.823 : ℝ)) (2 ^ (189.824 : ℝ)) ∧
    (τ E384 : ℝ) / P384.p ∈ Set.Icc (2 ^ (-194.177 : ℝ)) (2 ^ (-194.176 : ℝ)) ∧
    bias (halves (p := P384.p) 48) ∈ Set.Icc (2 ^ (-255 : ℝ)) (2 ^ (-254.999 : ℝ)) := sorry

theorem exponents_521 :
    (τ E521 : ℝ) ∈ Set.Icc (2 ^ (258.506 : ℝ)) (2 ^ (258.507 : ℝ)) ∧
    (τ E521 : ℝ) / P521.p ∈ Set.Icc (2 ^ (-262.494 : ℝ)) (2 ^ (-262.493 : ℝ)) ∧
    bias (halves (p := P521.p) 66) ∈ Set.Icc (2 ^ (-520.001 : ℝ)) (2 ^ (-520 : ℝ)) := sorry

/-- The probability of a point relative to 1/N, from field elements and from bytes, and the success of a try. -/
theorem pointwise_decimal_384 (P) (h : E384.OnCurve (some P)) (hP0 : P ≠ P0 E384) :
    |(preimages (onPairs E384) ⟨_, h⟩ : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 2 ^ (-194.176 : ℝ) ∧
    |(preimages (onBytes E384 48) ⟨_, h⟩ : ℝ) / 256 ^ 96 * P384.n - 1| ≤ 2 ^ (-194.176 : ℝ) ∧
    |success (TRY E384 P) - 1 / 2| ≤ 2 ^ (-194.176 : ℝ) := sorry

theorem pointwise_decimal_521 (P) (h : E521.OnCurve (some P)) (hP0 : P ≠ P0 E521) :
    |(preimages (onPairs E521) ⟨_, h⟩ : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 2 ^ (-262.493 : ℝ) ∧
    |(preimages (onBytes E521 66) ⟨_, h⟩ : ℝ) / 256 ^ 132 * P521.n - 1| ≤ 2 ^ (-262.493 : ℝ) ∧
    |success (TRY E521 P) - 1 / 2| ≤ 2 ^ (-262.493 : ℝ) := sorry

/-! ## The symbol from division steps

The model of code/c/symbol.c returns the mask of IS_SQUARE, and the inverse, on every field element. -/

theorem symbol_384 (x : List (BitVec 64)) (a : GF P384.p) (hl : x.length = 6) (hx : Symbol.value x = a.val) :
    let mask : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    let m := (Symbol.invertIsSquare x Symbol.P384).1
    let inv := (Symbol.invertIsSquare x Symbol.P384).2
    Symbol.isSquare x Symbol.P384 = mask ∧ m = mask ∧ inv.length = 6 ∧ Symbol.value inv = a⁻¹.val := sorry

theorem symbol_521 (x : List (BitVec 64)) (a : GF P521.p) (hl : x.length = 9) (hx : Symbol.value x = a.val) :
    let mask : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    let m := (Symbol.invertIsSquare x Symbol.P521).1
    let inv := (Symbol.invertIsSquare x Symbol.P521).2
    Symbol.isSquare x Symbol.P521 = mask ∧ m = mask ∧ inv.length = 9 ∧ Symbol.value inv = a⁻¹.val := sorry



/-- The same of the text of code/c/symbol.c as read for AArch64 with the step in C, in note 000002's semantics of C. -/
theorem symbol_text_384 (x y : List (BitVec 64)) (a b : GF P384.p) (hl : x.length = 6 ∧ y.length = 6)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P384.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.Returns (Symbol.one "p384_is_square" 6) x [mask a] ∧
    Symbol.Returns (Symbol.two "p384_is_square2" 6) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.Returns (Symbol.inverse "p384_invert_is_square" 6) x (inv ++ [mask a]) := sorry

theorem symbol_text_521 (x y : List (BitVec 64)) (a b : GF P521.p) (hl : x.length = 9 ∧ y.length = 9)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P521.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.Returns (Symbol.one "p521_is_square" 9) x [mask a] ∧
    Symbol.Returns (Symbol.two "p521_is_square2" 9) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.Returns (Symbol.inverse "p521_invert_is_square" 9) x (inv ++ [mask a]) := sorry

/-- In that text, branches, addresses, shift counts and comparisons don't depend on the contents of memory. -/
theorem symbol_text_quiet (X : NistP.Edge.Outside) :
    ∀ f ∈ ["p384_is_square", "p521_is_square", "p384_is_square2", "p521_is_square2", "p384_invert_is_square",
      "p521_invert_is_square"], NistP.Edge.Quiet Symbol.text X f [] [] := sorry

theorem symbol_text_step (w : Symbol.Regs) : Symbol.Returns Symbol.once w.words (Symbol.step w).words := sorry

/-- The same statements with the step outside the text, as for the step in AArch64 assembly. -/
theorem symbol_frame_384 (x y : List (BitVec 64)) (a b : GF P384.p) (hl : x.length = 6 ∧ y.length = 6)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P384.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.ReturnsOver (Symbol.one "p384_is_square" 6) x [mask a] ∧
    Symbol.ReturnsOver (Symbol.two "p384_is_square2" 6) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.ReturnsOver (Symbol.inverse "p384_invert_is_square" 6) x (inv ++ [mask a]) := sorry

theorem symbol_frame_521 (x y : List (BitVec 64)) (a b : GF P521.p) (hl : x.length = 9 ∧ y.length = 9)
    (hx : Symbol.value x = a.val) (hy : Symbol.value y = b.val) :
    let mask (a : GF P521.p) : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
    Symbol.ReturnsOver (Symbol.one "p521_is_square" 9) x [mask a] ∧
    Symbol.ReturnsOver (Symbol.two "p521_is_square2" 9) (x ++ y) [mask a, mask b] ∧
    ∃ inv, Symbol.value inv = a⁻¹.val ∧ Symbol.ReturnsOver (Symbol.inverse "p521_invert_is_square" 9) x (inv ++ [mask a]) := sorry

/-- If the step writes through its argument only. Its call is seen, its inside is not. -/
theorem symbol_frame_quiet (X : NistP.Edge.Outside) (h : NistP.Edge.Tame X ["step"] []) :
    ∀ f ∈ ["p384_is_square", "p521_is_square", "p384_is_square2", "p521_is_square2", "p384_invert_is_square",
      "p521_invert_is_square"], NistP.Edge.Quiet Symbol.frame X f [] ["step"] := sorry

/-! ## The distance, with a bound on character sums -/

/-- Stepanov's bound for a polynomial that is not a constant times a square. -/
theorem character_sum {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (f : Polynomial (ZMod q))
    (hf : ∀ c r, f ≠ Polynomial.C c * r ^ 2) :
    |((∑ x, quadraticChar (ZMod q) (f.eval x) : ℤ) : ℝ)| ≤ 6 * (f.natDegree + 1) * √q := sorry

/-- The points with x ≠ X0, by which of W₁ = (x − X0)/ETA and W₂ = ETA/(X1 − x) are squares. -/
theorem classes :
    let κ : ℤ := ∑ x, quadraticChar (GF p) ((x - X0 E) * (X1 E - x) * g E x)
    let size (a b : Bool) : ℤ := {P | E.OnCurve (some P) ∧ P.1 ≠ X0 E ∧
      IS_SQUARE ((P.1 - X0 E) / ETA E) = a ∧ IS_SQUARE (ETA E / (X1 E - P.1)) = b}.ncard
    4 * size true true = p - 3 + τ E + κ ∧ 4 * size false false = p + 1 - 3 * τ E + κ ∧
      4 * size true false = p - 3 - τ E - κ ∧ 4 * size false true = p - 3 - τ E - κ ∧
      |(κ : ℝ)| ≤ 36 * √p := sorry

/-- The distance is |τ|/4p up to 25/p, in both directions. -/
theorem bias_onPairs_sharp : |bias (onPairs E) - |(τ E : ℝ)| / (4 * p)| ≤ 25 / p := sorry

/-- What reading bytes can add or take away. -/
theorem bias_onBytes_sharp (hL : clog2 p ≤ 8 * L) :
    |bias (onBytes E L) - bias (onPairs E)| ≤ 2 * (1 - p / 2 ^ clog2 p) := sorry

theorem bias_numbers_sharp :
    bias (onBytes E384 48) ∈ Set.Icc (2 ^ (-196.177 : ℝ)) (2 ^ (-196.176 : ℝ)) ∧
    bias (onBytes E521 66) ∈ Set.Icc (2 ^ (-264.494 : ℝ)) (2 ^ (-264.493 : ℝ)) := sorry

/-- Indifferentiability with a simulator whose coins are bits. -/
theorem indifferentiable_bits (M : Type) [DecidableEq M] :
    Indifferentiable (M := M) (onBytes E384 48)
      (samplerSim fun P coins => (INVERT_BYTES E384 48 256 P.1 coins).getD 0) (2 ^ (-196.176 : ℝ)) ∧
    Indifferentiable (M := M) (onBytes E521 66)
      (samplerSim fun P coins => (INVERT_BYTES E521 66 320 P.1 coins).getD 0) (2 ^ (-264.493 : ℝ)) := sorry

/-! ## The fourth-root map -/
namespace FourthRoot
open HashToGroup.FourthRoot

theorem root (h : p % 16 = 15) (s q : GF p) (hs : s ≠ 0) (hq : q ≠ 0) :
    let sq := (ROOT s q).1
    let z := (ROOT s q).2.1
    let r := (ROOT s q).2.2
    (sq ↔ IsSquare s) ∧ z ^ 2 = (if sq then s else -s) ∧ r ^ 2 * q = z ∧ IsSquare (q * r) := sorry

theorem root_unique (h : p % 16 = 15) (s q z r : GF p) (hs : s ≠ 0) (hq : q ≠ 0)
    (h1 : z ^ 2 = s ∨ z ^ 2 = -s) (h2 : r ^ 2 * q = z) (h3 : IsSquare (q * r)) : (ROOT s q).2 = (z, r) := sorry

theorem complete_addition (S T : Triple p) (P Q : E.Point) (hP : Represents E S P) (hQ : Represents E T Q) :
    Represents E (ADD E S T) (P + Q) := sorry

/-- Weil's bound for the sum of χ(x(P) − c) ψ(P) over the points other than the identity. -/
theorem weil (c : GF p) (ψ : AddChar E.Point ℂ) :
    ‖∑ P : E.Point, (P.1.elim 0 fun xy => quadraticChar (GF p) (xy.1 - c) : ℤ) * ψ P‖ ≤ 2 * √p + 1 := sorry

variable (h16 : p % 16 = 15)
include h16

/-- Both triples are valid on every input, and the output is a valid triple of their sum. -/
theorem total (uv : GF p × GF p) :
    let P1 := (points E uv).1
    let P2 := (points E uv).2
    Represents E P1 (point E P1) ∧ Represents E P2 (point E P2) ∧
      Represents E (MAP E uv) (point E P1 + point E P2) ∧ FourthRoot.onPairs E uv = point E P1 + point E P2 := sorry

theorem try_exact (P : E.Point) : Exact (FourthRoot.TRY E P.1) {uv | uv.2 ≠ 0 ∧ FourthRoot.onPairs E uv = P} := sorry

theorem round_trip (hL : clog2 p ≤ 8 * L) {k} (P : E.Point) (coins bytes)
    (e : FourthRoot.INVERT E L k P.1 coins = some bytes) : FourthRoot.onBytes E L bytes = P := sorry

omit h16

theorem bias_onPairs (h16 : p % 16 = 15) :
    bias (FourthRoot.onPairs E) ≤ √2 / √p + 2200 / p := sorry

theorem bias_numbers :
    bias (FourthRoot.onBytes E384 48) ≤ 2 ^ (-191.499 : ℝ) ∧ bias (FourthRoot.onBytes E521 66) ≤ 2 ^ (-259.999 : ℝ) := sorry

theorem onto (h16 : p % 16 = 15) (hp : 2 ^ 19 ≤ p) (hL : clog2 p ≤ 8 * L) :
    Function.Surjective (FourthRoot.onPairs E) ∧ Function.Surjective (FourthRoot.onBytes E L) := sorry

/-- Every point has p + O(√p) preimages and a try succeeds with probability 1/2 + O(1/√p), the identity included. -/
theorem count_bounds (h16 : p % 16 = 15) (P : E.Point) :
    |(preimages (FourthRoot.onPairs E) P : ℝ) - p| ≤ 520 * √p + 479 ∧
      |success (FourthRoot.TRY E P.1) - 1 / 2| ≤ 260 / √p + 64 / p := sorry

theorem pointwise_384 (P : E384.Point) :
    |(preimages (FourthRoot.onPairs E384) P : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 1 / 2 ^ 182 ∧
      |success (FourthRoot.TRY E384 P.1) - 1 / 2| ≤ 1 / 2 ^ 183 := sorry

theorem pointwise_521 (P : E521.Point) :
    |(preimages (FourthRoot.onPairs E521) P : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 1 / 2 ^ 251 ∧
      |success (FourthRoot.TRY E521 P.1) - 1 / 2| ≤ 1 / 2 ^ 252 := sorry

theorem invert_numbers :
    inverseBias (fun P : E384.Point => FourthRoot.INVERT E384 48 256 P.1) ≤ 2 ^ (-191.499 : ℝ) ∧
    inverseBias (fun P : E521.Point => FourthRoot.INVERT E521 66 320 P.1) ≤ 2 ^ (-259.999 : ℝ) := sorry

/-- The preimages that the inverse does not draw. -/
theorem count_v_zero (h16 : p % 16 = 15) (P : E.Point) : preimages (fun u => FourthRoot.onPairs E (u, 0)) P ≤ 352 := sorry

/-- For every point, the identity included, the halves are nearly uniform among the preimages. -/
theorem invert_fibre (h16 : p % 16 = 15) (hL : clog2 p ≤ 8 * L) (k : ℕ) (P : E.Point) :
    biasOn (fun coins => (FourthRoot.INVERT E L k P.1 coins).map (halves L)) {uv | FourthRoot.onPairs E uv = P}
      ≤ (1 - success (FourthRoot.TRY E P.1)) ^ k + 352 / preimages (FourthRoot.onPairs E) P := sorry

theorem invert_fibre_numbers :
    (∀ P : E384.Point, biasOn (fun coins => (FourthRoot.INVERT E384 48 256 P.1 coins).map (halves 48))
      {uv | FourthRoot.onPairs E384 uv = P} ≤ 1 / 2 ^ 255) ∧
    ∀ P : E521.Point, biasOn (fun coins => (FourthRoot.INVERT E521 66 320 P.1 coins).map (halves 66))
      {uv | FourthRoot.onPairs E521 uv = P} ≤ 1 / 2 ^ 319 := sorry

theorem indifferentiable (M : Type) [DecidableEq M] :
    Indifferentiable (M := M) (FourthRoot.onBytes E384 48)
      (samplerSim fun P coins => (FourthRoot.INVERT E384 48 256 P.1 coins).getD 0) (2 ^ (-191.499 : ℝ)) ∧
    Indifferentiable (M := M) (FourthRoot.onBytes E521 66)
      (samplerSim fun P coins => (FourthRoot.INVERT E521 66 320 P.1 coins).getD 0) (2 ^ (-259.999 : ℝ)) := sorry

/-- Indifferentiability with a simulator whose coins are bits. -/
theorem indifferentiable_bits (M : Type) [DecidableEq M] :
    Indifferentiable (M := M) (FourthRoot.onBytes E384 48)
      (samplerSim fun P coins => (FourthRoot.INVERT_BYTES E384 48 256 P.1 coins).getD 0) (2 ^ (-191.499 : ℝ)) ∧
    Indifferentiable (M := M) (FourthRoot.onBytes E521 66)
      (samplerSim fun P coins => (FourthRoot.INVERT_BYTES E521 66 320 P.1 coins).getD 0) (2 ^ (-259.999 : ℝ)) := sorry

end FourthRoot
end HashToGroup.Claim

namespace HashToGroup.Claim
open Standards Sp800186

/-! ## The total branch and sums of two maps -/
namespace Sums
open Rfc9380 (CMOV SSWU IsSqrt map_to_curve_simple_swu P384_XMD_SHA384_SSWU_RO P521_XMD_SHA512_SSWU_RO)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [OddOrder E]

omit [OddOrder E] in
theorem oddOrder [Admissible E] : OddOrder E := sorry

theorem total_branch (t : GF p) : Represents E (TOTAL E t) (totalBranch E t) ∧ totalBranch E t ≠ 0 ∧
    ∀ s, ¬IS_SQUARE (g E (X0 E - ETA E * s ^ 2)) → formB E (s, t) = TOTAL E t := sorry

theorem total_preimages (P : E.Point) : preimages (totalBranch E) P ≤ 2 := sorry

theorem total_characters (ψ : AddChar E.Point ℂ) (h : ψ ≠ 1) : ‖∑ t, ψ (totalBranch E t)‖ ≤ 2 * √p + 3 := sorry

/-- A quarter of the points is missed. -/
theorem total_alone : |({P | preimages (totalBranch E) P = 0}.ncard : ℝ) - N E / 4| ≤ 10 * √p + 1 ∧
    (collisions (totalBranch E) : ℝ) ≤ (3 * p + 1) / 2 + 19 * √p ∧
    |bias (totalBranch E) - 1 / 4| ≤ (12 * √p + 2) / N E := sorry

/-- The total branch plus any map. -/
theorem bias_add {α : Type} [Fintype α] [Nonempty α] (f : α → E.Point) :
    bias (fun c : GF p × α => totalBranch E c.1 + f c.2)
      ≤ (2 * √p + 3) * √(N E * collisions f - Fintype.card α ^ 2) / (2 * p * Fintype.card α) := sorry

theorem bias_add_of_preimages (f : GF p → E.Point) (m : ℕ) (h : ∀ P, preimages f P ≤ m) :
    bias (fun c : GF p × GF p => totalBranch E c.1 + f c.2) ≤ (2 * √p + 3) / (2 * p) * √(m * N E / p - 1) := sorry

theorem inverse (h : p % 8 = 7) {α : Type} (f : α → E.Point) (P : E.Point) :
    Exact (TRYSUM E (fun j => (f j).1) P.1) {c | totalBranch E c.1 + f c.2 = P} := sorry

theorem inverse_mean (h : p % 8 = 7) {α : Type} [Fintype α] [Nonempty α] (f : α → E.Point) :
    (∑ P : E.Point, success (TRYSUM E (fun j => (f j).1) P.1)) / N E = p / (2 * N E) := sorry

theorem bias_twice : bias (fun c : GF p × GF p => totalBranch E c.1 + totalBranch E c.2)
    ≤ (2 * √p + 3) * √(N E * ((3 * p + 1) / 2 + 19 * √p) - p ^ 2) / (2 * p * p) := sorry

/-- The sum in the group is the function that the code is compared with. -/
theorem twice_eq (t u : GF p) : (totalBranch E t + totalBranch E u).1 = Baseline.totalTwice E t u := sorry

theorem twice_numbers :
    bias (fun X : Vector Byte (2 * 48) => totalBranch E384 (halves 48 X).1 + totalBranch E384 (halves 48 X).2)
      ≤ 2 ^ (-192.499 : ℝ) ∧
    bias (fun X : Vector Byte (2 * 66) => totalBranch E521 (halves 66 X).1 + totalBranch E521 (halves 66 X).2)
      ≤ 2 ^ (-260.999 : ℝ) := sorry

theorem icart (h : p % 3 = 2) : (∀ u, E.OnCurve (ICART E u)) ∧ ∀ P, preimages (ICART E) P ≤ 4 := sorry

theorem sixth_root (h : p % 12 = 11) (h3 : ¬3 ∣ N E) (t u : GF p) :
    Represents E (SixthRoot.MAP E (t, u)) (toPoint E (ICART E (3 * CMOV t 1 (t = 0))) + totalBranch E u) := sorry

theorem bias_sixth_root (h : p % 12 = 11) (h3 : ¬3 ∣ N E) :
    bias (fun tu => point E (SixthRoot.MAP E tu))
      ≤ (2 * √p + 3) * √(N E * (4 * p + 5) - p ^ 2) / (2 * p * p) := sorry

theorem sixth_root_numbers : P384.p % 12 = 11 ∧ ¬3 ∣ N E384 ∧
    bias (fun X : Vector Byte (2 * 48) => point E384 (SixthRoot.MAP E384 (halves 48 X))) ≤ 2 ^ (-191.207 : ℝ) := sorry

theorem swu_collisions (Z : GF p) (sqrt : GF p → GF p) (c : SSWU E.a E.b Z) (s : IsSqrt sqrt) :
    collisions (map_to_curve_simple_swu sqrt E.a E.b Z) ≤ 4 * p + 21 := sorry

/-- The total branch plus the map of the suites of RFC 9380. -/
theorem swu_numbers :
    (∀ u, E384.OnCurve (P384_XMD_SHA384_SSWU_RO.f u)) ∧ (∀ u, E521.OnCurve (P521_XMD_SHA512_SSWU_RO.f u)) ∧
    bias (fun X : Vector Byte (2 * 48) =>
      totalBranch E384 (halves 48 X).1 + toPoint E384 (P384_XMD_SHA384_SSWU_RO.f (halves 48 X).2)) ≤ 2 ^ (-191.207 : ℝ) ∧
    bias (fun X : Vector Byte (2 * 66) =>
      totalBranch E521 (halves 66 X).1 + toPoint E521 (P521_XMD_SHA512_SSWU_RO.f (halves 66 X).2)) ≤ 2 ^ (-259.707 : ℝ) := sorry

end Sums

/-! ## The fourth-root map for every p ≡ 3 mod 4 -/
namespace AnyPrime
open HashToGroup.FourthRoot.AnyPrime

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [OddOrder E]

theorem power (h : p % 4 = 3) (k : ℕ) (hk : 0 < k ∧ 4 * k ≡ 1 [MOD (p - 1) / 2]) :
    IsRoot (POWER (p := p) k) := sorry

theorem exponents : (p % 8 = 7 → 4 * ((p + 1) / 8) ≡ 1 [MOD (p - 1) / 2]) ∧
    (p % 8 = 3 → 4 * ((3 * p - 1) / 8) ≡ 1 [MOD (p - 1) / 2]) := sorry

omit [OddOrder E] in
theorem printed (h : p % 8 = 7) : MAP E (POWER ((p + 1) / 8)) = FourthRoot.MAP E := sorry

theorem total (ROOT) (h : IsRoot ROOT) (uv : GF p × GF p) :
    let P1 := (points E ROOT uv).1
    let P2 := (points E ROOT uv).2
    Represents E P1 (point E P1) ∧ Represents E P2 (point E P2) ∧
      Represents E (MAP E ROOT uv) (point E P1 + point E P2) := sorry

theorem bias_onPairs (ROOT) (h : IsRoot ROOT) :
    bias (fun uv => point E (MAP E ROOT uv))
      ≤ ((√p + 2) * √(4 * N E * (p - 1) - (p - 1) ^ 2) + (√p + 1) * √(8 * N E * (p - 1) - (p - 1) ^ 2)) / (2 * p ^ 2)
        + (2 * p - 1) / p ^ 2 := sorry

end AnyPrime

/-! ## The fourth-root map: relations and the mean success rate -/
namespace FourthRoot
open HashToGroup.FourthRoot

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E]

omit [Admissible E] in
theorem v_zero (u : GF p) : MAP E (u, 0) = MAP E (u, 1) := sorry

theorem neg (h16 : p % 16 = 15) (u v : GF p) (hu : u ≠ 0) (hv : v ≠ 0) :
    let sq := IS_SQUARE (g E (X0 E + ETA E * u ^ 2))
    FourthRoot.onPairs E (-u, CNEG v sq) = -FourthRoot.onPairs E (u, v) ∧
      point E (points E (-u, CNEG v (!sq))).1 = point E (points E (u, v)).1 ∧
      point E (points E (-u, CNEG v (!sq))).2 = -point E (points E (u, v)).2 := sorry

/-- The coins are all pairs (s, bit); those with s = 0 fail. -/
theorem mean_success (h16 : p % 16 = 15) :
    (∑ P : E.Point, success (FourthRoot.TRY E P.1)) / N E = (p - 1) / (2 * N E) := sorry

end FourthRoot

end HashToGroup.Claim

/-! ## The steps of the symbol in assembly, on the processor model of note 000015 -/
namespace Symbol.Asm
open Isa Isa.Core Isa.X86

theorem x86_step {env : Env} {ρ : Name → Nat} (hρ : Apart ρ x86Names 16) {s : State} {b : W}
    (code : At env (x86 ρ) s.rip b) (zero : s.reg (ρ .zero) = 0) :
    Runs env (x86 ρ) s b fun reg => regs ρ .a reg = step (regs ρ .a s.reg) ∧
      ∀ l, l ∉ [.a, .g, .c, .s, .t, .z, .p, .i, Name.o].map ρ ++ flags → reg l = s.reg l := sorry

theorem lanes_step {env : Env} {ρ : Name → Nat} (hρ : Apart ρ laneNames 16) {s : State} {b : W}
    (code : At env (lanes ρ) s.rip b)
    (consts : ∀ j < 2, s.reg (.v (ρ .zero) j) = 0 ∧ s.reg (.v (ρ .one) j) = 1 ∧ s.reg (.v (ρ .ones) j) = -1) :
    Runs env (lanes ρ) s b fun reg =>
      (∀ j < 2, regs (fun x => .v (ρ x) j) .n reg = step (regs (fun x => .v (ρ x) j) .a s.reg)) ∧
      ∀ l, (∀ x ∈ [.g, .c, .s, .t, .z, .o, Name.n], ∀ j < 8, l ≠ Loc.v (ρ x) j) → reg l = s.reg l := sorry

theorem a64_step {env : Env} {ρ : Name → Nat} (hρ : Apart ρ a64Names 31) {s : State} {b : W}
    (code : At env (a64 ρ) s.rip b) :
    Runs env (a64 ρ) s b fun reg => regs (A64.xLoc ∘ ρ) .n reg = step (regs (A64.xLoc ∘ ρ) .a s.reg) ∧
      ∀ l, l ∉ [.g, .c, .s, .t, .n, .h, .p, Name.i].map (A64.xLoc ∘ ρ) ++ flags → reg l = s.reg l := sorry

end Symbol.Asm

/-! ## The C programs

On the text of code/c as read, for every meaning in which the routines of library.h keep their contracts. -/
namespace HashToGroup.Claim.Code
open Standards Sp800186 HashToGroup.Code Baseline Rfc9380
open Rfc8017 (OS2IP)
open NistP.Word (Implements)

/-- DERIVE: forms A and B give its triple; these, form C, form AC and form C′ give its point; form D; two inputs. -/
theorem derive : OnAll fun E B F => ∀ v u : Vector Byte (2 * B.L),
    (∀ f ∈ ["derive_a_projective", "derive_a_serial_projective", "derive_b_projective"],
      B.Triple (B.run F f v.toList) 0 (DERIVE E B.L v)) ∧
    (∀ f ∈ ["derive_a_affine", "derive_a_serial_affine", "derive_b_affine", "derive_c_affine", "derive_ac_affine",
        "derive_c_gcd_affine"], B.Affine (B.run F f v.toList) 0 (affine (DERIVE E B.L v))) ∧
    (let y := B.run F "derive_d_x_only" v.toList
     B.Is 8 (B.at y 0) (formD E (mix (halves B.L v))).1 ∧ B.Is 8 (B.at y 1) (formD E (mix (halves B.L v))).2) ∧
    (let y := B.run F "derive_b_x2_projective" (v.toList ++ u.toList)
     B.Triple y 0 (DERIVE E B.L v) ∧ B.Triple y 1 (DERIVE E B.L u)) ∧
    (let y := B.run F "derive_b_x2_affine" (v.toList ++ u.toList)
     B.Affine y 0 (affine (DERIVE E B.L v)) ∧ B.Affine y 1 (affine (DERIVE E B.L u))) := sorry

/-- The fourth-root map: as written, with shared products, with the exponent (p + 1)/8, on two inputs, and with the
inversion inside the power. -/
theorem fourth_root : OnAll fun E B F => ∀ v u : Vector Byte (2 * B.L),
    (∀ f ∈ ["fourth_root_written", "fourth_root_shared", "fourth_root_forward"],
      B.Map F f v.toList 0 (affine (FourthRoot.DERIVE E B.L v))) ∧
    B.Map F "fourth_root_forward_x2" (v.toList ++ u.toList) 0 (affine (FourthRoot.DERIVE E B.L v)) ∧
    B.Map F "fourth_root_forward_x2" (v.toList ++ u.toList) 1 (affine (FourthRoot.DERIVE E B.L u)) ∧
    B.Affine (B.run F "fourth_root_inverse_in_power_affine" v.toList) 0 (FourthRoot.ALMOST E (halves B.L v)) := sorry

/-- The simplified SWU map, twice and once, on all bytes; on expanded bytes these are hash_to_curve and encode_to_curve of
RFC 9380's suites for P-384. -/
theorem rfc9380_384 : On384 fun B F =>
    let Z := Rfc9380.P384.Z
    let sqrt := sqrt_ts_ct Z
    (∀ bytes : Vector Byte (2 * 72),
      let u0 := GF.ofNat _ (OS2IP (bytes.toList.take 72))
      let u1 := GF.ofNat _ (OS2IP (bytes.toList.drop 72))
      let P := sswuTwice E384 sqrt Z u0 u1
      B.Map F "sswu_hash" bytes.toList 0 P ∧ B.Map F "sswu_hash_serial" bytes.toList 0 P ∧
      B.Affine (B.run F "sswu_hash_forward_affine" bytes.toList) 0 P ∧
      B.Affine (B.run F "sswu_hash_inverse_in_power_affine" bytes.toList) 0 (sswuTwiceAlmost E384 sqrt Z u0 u1) ∧
      ∀ DST msg, P384_XMD_SHA384_SSWU_RO.expand_message msg DST (2 * 72) = some bytes →
        P384_XMD_SHA384_SSWU_RO.encode DST msg = some P) ∧
    ∀ bytes : Vector Byte 72,
      let P := sswu E384 sqrt Z (.ofNat _ (OS2IP bytes.toList))
      B.Map F "sswu_encode" bytes.toList 0 P ∧ B.Affine (B.run F "sswu_encode_inverse_in_power_affine" bytes.toList) 0 P ∧
      ∀ DST msg, P384_XMD_SHA384_SSWU_NU.expand_message msg DST 72 = some bytes →
        P384_XMD_SHA384_SSWU_NU.encode DST msg = some P := sorry

/-- The simplified SWU map, twice and once, on all bytes; on expanded bytes these are hash_to_curve and encode_to_curve of
RFC 9380's suites for P-521. -/
theorem rfc9380_521 : On521 fun B F =>
    let Z := Rfc9380.P521.Z
    let sqrt := sqrt_ts_ct Z
    (∀ bytes : Vector Byte (2 * 98),
      let u0 := GF.ofNat _ (OS2IP (bytes.toList.take 98))
      let u1 := GF.ofNat _ (OS2IP (bytes.toList.drop 98))
      let P := sswuTwice E521 sqrt Z u0 u1
      B.Map F "sswu_hash" bytes.toList 0 P ∧ B.Map F "sswu_hash_serial" bytes.toList 0 P ∧
      B.Affine (B.run F "sswu_hash_forward_affine" bytes.toList) 0 P ∧
      B.Affine (B.run F "sswu_hash_inverse_in_power_affine" bytes.toList) 0 (sswuTwiceAlmost E521 sqrt Z u0 u1) ∧
      ∀ DST msg, P521_XMD_SHA512_SSWU_RO.expand_message msg DST (2 * 98) = some bytes →
        P521_XMD_SHA512_SSWU_RO.encode DST msg = some P) ∧
    ∀ bytes : Vector Byte 98,
      let P := sswu E521 sqrt Z (.ofNat _ (OS2IP bytes.toList))
      B.Map F "sswu_encode" bytes.toList 0 P ∧ B.Affine (B.run F "sswu_encode_inverse_in_power_affine" bytes.toList) 0 P ∧
      ∀ DST msg, P521_XMD_SHA512_SSWU_NU.expand_message msg DST 98 = some bytes →
        P521_XMD_SHA512_SSWU_NU.encode DST msg = some P := sorry

/-- The total branch, once and twice, and the map with two symbols. -/
theorem others : OnAll fun {p} _ E B F => ∀ (t : Vector Byte B.L) (v : Vector Byte (2 * B.L)),
    let h := halves (p := p) B.L v
    B.Map F "total_branch" t.toList 0 (affine (TOTAL E (half t.toList))) ∧
    B.Map F "total_twice" v.toList 0 (totalTwice E h.1 h.2) ∧ B.Map F "total_twice_serial" v.toList 0 (totalTwice E h.1 h.2) ∧
    B.Map F "two_symbols" v.toList 0 (twoSymbols E h.1 h.2) ∧ E.OnCurve (twoSymbols E h.1 h.2) := sorry

/-- SwiftEC through an isogeny, for some valid constants, with the top bit of the input as the sign. -/
theorem swiftec : ∃ c : Swift P521.p, c.Valid E521 ∧ On521 fun B F => ∀ v : Vector Byte (2 * B.L),
    let P := Baseline.swiftec c (halves B.L v).1 (halves B.L v).2 (v.toList.headD 0).msb
    B.Map F "swiftec" v.toList 0 P ∧ E521.OnCurve P := sorry

/-- The sum by one sixth root, and its form with the inversion inside the power. -/
theorem sixth_root : On384 fun B F => ∀ v : Vector Byte (2 * B.L),
    B.Map F "sixth_root" v.toList 0 (affine (SixthRoot.MAP E384 (halves B.L v))) ∧
    B.Affine (B.run F "sixth_root_inverse_in_power_affine" v.toList) 0 (SixthRoot.ALMOST E384 (halves B.L v)) := sorry

/-- The powers that both curves have. -/
theorem powers : OnAll fun {p} _ _ B F =>
    ∀ e ∈ [("p1d4", (p + 1) / 4), ("m3d4", (p - 3) / 4), ("p1d8", (p + 1) / 8), ("m7d8", (p - 7) / 8)], ∀ x, B.mag 8 (B.at x 0) →
      B.Is 1 (B.at (B.own F ("pow_" ++ e.1) x) 0) (B.fe p (B.at x 0) ^ e.2) ∧
      (B.mag 8 (B.at x 1) → ∀ i < 2, B.Is 1 (B.at (B.own F ("pow2_" ++ e.1) x) i) (B.fe p (B.at x i) ^ e.2)) := sorry

/-- The operations counted in a run (results/counts.txt) are those of the portable text. -/
theorem counts : (∀ e ∈ counts384, B384.cost e.1 = e.2) ∧ (∀ e ∈ counts521, B521.cost e.1 = e.2) := sorry

/-- The counts that the text quotes. -/
theorem quoted_counts : ∀ B ∈ [B384, B521], ∀ e ∈ [("derive_b_projective", 4, 5, 3), ("fourth_root_written_projective", 33, 10, 8),
    ("fourth_root_shared_projective", 31, 9, 6), ("fourth_root_forward_projective", 34, 10, 6)],
    ((B.cost e.1).M, (B.cost e.1).S, (B.cost e.1).C) = e.2 := sorry

/-- The tables hold no choice by data. The reader refuses branches on data and indices from data in these texts. -/
theorem no_branch : ∀ B ∈ [B384, B521, B384Lanes, B521Lanes], ∀ f, some f ∈ B.code → ∀ s ∈ f.body, straight s := sorry

/-- The portable C of field/portable.c and of runs.c, with the model of symbol.c, keeps all contracts, and the text of symbol.c,
as preprocessed for AArch64, returns what the model does. -/
theorem portable_linked : (∀ F, Portable384 F → Linked B384 F P384.p ∧ Returned B384 F) ∧
    (∀ F, Portable521 F → Linked B521 F P521.p ∧ Returned B521 F) := sorry

/-- The entries take and give the numbers of words that the claims above speak of. -/
theorem lengths : ∀ B ∈ [B384, B521, B384Lanes, B521Lanes],
    let wide := if B.L = 48 then 72 else 98
    ∀ g ∈ [(2 * B.L, ["derive_a", "derive_a_serial", "derive_b", "derive_c", "derive_ac", "derive_c_gcd", "derive_d",
        "fourth_root_written", "fourth_root_shared", "fourth_root_forward", "fourth_root_inverse_in_power", "total_twice",
        "total_twice_serial", "two_symbols", "sixth_root", "sixth_root_inverse_in_power", "swiftec"], 1),
      (B.L, ["total_branch"], 1), (4 * B.L, ["derive_b_x2", "fourth_root_forward_x2"], 2),
      (wide, ["sswu_encode", "sswu_encode_inverse_in_power"], 1),
      (2 * wide, ["sswu_hash", "sswu_hash_serial", "sswu_hash_forward", "sswu_hash_inverse_in_power"], 1)],
    ∀ f ∈ g.2.1, ∀ s ∈ [("_projective", 3 * B.n), ("_affine", 2 * B.L), ("_x_only", 2 * B.n)],
      ∀ l ∈ B.lengths (f ++ s.1), l = (g.1, g.2.2 * s.2) := sorry

/-- No run of squarings has a length that depends on the input; for the portable text this is part of `counts`. -/
theorem public_counts : (∀ e ∈ counts384, (B384Lanes.cost e.1).secret = 0) ∧ (∀ e ∈ counts521, (B521Lanes.cost e.1).secret = 0) := sorry

/-- The hypotheses of these claims can be met. -/
theorem linked : (∀ B ∈ [B384, B384Lanes], ∃ F, Linked B F P384.p) ∧ (∀ B ∈ [B521, B521Lanes], ∃ F, Linked B F P521.p) ∧
    (∃ F, Portable384 F) ∧ ∃ F, Portable521 F := sorry

/-- The routines that the maps leave open are those that have a contract, and the runs leave open three field routines. The
portable functions read and write as many words as their calls pass and take. -/
theorem open_routines : (∀ B ∈ [B384, B521, B384Lanes, B521Lanes], B.Leaves B.bound) ∧
    R384.Leaves (inRuns384.map (R384.libName ·.1)) ∧ R521.Leaves (inRuns521.map (R521.libName ·.1)) ∧
    Fit B384 R384 Field.code portable384 inRuns384 ∧ Fit B521 R521 Field.code portable521 inRuns521 := sorry

/-- Every entry that is counted exists in both texts for its curve. -/
theorem entries : (∀ B ∈ [B384, B384Lanes], ∀ e ∈ counts384, (B.lengths e.1).isSome) ∧
    (∀ B ∈ [B521, B521Lanes], ∀ e ∈ counts521, (B.lengths e.1).isSome) ∧ counts384.length = 41 ∧ counts521.length = 40 := sorry

end HashToGroup.Claim.Code
