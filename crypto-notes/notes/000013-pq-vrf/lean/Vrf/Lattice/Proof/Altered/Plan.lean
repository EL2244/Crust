import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Lattice.Proof.Correct.Closed
import Vrf.Lattice.Proof.Unpred.Plan
/-! # Theorem 5, step by step: definitions and statements

As in proofs.md, section 7, a bounded end is fine if c has a coefficient that 4 does not divide and no mask passes the width of its Cut.
The points of the ends that passed the guard and have no body are set too. With masks no larger than that width, such
an end answers no body. -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Core Quantum Streams Claims
open scoped ENNReal

/-! ## Bodies and states -/
/-- No mask passes the W of its Cut. -/
def TameFor (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) : Prop := ∀ d i k, |m d i k| ≤ M.width d
variable {P : Params}
def Tame (y : State P) : Prop := TameFor P.L1 y.2.2.1 ∧ TameFor P.L2 y.2.2.2
def Fine (y : State P) : Prop := Bounded y ∧ Tame y ∧ ∃ j, ¬ 4 ∣ y.1 j
/-- The binding cells of a body. -/
def cells (K : Head P) (K7 : Binding P) (b : Bytes) : Bytes :=
  let r := (decode P.tables K b).1; bindCells K7 r.1 (fan K (low r.1) r.2.2)
/-- Two bodies with different c have the same binding cells. -/
def Loose (K : Head P) (K7 : Binding P) : Prop := ∃ b b' : Bytes, b.length = P.body ∧ b'.length = P.body ∧
  (decode P.tables K b).1.1 ≠ (decode P.tables K b').1.1 ∧ cells K K7 b = cells K K7 b'
/-- A body that ends at 0 has the binding cells of the state, and is not its encoding. -/
def Clash (K : Head P) (K7 : Binding P) (y : State P) : Prop := ∃ b : Bytes, b.length = P.body ∧ (decode P.tables K b).2 = 0 ∧
  cells K K7 b = bindCells K7 y.1 (y.expand K) ∧ y.encode K ≠ some b
/-- Each body that ends at 0 is the encoding of a tame state. -/
def Mirror : Prop := ∀ (P : Params) (K : Head P) (b : Bytes), P.Sized → b.length = P.body → (decode P.tables K b).2 = 0 →
  ∃ y : State P, Bounded y ∧ Tame y ∧ y.encode K = some b
/-- A tame state that agrees in every layer with a state that has its hints has the same encoding. -/
def SameBody : Prop := ∀ (P : Params) (K : Head P) (y y' : State P), P.Sized → 2 ≤ P.L1.logB → 2 ≤ P.L2.logB → Tame y → y'.Hints K →
  y.1 = y'.1 → y.2.1 = y'.2.1 → y.middle K = y'.middle K → y.stretch K = y'.stretch K → y.encode K = y'.encode K

/-! ## The uniform key -/
/-- **Layers 1 and 2.** t and A are uniform. Under some masks with hints, the input z' gives the result that z gives under m. -/
def MaskedGiven : Prop := ∀ (M : Masked) (n n' s : ℕ) (c : R) (z z' : Vec n') (m : Blocks (M.ℓ + 1) n),
  M.logB * M.ℓ ≤ M.logq → M.logB < M.logq → 0 < M.step → s + 2 ≤ M.logq → (∃ u, ¬ 4 ∣ c u) → Math.Cosets.Nonzero (2 ^ s) (z' - z) →
  mean (Unpred.anyMat M.q M.ℓ n n') (fun A => mean (uniformT M.q M.ℓ n) fun t => let K : Layer M.ℓ n n' := ⟨t, A⟩
    ind (∃ m', M.Hints m' (K.phase c z') ∧ Coding.result M m' (K.phase c z') = Coding.result M m (K.phase c z))) ≤
    (((M.q / M.B + 64 * M.step) ⌈/⌉ 2 ^ (s + 2) : ℕ) / (2 ^ (M.logq - (s + 2)) : ℕ)) ^ (256 * n * M.ℓ)
variable (P) [NeZero P.q]
/-- The key after step 6. -/
def keys : PMF (Head P × Binding P) := do
  let K ← (sharedLaw P).bind (uniformHead P); let A ← bindingLaw P; let t ← uniformT P.q 1 P.bind; pure (K, ⟨t, A⟩)
def KeyBound (e : ℕ) : Prop := mean (keys P) (fun k => ind (Loose k.1 k.2)) ≤ 2⁻¹ ^ e ∧
  ∀ y, Fine y → mean (keys P) (fun k => ind (Clash k.1 k.2 y)) ≤ 2⁻¹ ^ e
omit [NeZero P.q] in
/-- A bounded end is fine but for a chance 2^-e. -/
def Wild (e : ℕ) : Prop := mean (ends P) (fun o => ind (∃ y, o = some y ∧ Bounded y ∧ ¬ Fine y)) ≤ 2⁻¹ ^ e
/-- The chance that the key is loose, and n times the chance that one attempt's end clashes. -/
def spoilt (n : ℕ) : ℝ≥0∞ := mean (keys P) fun k =>
  ind (Loose k.1 k.2) + n * mean (ends P) fun o => ind (∃ y, o = some y ∧ Bounded y ∧ Clash k.1 k.2 y)

/-! ## The games -/
omit [NeZero P.q] in
/-- The tester says yes if the attacker mauls. -/
def Tests : Prop := ∀ (P : Params) rule (A : Player P (Fin 1 × Input × Bytes)),
  (user P rule).chance (rom P) (Scheme.mauls _) A ≤ (user P rule).real (rom P) ((Step6.tester P).run A)
/-- **The game after step 6.** One call of the verifier counts. -/
def After6 : Prop := ∀ (P : Params) [NeZero P.q], P.Sized → Step6.Honest P fun A q d h N =>
  Secrecy.uniformGame P ((Step6.tester P).run A.shadow) ≤ work q d (h + 1) / 2 ^ P.T + (spoilt P (4096 * N)).toReal
/-- The small terms fit under the honest calls that the search does not count. -/
def Absorbs : Prop := ∀ (P : Params) [NeZero P.q] (q d h N : ℕ), KeyBound P (P.T + 12) → Wild P (P.T + 12) →
  work q d (h + 1) / 2 ^ P.T + (spoilt P (4096 * N)).toReal ≤ work q d (h + 2 * N + 18) / 2 ^ P.T
def KeyBounds : Prop := KeyBound cat1 2000 ∧ KeyBound cat3 2000 ∧ KeyBound cat5 2000 ∧ KeyBound tight 2000
def Wilds : Prop := Sets fun P => Wild P (P.T + 12)
end Vrf.Lattice.Altered
