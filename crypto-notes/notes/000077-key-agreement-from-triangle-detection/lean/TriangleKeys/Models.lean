import TriangleKeys.Models.Circuits
import TriangleKeys.Models.Programs

/-!
# What the proofs need from a model of computation

Circuits, explicit circuits and programs all obey the seven rules below. The protocol and the reduction are built from these
rules once, for all models together.
-/

namespace TriangleKeys.HasExponent
open Filter Models

variable {m : Model} {X Y Z : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (Z n)] {a b c : ℝ}
  {N : ℕ → ℕ} {A : ∀ n, X n → Law (Y n)}

/-- Computing each bit of the output by a formula. -/
theorem of_formula {f : ∀ n, X n → Y n} {F : ℕ → (ℕ → F2) → ℕ → ℕ} (hX : Sized X a) (hY : Sized Y c) (le : c ≤ a)
    (hF : Formula (a - c) F) (spec : ∀ n x k, F n (bit x) k = (bit (f n x) k).val) :
    HasExponent m a fun n x => .pure (f n x) := by
  cases m
  exacts [Circuits.of_formula hX hY le hF spec, Programs.of_formula hX hY le hF spec]

/-- Tossing coins. -/
theorem coins (hN : Param N a) : HasExponent m a fun n (_ : Unit) => unif (Str (N n)) := by
  cases m
  exacts [Circuits.coins hN, Programs.coins hN]

/-- Running one algorithm on the result of another. -/
theorem bind {B : ∀ n, Y n → Law (Z n)} (hX : Sized X a) (hY : Sized Y a) (hZ : Sized Z a) (hA : HasExponent m a A)
    (hB : HasExponent m a B) : HasExponent m a fun n x => (A n x).bind (B n) := by
  cases m
  exacts [Circuits.bind hZ hA hB, Programs.bind hX hY hZ hA hB]

/-- Keeping the input beside the result. -/
theorem keep (hX : Sized X a) (hY : Sized Y a) (h : HasExponent m a A) :
    HasExponent m a fun n x => (A n x).map fun y => (x, y) := by
  cases m
  exacts [Circuits.keep hX hY h, Programs.keep hX hY h]

/-- Running an algorithm on many inputs, with independent coins. -/
theorem batch (hX : Sized X b) (hY : Sized Y b) (hN : Param N c) (h : HasExponent m b A) :
    HasExponent m (c + b) fun n (x : Fin (N n) → X n) => Law.pi fun i => A n (x i) := by
  cases m
  exacts [Circuits.batch hX hY hN h, Programs.batch hX hY hN h]

/-- A loop of `Õ(1)` rounds. -/
theorem iterate {f : ∀ n, X n → X n} (hX : Sized X a) (hN : Param N 0) (h : HasExponent m a fun n x => .pure (f n x)) :
    HasExponent m a fun n x => .pure ((f n)^[N n] x) := by
  cases m
  exacts [Circuits.iterate hX hN h, Programs.iterate hX hN h]

/-- Calling an algorithm at another size. -/
theorem resize (hX : Sized X b) (hY : Sized Y b) (hN : Param N a) (grows : Tendsto N atTop atTop) (h : HasExponent m b A) :
    HasExponent m (a * b) fun n => A (N n) := by
  cases m
  exacts [Circuits.resize hY hN grows h, Programs.resize hX hY hN grows h]

end TriangleKeys.HasExponent
