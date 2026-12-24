import PlantedXor.Factoring.Basic
import PlantedXor.Factoring.Grid
import PlantedXor.Factoring.Layout
import PlantedXor.Masking.InOrder

/-!
# Assembling a larger matrix from factored blocks (Lemma 12.1)

The cross terms in a block come from pairs of points that are farther apart. So we factor the blocks in order of
decreasing distance, and subtract from each block the cross terms that it is going to receive.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

set_option synthInstance.maxSize 2048

namespace Factoring
universe v
variable {β : Type v} {e : β → Tree} {A B X Z U V : β → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)]
  [∀ a, Fintype (B a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, Coded (U a)]
  [∀ a, Fintype (U a)] [∀ a, Coded (V a)] [∀ a, Fintype (V a)] {b Λ : ℕ} {n : β → ℕ}

@[ptime] theorem ptime_layout [∀ a, DecidableEq (U a)] [∀ a, DecidableEq (V a)] {src : ∀ a, Z a → U a} {dst : ∀ a, Z a → V a}
    {F : ∀ a, Z a → Matrix (A a) (B a) F2} (hU : Listed e U) (hV : Listed e V) (hA : Listed e A) (hB : Listed e B)
    (hsrc : PTime e src) (hdst : PTime e dst) (hF : PTime e F) : PTime e fun a => layout (src a) (dst a) (F a) := by
  have := hsrc.listed
  unfold layout
  polytime

@[ptime] theorem ptime_block {N : ∀ a, Matrix (U a × A a) (V a × B a) F2} {x : ∀ a, U a} {y : ∀ a, V a} (hA : Listed e A)
    (hB : Listed e B) (hN : PTime e N) (hx : PTime e x) (hy : PTime e y) : PTime e fun a => block (N a) (x a) (y a) := by
  unfold block
  polytime

theorem listed_positions (hn : PTime e n) (b k : ℕ) : Listed e fun a => Position b (n a) k :=
  .prod (listed_grid (by ptime)) (by ptime)

@[ptime] theorem ptime_assemble {w : ∀ a, Line b (n a) → Word (A a) (B a) (X a) Λ} (hn : PTime e n) (hA : Listed e A)
    (hB : Listed e B) (hX : Listed e X) (hw : PTime e w) : PTime e fun a => assemble (w a) := by
  have points := listed_grid (b := b) hn
  have positions := listed_positions hn b (Λ + 2)
  have lines := hw.listed
  unfold assemble position
  polytime

@[ptime] theorem ptime_crossTerms [∀ a, DecidableEq (X a)] {w : ∀ a, Line b (n a) → Word (A a) (B a) (X a) Λ}
    {z : ∀ a, Line b (n a)} (hn : PTime e n) (hA : Listed e A) (hB : Listed e B) (hX : Listed e X) (hw : PTime e w)
    (hz : PTime e z) : PTime e fun a => crossTerms (w a) (z a) := by
  have lines := hw.listed
  have longer : PTime e fun a (y : Line b (n a)) => if sqDist (z a) < sqDist y then w a y else 0 := by polytime
  exact ptime_block hA hB (ptime_product ((listed_grid hn).prod hB) (ptime_assemble hn hA hB hX longer)) hz.fst hz.snd

@[ptime] theorem ptime_assemblePublic {w : ∀ a, Line b (n a) → Word (A a) (B a) (U a × V a) Λ} (hn : PTime e n)
    (hA : Listed e A) (hB : Listed e B) (hU : Listed e U) (hV : Listed e V) (hw : PTime e w) :
    PTime e fun a => assemblePublic (w a) := by
  have points := listed_grid (b := b) hn
  have positions := listed_positions hn b (Λ + 2)
  have assembled := ptime_assemble hn hA hB (hU.prod hV) hw
  unfold assemblePublic
  polytime

@[ptime] theorem ptime_assembleSecrets {S : ∀ a, Line b (n a) → Fin Λ → Matrix (U a) (U a) F2} {i : β → Fin Λ}
    (hn : PTime e n) (hU : Listed e U) (hS : PTime e S) (hi : PTime e i) : PTime e fun a => assembleSecrets (S a) (i a) := by
  have positions := listed_positions hn b (Λ + 2)
  have lines := hS.listed
  unfold assembleSecrets position
  polytime

end Factoring

open Factoring

variable {D : ℕ} {α : Type} [Setting D α] {A B R I : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)]
  [∀ a, Fintype (B a)] [∀ a, Coded (R a)] [∀ a, Fintype (R a)] [∀ a, DecidableEq (R a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] {Λ : ℕ}

/-- The `q ^ (2 * b)` products share `q ^ (b + 4)` positions. -/
theorem Sized.positions (b k : ℕ) : Sized (fun a : α => Position b (q a) k) (b + 4) := (waypoints b k).prod (sqDists b)

/-- All blocks are factored, each corrected for its cross terms. -/
theorem Factorization.blocks (h : Factorization A B R I Λ) (b : ℕ) (hA : Listed code A) (hB : Listed code B)
    (hR : Listed code R) (hI : Listed code I) :
    Masking fun a (_ : Unit) (M : Matrix (Grid b (q a) × A a) (Grid b (q a) × B a) F2)
      (w : Line b (q a) → Word (A a) (B a) (R a × I a) Λ) (Z : Line b (q a) → Fin Λ → Matrix (R a) (R a) F2) =>
      ∀ β, block M β.1 β.2 - crossTerms (fun z => withSecrets (w z) (Z z)) β = wordValue (w β) (Z β) := by
  have points := (Sized.grid (α := α) b).listed
  have words : PAdd code fun a => Word (A a) (B a) (R a × I a) Λ := by fast
  refine Masking.inOrder (J := fun a => Line b (q a)) h (fun a z => b * q a ^ 2 - (sqDist z).val)
    (fun a (M : Matrix (Grid b (q a) × A a) (Grid b (q a) × B a) F2) ω β =>
      block M β.1 β.2 - crossTerms (fun z => withSecrets (ω z).1 (ω z).2) β) (fun a M ω ω' β same => ?_) fun _ => (0, 0)
  refine congrArg (fun w => block M β.1 β.2 - block (product (assemble w)) β.1 β.2) (funext fun z => ?_)
  split_ifs with longer
  · have lt : (sqDist β).val < (sqDist z).val := longer
    dsimp only
    rw [same z (by have := (sqDist z).2; omega)]
  · rfl

/-- **Lemma 12.1.** The matrix can grow by `b` digits if the secrets grow by a position, which has `b + 4` digits. -/
theorem Factorization.larger (h : Factorization A B R I Λ) (b : ℕ) (hA : Listed code A := by fast)
    (hB : Listed code B := by fast) (hR : Listed code R := by fast) (hI : Listed code I := by fast) :
    Factorization (fun a => Grid b (q a) × A a) (fun a => Grid b (q a) × B a)
      (fun a => Position b (q a) (Λ + 2) × R a) I Λ := by
  have points := (Sized.grid (α := α) b).listed
  have positions := (Sized.positions (α := α) b (Λ + 2)).listed
  refine (h.blocks b hA hB hR hI).call (fun _ p => p) (fun _ _ M => M) (fun _ _ w => assemblePublic w)
    (fun _ _ _ _ Z i => assembleSecrets Z i) (.of_forall fun a _ M w Z eq => ?_)
  have same (β : Line b (q a)) : block M β.1 β.2 = block (wordValue (assemblePublic w) (assembleSecrets Z)) β.1 β.2 := by
    rw [wordValue_assemble, block_product, ← wordValue_eq, ← eq β, add_sub_cancel]
  exact Matrix.ext fun x y => congrFun (congrFun (same (x.1, y.1)) x.2) y.2

end PlantedXor
