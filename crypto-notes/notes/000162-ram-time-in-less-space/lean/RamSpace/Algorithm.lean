import RamSpace.Background.Procedures
import RamSpace.Polynomials

/-!
# Section 5: the algorithm (Figure 3)

There are `a` epochs of `a` blocks of `a` steps. All procedures share two registers `R = (A, B)`, and must work whatever
these hold. Only `Add` is called recursively; the others are written out in its text.

The paper uses a binary field, in which adding a history twice removes it. We allow any finite field, so that a prime field can
be used, and `Add` takes the scalar `σ` by which the history is to be multiplied. Two further differences only shorten the text:
`Cell` goes forward through the past, and `Evaluate` adds its value to `B` one guess at a time and not one coordinate at a time.
-/

noncomputable section

namespace RamSpace

open Proc

variable (F : Type) [Field F] [DecidableEq F] [Numbered F] [Counted F] {w : ℕ} (M : Machine w) (a : ℕ)

/-- A procedure on two registers of `a²` words, in which `call (e, j, σ)` calls `Add`. -/
abbrev Routine (w : ℕ) : Type → Type 1 := Proc (Register F (a * a) w × Register F (a * a) w) (ℕ × ℕ × F)

variable {F} in
/-- A vector of zeros and ones as a word. -/
def wordOf (z : Fin w → F) : Word w := .ofFnLE fun ℓ => z ℓ ≠ 0

/-- The state after step `i`: add the history of its epoch to `B`, see what changed, and take the history out again. -/
def State (i : ℕ) : Routine F a w (Word w) :=
  if i = 0 then ret M.start else
    let e := (i - 1) / (a * a)
    let k := (i - 1) % (a * a)
    let! z ← .read (fun R => entry R.2 k);
    call (e, a, 1) ;;
    let! s ← .read (fun R => wordOf (entry R.2 k - z));
    call (e, a, -1) ;;
    ret s

/-- What the cell `α` held when epoch `e` began: replay the past in search of the last write to it. -/
def Cell (e : ℕ) (α : Word w) : Routine F a w (Word w) :=
  fold (e * (a * a)) (M.init α) fun i v =>
    let! s ← State F M a (i + 1);
    ret (if α = M.waddr s then M.wdata s else v)

/-- The weight of a guess at `A`, for the block after the first `j` of epoch `e`. Each test pauses for replays. -/
def Weight (e j : ℕ) (g : Guess a w) : Routine F a w F :=
  let! s ← State F M a (e * (a * a));
  let! C₀ ← .read (fun R => startTest (j * a) R.1 s (entry g 0));
  fold a C₀ fun i W =>
    let α := M.raddr (guessState M g i)
    let! old ← Cell F M a e α;
    .read fun R => W * readTest M (j * a) R.1 g old α (entry g (i + 1)) i

/-- Add `σ • P(A)` to `B`, where `P` is the map of that block. -/
def Evaluate (e j : ℕ) (σ : F) : Routine F a w Unit :=
  update (fun R => (R.1, R.2 + σ • firstWords (j * a) R.1)) ;;
  forEach fun g : Guess a w =>
    let! W ← Weight F M a e j g;
    update fun R => (R.1, R.2 + σ • W • blockOf M (j * a) g)

/-- A call of `Add` in which the registers exchange roles. -/
def AddToFirst (e j : ℕ) (σ : F) : Routine F a w Unit :=
  update (fun R => (R.2, R.1)) ;; call (e, j, σ) ;; update fun R => (R.2, R.1)

/-- The procedure of Cook and Mertz: add to `B` the history of the first `j` blocks of epoch `e`, times `σ`. -/
def Add (e j : ℕ) (σ : F) : Routine F a w Unit :=
  if j = 0 then ret () else
    forEach fun c : F => if c = 0 then ret () else
      update (fun R => (c • R.1, R.2)) ;;
      AddToFirst F a e (j - 1) 1 ;;
      Evaluate F M a e (j - 1) (-σ) ;;
      AddToFirst F a e (j - 1) (-1) ;;
      update fun R => (c⁻¹ • R.1, R.2)

end RamSpace
