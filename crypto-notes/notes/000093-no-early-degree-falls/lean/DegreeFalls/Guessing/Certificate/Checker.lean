import DegreeFalls.Guessing.Case
import DegreeFalls.Guessing.Certificate.Digits
import DegreeFalls.Guessing.Event

/-!
# The finite computation behind Theorem 9.2

The paper's program runs the recursion (10.1) afresh for each of some ten thousand cases. That is too slow for Lean's
kernel, but a few runs can serve them all. One run tabulates all bidegrees at once. Its numbers of marks grow with the
degree, as those of an affordable attack do, and a case with more marks simply discards the excess variables.

This file has only the program, in exact arithmetic. `Runs.lean` and `Strips.lean` prove what it establishes.
-/

namespace DegreeFalls.MinRank
noncomputable section
open Digits

/-! ## Running the recursion

For fixed `j` and `u`, the numbers `μⱼ(c, i, u)`, capped at `qⱼ`, form a table with a row for each `i` and a column for
each `c ≤ d`. A blank digit stands before each row. The two inner loops are written with recursors and without notation,
which halves the kernel's time. -/

namespace Run

/-- Where the entry for `i` and `c` is stored. -/
def place (d i c : ℕ) : ℕ := i * (d + 2) + (c + 1)

/-- The table of ones, with the rows `0, …, b`. -/
def ones (d b : ℕ) : ℕ := Nat.ofDigits 4096 ((List.range ((b + 1) * (d + 2))).map fun z => min (z % (d + 2)) 1)

/-- The part of that table up to the row `i`. -/
def onesUpTo (d b i : ℕ) : ℕ := ones d b % 4096 ^ ((i + 1) * (d + 2))

/-- The second line of (10.1), for all entries at once. For `h = 1, 2, …, n` in turn, the entries picked by `rising`
gain `1` for as long as they stay within the entry one row down and `h` columns back, which is found in `below`. The
table `ceiling`, whose entries are `2047`, serves for the comparison. -/
def rise (ceiling n : ℕ) : (table below rising : ℕ) → ℕ :=
  n.rec (fun table _ _ => table) fun _ nextRound table below rising =>
    let still := rising.land (((below.add ceiling).sub table).div 2048)
    (still.beq 0).rec (nextRound (table.add still) (below.mul 4096) still) table

/-- How many rows have begun to grow at `u` variables, if the rows `1, 2, …` begin at the numbers in `starts`. -/
def begun (starts : List ℕ) (u : ℕ) : ℕ := starts.rec 0 fun start _ later => (start.ble u).rec 0 later.succ

/-- The table for `u + 1` variables `y`, from that for `u`. -/
def step (d b : ℕ) (starts : List ℕ) (table u : ℕ) : ℕ :=
  rise (2047 * ones d b) d table (table * 4096 ^ (d + 3)) (onesUpTo d b (begun starts u))

/-- From the table for `u` variables, confirms that the rows after the `i`-th reach the cap at the listed numbers. -/
def checkRows (d b cap : ℕ) (starts : List ℕ) : (i u table : ℕ) → (ends : List ℕ) → Bool
  | _, _, _, [] => true
  | i, u, table, u' :: later =>
    let table := (List.range' u (u' - u)).foldl (step d b starts) table
    u ≤ u' && cap ≤ digit table (place d (i + 1) d) && checkRows d b cap starts (i + 1) u' table later

/-- Confirms the claims for the blocks after the `j`-th. A row begins when it is complete in the block before. -/
def checkBlocks (d q b : ℕ) : (j : ℕ) → (starts : List ℕ) → (claims : List (List ℕ)) → Bool
  | _, _, [] => true
  | j, starts, ends :: later =>
    let cap := q + Nat.log 2 (j + 1)
    cap < 2048 && checkRows d b cap (starts.take ends.length) 0 0 (cap * onesUpTo d b 0) ends &&
      checkBlocks d q b (j + 1) ends later

end Run

/-- The outcome of one run of the recursion. -/
structure Run where
  (d q : ℕ)
  /-- The numbers `n₁ ≤ n₂ ≤ …` of marked variables. -/
  marks : List ℕ
  /-- For `a, b = 1, 2, …`, a number `n` with `μₐ(d, b, n) ≥ qₐ`. -/
  enough : List (List ℕ)

/-- Repeats the run. -/
def Run.check (run : Run) : Bool :=
  0 < run.q && run.marks.SortedLE && Run.checkBlocks run.d run.q run.marks.length 0 run.marks run.enough

/-! ## Looking up a case -/

/-- The run gives the condition (10.2) for more than `M` forms and fewer than `dimension`, and `s` of them are spare,
where `weight ≤ 2ˢ`. -/
def Run.serves (run : Run) (M dimension weight m m' n n' k a l b : ℕ) : Bool :=
  let forms := min (m / run.d + 1 - a) (m' / run.d + 1 - k) * run.q
  weight ≤ 2 ^ (forms - M) && M < forms && forms < dimension &&
    (run.enough.getD (a - 1) [])[b - 1]?.any fun u => u ≤ n && u ≤ n' + run.marks.getD (b - l) 0

/-- One of the runs has enough spare forms for the union bound over all guesses of the case, and `t` more. -/
def Case.isServed (M K r t : ℕ) (runs : List Run) : Case → Bool
  | c@⟨w, x, y, k, a, l, b⟩ => runs.any fun run =>
    run.serves M (K * r) (c.weight K r * 2 ^ t) (K - w) (unmarked K w x k) (r - w) (unmarked r w y l) k a l b

/-! ## The list of cases -/

/-- What the attacker can afford, and how we divide the possible guesses into cases. -/
structure Plan where
  /-- For `a, b = 0, 1, …`, the number of guessed variables from which on the bidegree `(a, b)` is too expensive. -/
  limits : List (List ℕ)
  /-- For `a, b = 1, 2, …`, the ranges into which we divide the number of guessed variables `x`. Each *strip* is given
  by its last number and by the `k` of the corner `[k, a] × [l, b]` that we use for it. After the listed strips, `k` is
  `0`. -/
  strips : List (List (List (ℕ × ℕ)))

namespace Plan
variable (plan : Plan)

/-- The bidegree `(a, b)` is affordable only if fewer variables than this are guessed. -/
def limit (a b : ℕ) : ℕ := (plan.limits.getD a []).getD b 0

/-- The least `b` for which `(a, b)` is too expensive after `w` variables are guessed. -/
def height (w a : ℕ) : ℕ := (plan.limits.getD a []).findIdx (·.ble w)

/-- The least `a` for which `(a, b)` is too expensive after `w` variables are guessed. -/
def width (w b : ℕ) : ℕ := plan.limits.findIdx fun column => (column.getD b 0).ble w

/-- The bidegrees just beyond the limits are too expensive. -/
def HasValidLimits (K r θ : ℕ) : Prop := ∀ w < θ, ∀ a ≤ plan.width w 0, (a, plan.height w a) ∉ cheap K r θ w

/-- The rectangles `[k, a] × [l, b]` for all `l`, when `x₀` to `x₁` variables `x` are guessed. Such a rectangle is
needed only while `(k, l - 1)` is affordable, which bounds the number of guessed variables `y`. -/
def columnCases (w x₀ x₁ k a b : ℕ) : List Case :=
  (List.range (min (plan.height x₀ k) b + 1)).map fun l => ⟨w, x₁, plan.limit k (l - 1) - 1 - x₀, k, a, l, b⟩

/-- The cases that make `(a, b)` good in one strip: the corner, the columns to its left and the rows beneath it. -/
def stripCases (a b x₀ x₁ k : ℕ) : List Case :=
  let w := plan.limit a b - 1
  plan.columnCases w x₀ x₁ k a b ++
    (List.range' 1 (k - 1)).flatMap (fun i => plan.columnCases w x₀ x₁ i i b) ++
    (List.range' 1 (min (plan.height x₀ k - 1) b)).map fun j =>
      ⟨w, x₁, plan.limit k j - 1 - x₀, min (plan.width x₀ j) a, a, j, j⟩

/-- The cases of consecutive strips, of which the first begins at `x₀`. -/
def casesFrom (θ a b : ℕ) : (x₀ : ℕ) → (strips : List (ℕ × ℕ)) → List Case
  | x₀, [] => plan.stripCases a b x₀ (θ - 1) 0
  | x₀, (x₁, k) :: later => plan.stripCases a b x₀ x₁ (min k a) ++ casesFrom θ a b (x₁ + 1) later

/-- The cases for one bidegree. -/
def casesAt (θ a b : ℕ) : List Case := plan.casesFrom θ a b 0 ((plan.strips.getD (a - 1) []).getD (b - 1) [])

/-- The cases for the degree `a` and all affordable `b ≥ 1`. -/
def casesFor (θ a : ℕ) : List Case := (List.range' 1 ((plan.limits.getD a []).length - 1)).flatMap (plan.casesAt θ a)

/-- All cases. -/
def cases (θ : ℕ) : List Case := (List.range' 1 (plan.limits.length - 1)).flatMap (plan.casesFor θ)

end Plan

end
end DegreeFalls.MinRank
