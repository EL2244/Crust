import ConstantNoise.Failure.Candidates
import ConstantNoise.Failure.Profiles
import ConstantNoise.Failure.Rounding

/-!
# The numerical bound

This is the paper's sum Ω_a in a form that the kernel can evaluate. `Levels.lean` and `Classes.lean` prove that the
tables are upper bounds, `SixBlocks.lean` proves that the sum is, and `Numbers.lean` evaluates it.
-/

noncomputable section
namespace ConstantNoise.Failure

/-! ## Ranges of levels

The list `edges` holds the lowest level of each range, from the top down. The last range, which ends at 0, is not
listed. Scores are even, and h stands for the score 2 h. -/

/-- A score 2 h has a level of at least `l` from this h on, unless it wraps around. -/
def half (l : ℕ) : ℕ := (8 * l + 2) / 3

/-- The sum of `f h` for lo ≤ h < hi. -/
def sumBetween (lo hi : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range (hi - lo)).map fun i => f (lo + i)).sum

/-- A wrong symbol has a score 2 h with lo ≤ h < hi. -/
def wrongWeight (lo hi : ℕ) : ℕ := divUp (17 * sumBetween lo hi fun h => expUp (h ^ 2) 110592 4) 10000

/-- The score of a wrong symbol lies in range `j` or higher. Scores beyond ±6000 add 2^-110. -/
def wrongTail (edges : List ℕ) : (j : ℕ) → ℕ
  | 0 => wrongWeight (half (entry edges 0)) 3000 + 2 ^ 50
  | j + 1 => wrongWeight (half (entry edges (j + 1))) (half (entry edges j)) + wrongTail edges j

/-- The paper's q: a wrong symbol reaches the lowest level of range `j`. -/
def reach (edges : List ℕ) (j : ℕ) : ℕ := if entry edges j = 0 then one else wrongTail edges j

/-- The best α ≤ 0.02 for the score 2 h, in millionths, if the variance is 2 V. -/
def tilt (V h : ℕ) : ℕ := min 20000 ((5259 - 2 * h) * 1000000 / (2 * V))

/-- Chernoff's bound exp(-α (5259 - 2 h) + V α²) for α = a / 10^6. -/
def chernoff (V a h : ℕ) : ℕ := expUp (a * ((5259 - 2 * h) * 1000000 - V * a)) 1000000000000 4

/-- The true score lies in the range `j`. -/
def trueWeight (V : ℕ) (edges : List ℕ) : (j : ℕ) → ℕ
  | 0 => one
  | j + 1 =>
    let hi := half (entry edges j)
    if entry edges (j + 1) = 0 then chernoff V (tilt V hi) hi
    else divUp (181 * sumBetween (half (entry edges (j + 1))) hi (chernoff V (tilt V hi))) 100000

/-! ## Classes -/

/-- The product of the factors mean / (t + 1 - known) that are below 1, where `known` doubles each time. -/
def tuplesBound (mean t factors : ℕ) : (known : ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => one) (fun _ later known =>
    let room := Nat.mul one (Nat.sub t.succ known)
    bif Nat.ble room mean then one else divUp (Nat.mul mean (later (Nat.mul 2 known))) room) factors

theorem tuplesBound_succ (mean t factors known : ℕ) : tuplesBound mean t (factors + 1) known =
    bif Nat.ble (one * (t + 1 - known)) mean then one
    else divUp (mean * tuplesBound mean t factors (2 * known)) (one * (t + 1 - known)) := rfl

/-- Cantelli's bound mean / (mean + (t - mean)²). -/
def cantelliBound (mean t : ℕ) : ℕ :=
  bif Nat.ble (one * t) mean then one else divUp (one ^ 2 * mean) (Nat.add (one * mean) (Nat.pow (Nat.sub (one * t) mean) 2))

/-- The paper's φ: a region has `t` or more rivals. -/
def rivalsBound (q : ℕ) (R : Region) (t : ℕ) : ℕ := least (tuplesBound (R.size * q) t 6 1) (cantelliBound (R.size * q) t)

/-- The paper's φ*: the same, given that a certain wrong symbol reaches a higher level. -/
def starredBound (q : ℕ) (R : Region) (t : ℕ) : ℕ := rivalsBound q R t + divUp (R.size * tuplesBound (R.size * q) t 6 2) (2 ^ 30)

/-- A rank bound has a class of at least `c`. -/
def classTail (φ : Region → ℕ → ℕ) (kind : RankKind) : (c : ℕ) → ℕ
  | 0 => one
  | c + 1 => least one (φ kind.region (classEnd c) + (kind.limits.map fun limit => φ limit.1 limit.2).sum)

/-- The true score lies in range `j`, and the rank bound has a class of at least `c`. The product is not rounded. -/
def table (V : ℕ) (edges : List ℕ) (φ : ℕ → Region → ℕ → ℕ) (kind : RankKind) : Table := fun c =>
  (List.range (edges.length + 1)).map fun j => trueWeight V edges j * classTail (φ (reach edges j)) kind c

/-- As in `withNumber`, this lets the kernel see that it has computed a table before. -/
def withKind {β : Type} (next : RankKind → β) : RankKind → β
  | .deep => next .deep
  | .coset => next .coset
  | .global => next .global

theorem withKind_eq {β : Type} (next : RankKind → β) (kind : RankKind) : withKind next kind = next kind := by cases kind <;> rfl

/-! ## The sum for `extra + 3` remaining blocks -/

/-- How to group the levels into ranges, and which profiles to look for. Any choice gives an upper bound, provided that
the list of profiles is `complete`. -/
structure Certificate where
  edges : List ℕ
  profiles : Profiles
  edges_le : ∀ l ∈ edges, l ≤ 1023 := by decide +kernel

/-- The rank that counts for the block at position `i` among the remaining ones. -/
def kindAt (extra : ℕ) (i : Fin (extra + 3)) : RankKind := if i.val < extra then .global else lastKind extra

/-- Half the variance that we allow for the true score, when `m` blocks share the noise. -/
def halfVariance (m : ℕ) : ℕ := 111140 + 55 * m

namespace Certificate
variable (C : Certificate) (extra : ℕ)

/-- Every rejected tuple shows one of the profiles. -/
def complete : Bool :=
  covers (extra + 2) C.profiles fun cs => decide (Accepted (cs.take extra) (entry (cs.drop extra) 0) (entry (cs.drop extra) 1))

/-- The block at the position `star`, if any, has the high wrong symbol. -/
def tableAt (star : Option (Fin (extra + 3))) (i : Fin (extra + 3)) : Table :=
  table (halfVariance (extra + 3)) C.edges (if star = some i then starredBound else rivalsBound) (kindAt extra i)

/-- This hands `tableAt` to `next`, in a form that the kernel recognizes when it meets it again. -/
def withTable (star : Option (Fin (extra + 3))) (i : Fin (extra + 3)) (next : Table → List ℕ) : List ℕ :=
  withKind (fun kind => if star = some i then next (table (halfVariance (extra + 3)) C.edges starredBound kind)
    else next (table (halfVariance (extra + 3)) C.edges rivalsBound kind)) (kindAt extra i)

/-- The weight of showing a profile, by the range of the best block. -/
def weights (star : Option (Fin (extra + 3))) : List ℕ :=
  C.withTable extra star 0 fun first => withList (C.withTable extra star) (List.ofFn (Fin.succ (n := extra + 2))) fun others =>
    byFirstBlock first (sortedWeight (C.edges.length + 1) others) (repeatLast C.profiles)

theorem weights_eq (star : Option (Fin (extra + 3))) : C.weights extra star = byFirstBlock (C.tableAt extra star 0)
    (sortedWeight (C.edges.length + 1) (List.ofFn fun i : Fin (extra + 2) => C.tableAt extra star i.succ))
    (repeatLast C.profiles) := by
  have each (i next) : C.withTable extra star i next = next (C.tableAt extra star i) := by
    rw [withTable, withKind_eq, tableAt]
    split_ifs <;> rfl
  rw [weights, each, withList_eq _ each, List.map_ofFn, Function.comp_def]

/-- The paper's Ψ, summed over the lower levels, when the best remaining block is in the range `j`. -/
def atRange (j : ℕ) : ℕ :=
  let plain := one * entry (C.weights extra none) j
  if extra = 0 then plain
  else min plain (2 ^ 30 * reach C.edges j * (List.ofFn fun i => entry (C.weights extra (some i)) j).sum)

/-- The sum for one choice and order of the remaining blocks. Each block has brought two factors of `one`. -/
def total : ℕ := ((List.range (C.edges.length + 1)).map (C.atRange extra)).sum

/-- The paper's Ω. -/
def bound : ℕ := divUp (Nat.descFactorial 6 (extra + 3) * C.total extra) ((one ^ 2) ^ (extra + 3))

end Certificate
end ConstantNoise.Failure
