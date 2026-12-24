import SixRounds.Six.Chains

/-!
# The simulator for six rounds

The simulator keeps a table of the values that it has fixed. On a query it

1. writes a variable for every new value, and extends the table until no closure rule applies (`attempt`);
2. looks for cipher queries of the distinguisher that matter to this table, and starts again if it finds one (`search`);
3. sets aside, one by one, the new chains that can wait (`schedule`);
4. solves their equations in the reverse order, with one query each (`solve`).

It is a little simpler than the paper's Procedure 11.5. It makes its checks only when the table is closed, and it completes
all the chains that they have found at the start of the next attempt, so the rule (Xor) is absorbed into the checks of the
second kind. And it begins to solve the equations from a random assignment of all the variables, which it corrects one
equation at a time.

The table has at most `M` entries, and the entry at the place `i` may introduce the `i`-th variable. The simulator never
aborts: if the table is full, it adds nothing.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

/-! ## Tables with variables -/

/-- A word plus a sum of variables. -/
abbrev Formal (W : Type) (M : ℕ) : Type := W × (Fin M → F2)

/-- A list of points with their outputs. -/
abbrev Table (K V : Type) : Type := List (Point K V × V)

/-- The equation that the cipher takes one side to the other. -/
abbrev Equation (K V : Type) : Type := Side K V × Side K V

variable {K W V V' : Type} [AddCommGroup W] [Module F2 W] {M : ℕ}

namespace Formal

/-- A word, with no variable. -/
def const (w : W) : Formal W M := (w, 0)

/-- The `i`-th variable. -/
def var (i : ℕ) : Formal W M := (0, fun v => if v.val = i then 1 else 0)

/-- No variable occurs. -/
abbrev IsConcrete (f : Formal W M) : Prop := f.2 = 0

/-- The value under an assignment of words to the variables. -/
def eval (ω : Fin M → W) (f : Formal W M) : W := f.1 + ∑ v, f.2 v • ω v

end Formal

/-- Apply a map, such as an assignment, to the words of a point, of a side or of a table. -/
def Point.map (g : V → V') (p : Point K V) : Point K V' := (p.1, p.2.1, g p.input)
def Side.map (g : V → V') (s : Side K V) : Side K V' := ⟨s.forward, s.key, g s.outer, g s.inner⟩
def mapTable (g : V → V') (T : Table K V) : Table K V' := T.map fun u => (Point.map g u.1, g u.2)

/-- The table has an entry at the point. -/
abbrev Defined (T : Table K V) (p : Point K V) : Prop := ∃ u ∈ T, u.1 = p

variable [DecidableEq K] [DecidableEq W] [DecidableEq V]

/-- Add an entry at `p`, if there is none and there is room. Its output is `y` if that is given, and else a new variable. -/
def put (T : Table K (Formal W M)) (p : Point K (Formal W M)) (y : Option (Formal W M)) : Table K (Formal W M) :=
  if Defined T p ∨ M ≤ T.length then T else T ++ [(p, y.getD (.var T.length))]

/-- The keys of the table, each with both directions. -/
def frames (T : Table K V) : List (Bool × K) := T.flatMap fun u => [(true, u.1.2.1), (false, u.1.2.1)]

/-- The inputs and outputs in the `j`-th round, counted in the direction `d`, with the key `k`. -/
def row (T : Table K V) (d : Bool) (k : K) (j : ℕ) : List (V × V) :=
  (T.filter fun u => u.1.1 = nthRound d j ∧ u.1.2.1 = k).map fun u => (Point.input u.1, u.2)

/-! ## Extending the table -/

/-- The word `xⱼ` of the chain that starts at `c`, if the table has the entries that lead to it. -/
def trace (T : Table K (Formal W M)) (c : Side K W) : ℕ → Option (Formal W M)
  | 0 => some (.const c.outer)
  | 1 => some (.const c.inner)
  | j + 2 => (trace T c j).bind fun a => (trace T c (j + 1)).bind fun b =>
      (T.lookup (nthRound c.forward (j + 1), c.key, b)).map (a + ·)

/-- Fill in the round `j + 1` of a chain of which both sides are known. The value is adapted if the word after it can be reached
from the far side, and otherwise it is a new variable. -/
def fill (e : Equation K W) (T : Table K (Formal W M)) (j : ℕ) : Table K (Formal W M) :=
  ((trace T e.1 j).bind fun a => (trace T e.1 (j + 1)).map fun b =>
    put T (nthRound e.1.forward (j + 1), e.1.key, b) ((trace T e.2 (5 - j)).map (a + ·))).getD T

/-- Complete a chain of which both sides are known. -/
def complete (e : Equation K W) (T : Table K (Formal W M)) : Table K (Formal W M) := (List.range 6).foldl (fill e) T

/-- The points that the rules (Length) and (Meet) call for. -/
def required (T : Table K (Formal W M)) : List (Point K (Formal W M)) :=
  (frames T).flatMap fun (d, k) =>
    ((List.range 3).flatMap fun j =>
      (row T d k (j + 1)).flatMap fun u => (row T d k (j + 2)).flatMap fun u' => (row T d k (j + 3)).flatMap fun u'' =>
        if u.1 + u'.2 = u''.1 then [(nthRound d (j + 4), k, u'.1 + u''.2)] else []) ++
    (row T d k 1).flatMap fun u₁ => (row T d k 2).flatMap fun u₂ =>
      (row T d k 4).flatMap fun u₄ => (row T d k 5).flatMap fun u₅ =>
        if u₁.1 + u₂.2 = u₅.1 + u₄.2 then [(nthRound d 3, k, u₁.1 + u₂.2)] else []

/-- Extend the table at the first required point that is missing. -/
def grow (T : Table K (Formal W M)) : Table K (Formal W M) :=
  (((required T).find? fun p => ¬ Defined T p).map fun p => put T p none).getD T

variable (M) in
/-- The table with variables for the query `z`: complete the chains that have been found, add `z`, and apply the closure rules. -/
def attempt (T : Table K W) (found : List (Equation K W)) (z : Point K W) : Table K (Formal W M) :=
  grow^[M] (put (found.foldr complete (mapTable .const T)) (Point.map .const z) none)

/-! ## Looking for the distinguisher's cipher queries -/

/-- A check (Definition 11.4) is a side at which to query the cipher. One of the second kind also has a target. -/
abbrev Check (K W : Type) : Type := Side K W × Option W

/-- A check accepts the opposite side `s` unless it has a target that differs from the inner word of `s`. -/
abbrev Accepts (t : Check K W) (s : Side K W) : Prop := t.2 = none ∨ t.2 = some s.inner

/-- The checks of a table. Those of the first kind come from three entries in a row at one end. Those of the second kind look for
a chain through `u₁` and `u₆` whose `x₂ + x₆` is the sum of the inputs of `u₂` and `u₆'`. -/
def checks (T : Table K (Formal W M)) : List (Check K W) :=
  (frames T).flatMap fun (d, k) => (row T d k 1).flatMap fun u₁ => (row T d k 2).flatMap fun u₂ =>
    ((row T d k 3).flatMap fun u₃ =>
      if u₁.1 + u₂.2 = u₃.1 ∧ (u₂.1 + u₁.2).IsConcrete ∧ u₁.1.IsConcrete
      then [(⟨d, k, (u₂.1 + u₁.2).1, u₁.1.1⟩, none)] else []) ++
    (row T d k 6).flatMap fun u₆ => (row T d k 6).flatMap fun u₆' =>
      if (u₆.1 + u₆'.1 + u₂.1 + u₁.2).IsConcrete ∧ u₁.1.IsConcrete ∧ u₆.1.IsConcrete
      then [(⟨d, k, (u₆.1 + u₆'.1 + u₂.1 + u₁.2).1, u₁.1.1⟩, some u₆.1.1)] else []

/-- An algorithm that queries the cipher. -/
abbrev WithCipher (K W : Type) : Type → Type := QueryAlg (K × Bool × (W × W)) (W × W)

/-- The chain that the first successful check finds. -/
def firstSuccess : List (Check K W) → WithCipher K W (Option (Equation K W))
  | [] => .ret none
  | t :: ts => .ask t.1.query fun y => if Accepts t (t.1.opposite y) then .ret (some (t.1, t.1.opposite y)) else firstSuccess ts

variable (M) in
/-- Make attempts, at most `m` of them, until the checks find no further chain. -/
def search (T : Table K W) (z : Point K W) : (m : ℕ) → (found : List (Equation K W)) → WithCipher K W (List (Equation K W))
  | 0, found => .ret found
  | m + 1, found =>
    (firstSuccess ((checks (attempt M T found z)).filter fun t => ∀ e ∈ found, e.1 ≠ t.1)).bind fun
      | none => .ret found
      | some e => search T z m (e :: found)

/-! ## Solving the equations -/

/-- One equation for each chain of six entries that starts at a side with a variable in it. -/
def equations (T : Table K (Formal W M)) : List (Equation K (Formal W M)) :=
  (frames T).flatMap fun (d, k) =>
    (row T d k 1).flatMap fun u₁ => (row T d k 2).flatMap fun u₂ => (row T d k 3).flatMap fun u₃ =>
    (row T d k 4).flatMap fun u₄ => (row T d k 5).flatMap fun u₅ => (row T d k 6).flatMap fun u₆ =>
      if u₁.1 + u₂.2 = u₃.1 ∧ u₂.1 + u₃.2 = u₄.1 ∧ u₃.1 + u₄.2 = u₅.1 ∧ u₄.1 + u₅.2 = u₆.1 ∧
        ¬ ((u₂.1 + u₁.2).IsConcrete ∧ u₁.1.IsConcrete)
      then [(⟨d, k, u₂.1 + u₁.2, u₁.1⟩, ⟨!d, k, u₅.1 + u₆.2, u₆.1⟩)] else []

/-- The equations of the chains other than that of `e`. -/
def others (e : Equation K V) (es : List (Equation K V)) : List (Equation K V) := es.filter fun e' => e' ≠ e ∧ e' ≠ e.swap

/-- A system of linear equations over the field with two elements. -/
abbrev LinearSystem (M : ℕ) : Type := List ((Fin M → F2) × F2)

/-- The vector `ℓ` satisfies every equation of the system. -/
abbrev Solves (ℓ : Fin M → F2) (system : LinearSystem M) : Prop := ∀ r ∈ system, r.1 ⬝ᵥ ℓ = r.2

/-- `gauss` finds a solution of every system that has one, as Gaussian elimination does. -/
def IsSolver (gauss : LinearSystem M → Fin M → F2) : Prop := ∀ system ℓ, Solves ℓ system → Solves (gauss system) system

/-- The conditions for a change of the variables to move the two words of the far side of `e` at the rates `a` and `b`, and to
move no other side. That side is *independent* if they can be met for `(1, 0)` and for `(0, 1)`. -/
def movingOnly (e : Equation K (Formal W M)) (rest : List (Equation K (Formal W M))) (a b : F2) : LinearSystem M :=
  (e.2.outer.2, a) :: (e.2.inner.2, b) ::
    (e.1 :: rest.flatMap fun e' => [e'.1, e'.2]).flatMap fun s => [(s.outer.2, 0), (s.inner.2, 0)]

/-- An equation that can wait, with the changes of the variables that move the outer and the inner word of its far side. -/
abbrev Waiting (K W : Type) (M : ℕ) : Type := Equation K (Formal W M) × (Fin M → F2) × (Fin M → F2)

variable (gauss : LinearSystem M → Fin M → F2)

/-- Set aside, at most `m` times, a chain with an independent side. -/
def schedule : (m : ℕ) → List (Equation K (Formal W M)) → List (Waiting K W M)
  | 0, _ => []
  | m + 1, es =>
    let system (e) := movingOnly e (others e es)
    match es.find? fun e => Solves (gauss (system e 1 0)) (system e 1 0) ∧ Solves (gauss (system e 0 1)) (system e 0 1) with
    | none => []
    | some e => (e, gauss (system e 1 0), gauss (system e 0 1)) :: schedule m (others e es)

/-- Change the assignment so that the far side of a waiting equation becomes `s`. -/
def correct (w : Waiting K W M) (ω : Fin M → W) (s : Side K W) : Fin M → W := fun v =>
  ω v + w.2.1 v • (w.1.2.outer.eval ω + s.outer) + w.2.2 v • (w.1.2.inner.eval ω + s.inner)

/-- Solve the equations, the one that was set aside last coming first. -/
def solve (ω₀ : Fin M → W) : List (Waiting K W M) → WithCipher K W (Fin M → W)
  | [] => .ret ω₀
  | w :: ws => (solve ω₀ ws).bind fun ω =>
    .ask (w.1.1.map (Formal.eval ω)).query fun y => .ret (correct w ω ((w.1.1.map (Formal.eval ω)).opposite y))

/-! ## The simulator -/

/-- The table after the query `z`, if the random words for this query are `ω₀`. -/
def respond (T : Table K W) (z : Point K W) (ω₀ : Fin M → W) : WithCipher K W (Table K W) :=
  (search M T z (M ^ 2 + 1) []).bind fun found =>
    let T' := attempt M T found z
    (solve ω₀ (schedule gauss (equations T').length (equations T'))).bind fun ω => .ret (mapTable (Formal.eval ω) T')

variable (K W) in
/-- The simulator. Its state is its table, and `M` random words for each of the `q` queries that may still come. -/
abbrev simulator [Finite W] (q : ℕ) : Simulator (Point K W) W (K × Bool × (W × W)) (W × W) where
  State := Table K W × List (Fin M → W)
  init := law fun ρ : Fin q → Fin M → W => ([], List.ofFn ρ)
  step s z := (respond gauss s.1 z (s.2.headD 0)).bind fun T => .ret ((T.lookup z).getD 0, T, s.2.tail)

end SixRounds.Six
