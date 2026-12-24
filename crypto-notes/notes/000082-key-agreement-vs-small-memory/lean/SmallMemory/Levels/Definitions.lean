import SmallMemory.Paths.Programs

/-!
# Levels, and the induction hypothesis (Sections 6.3 and 6.4)

Once the secrets have been moved from the transcript into the oracle, each level of the tree overwrites the oracle at the valid
inputs of its rows. The proof looks at one level at a time, and needs to know little about the shape of the tree.
-/

noncomputable section
namespace SmallMemory
open Finset
variable {X Y Work Row : Type}

/-- What the secrets below a level, `ω_{<t}`, determine about it. A *level* is a random layout. -/
@[ext] structure Layout (X Y Row : Type) where
  /-- The values that the lower levels put into the oracle. -/
  lower : X → Option Y
  /-- The row of this level whose valid input is `x`, if there is one. -/
  row : X → Option Row

/-- The oracle in which this level has the filling `f`, and its rows outside `B` are left out. All inputs that belong neither to
this level nor to a lower one are answered by `J`. -/
def Layout.oracle [DecidableEq Row] (L : Layout X Y Row) (J : X → Option Y) (f : Row → Y) (B : Finset Row) (x : X) : Option Y :=
  (L.lower x).or ((L.row x).elim (J x) fun ρ => if ρ ∈ B then some (f ρ) else none)

section
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Work] [DecidableEq Work]
  [DecidableEq Row] (P : Program X Y Work)

/-- `U^B`, the sum of the paths of an interval that touch no row outside `B`. -/
def Program.paths (L : Layout X Y Row) (J : X → Option Y) (f : Row → Y) (a q : ℕ) (B : Finset Row) : P.Operator :=
  P.run (L.oracle J f B) a q

/-- **Definition 6.5.** The interval of `q` queries that begins after `a` queries touches at most `s` rows of the level, up to an error
of `ε` (the paper's `2 ^ (-b)`). The two contents `f ρ false` and `f ρ true` of each row are chosen before the secrets below the
level, and the bits `β` that choose between them after. -/
def Program.Sparse [Fintype Row] (level : Law (Layout X Y Row)) (s : ℕ) (ε : ℝ) (a q : ℕ) : Prop :=
  ∀ (J : X → Option Y) (f : Row → Bool → Y),
    (level.pr fun L => ∃ β : Row → Bool,
      let U := P.paths L J (fun ρ => f ρ (β ρ)) a q
      ε < gain (U univ - truncate s U)) ≤ ε

end

/-! ## From one level to the next -/

/-- Bob's truly random secrets for one level: an injection from rows to names for each vertex, and a token for each name. -/
abbrev LevelSecrets (Vertex Index Name Token : Type) := (Vertex → (Index ↪ Name)) × (Vertex × Name → Token)

/-- How the rows `Row` of the next level hang on the tables of this one, whose rows are `Vertex × Index`. All of this is fixed by the
transcript. -/
structure Wiring (X Y Vertex Index Name Token Row : Type) (k : ℕ) where
  /-- The value of the oracle that makes a row of this level decrypt to the given name and token. -/
  value : Vertex × Index → Name → Token → Y
  /-- The `k` tokens that a row of the next level needs. -/
  needs : Row → Fin k → Vertex × Name
  /-- They come from different tables. -/
  needs_vertex_injective : ∀ ρ, Function.Injective fun ℓ => (needs ρ ℓ).1
  /-- No token is needed twice. -/
  needs_injective : Function.Injective fun p : Row × Fin k => needs p.1 p.2
  /-- The input of the oracle that presents `k` tokens for a row. -/
  input : Row × (Fin k → Token) → X
  input_injective : Function.Injective input

namespace Wiring
variable {Vertex Index Name Token : Type} {k : ℕ} (W : Wiring X Y Vertex Index Name Token Row k)

/-- The filling of this level by the names `π` and their tokens. -/
def filling (π : Vertex → Index → Name) (token : Vertex × Name → Token) (ρ : Vertex × Index) : Y :=
  W.value ρ (π ρ.1 ρ.2) (token (ρ.1, π ρ.1 ρ.2))

/-- The layout of the next level. The functions `π` need not be injective. -/
def climb (L : Layout X Y (Vertex × Index)) (π : Vertex → Index → Name) (token : Vertex × Name → Token) : Layout X Y Row where
  lower x := (L.lower x).or ((L.row x).map (W.filling π token))
  row := Function.partialInv fun ρ => W.input (ρ, fun ℓ => token (W.needs ρ ℓ))

theorem climb_row_eq_some {L : Layout X Y (Vertex × Index)} {π : Vertex → Index → Name} {token : Vertex × Name → Token} {x : X}
    {ρ : Row} : (W.climb L π token).row x = some ρ ↔ W.input (ρ, fun ℓ => token (W.needs ρ ℓ)) = x :=
  Function.Injective.isPartialInv (f := fun ρ => W.input (ρ, fun ℓ => token (W.needs ρ ℓ)))
    (fun _ _ h => congrArg Prod.fst (W.input_injective h)) ρ x

/-- The next level, when the secrets of this one are uniform. -/
def next [Finite Vertex] [Finite Name] [Finite Token] [Nonempty Token] [Nonempty (Index ↪ Name)]
    (level : Law (Layout X Y (Vertex × Index))) : Law (Layout X Y Row) :=
  level.bind fun L => law fun ω : LevelSecrets Vertex Index Name Token => W.climb L (fun u => ω.1 u) ω.2

end Wiring
end SmallMemory
