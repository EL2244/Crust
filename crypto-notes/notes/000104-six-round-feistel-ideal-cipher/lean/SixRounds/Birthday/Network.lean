import SixRounds.Simulators.Convinces
import Shared.Cryptography.Ideal.Basic

/-!
# What the two constructions have in common

Ten Feistel rounds and eight Even–Mansour rounds are treated together, as a *network* whose blocks consist of `w` words
(two and one) and which has `6 + 2 w` rounds. A *vertex* is a state of an encryption, and a *point* is a round query.

A direction `d` is `true` for encryption and `false` for decryption. Everything is stated for a variable direction, so that
no argument has to be repeated for its mirror image.
-/

noncomputable section
namespace SixRounds.Birthday
open Cryptography

/-- A round query: a round, a tag (the key for Feistel, the direction for Even–Mansour) and a word. -/
abbrev Point (r : ℕ) (Tag W : Type) : Type := Fin r × Tag × W

/-- A round query with its answer. -/
abbrev Entry (r : ℕ) (Tag W : Type) : Type := Point r Tag W × W

/-- A state of an encryption: the number of rounds done, the key and the block. -/
abbrev Vertex (r : ℕ) (K X : Type) : Type := Fin (r + 1) × K × X

variable {r : ℕ} {K Tag W X : Type}

/-- The number of rounds that lie ahead of a vertex in the direction `d`. -/
def ahead (d : Bool) (σ : Vertex r K X) : ℕ := if d then r - σ.1 else σ.1

/-- The number of rounds that come before the round `i` in the direction `d`. -/
def before (d : Bool) (i : Fin r) : ℕ := if d then i else r - 1 - i

/-- The vertex at which the cipher query `(k, d, x)` starts. -/
def start (r : ℕ) (k : K) (d : Bool) (x : X) : Vertex r K X := (if d then 0 else Fin.last r, k, x)

/-- An iterated construction, with the local facts about it that the analysis uses. -/
structure Network (r : ℕ) (K Tag W X : Type) where
  /-- The number of words in a block. The primitives are functions if it is 2, and permutations if it is 1. -/
  w : ℕ
  /-- The direction of a query to a permutation. Queries to functions all count as `true`. -/
  sign : Tag → Bool
  /-- The same entry, read in the other direction. -/
  flip : Entry r Tag W → Entry r Tag W
  /-- The query that is needed to go on from a vertex. -/
  point : Bool → Vertex r K X → Point r Tag W
  /-- The next vertex, given the answer to that query. -/
  next : Bool → Vertex r K X → W → Vertex r K X
  /-- The vertex with given points on its left and on its right. -/
  between : Point r Tag W → Point r Tag W → Vertex r K X
  /-- The `w` answers that lead from a vertex to a given block. -/
  solve : Bool → Vertex r K X → X → List W
  rounds : r = 6 + 2 * w
  width : w = 1 ∨ w = 2
  card_block : Nat.card X = Nat.card W ^ w
  -- An entry of a function has one point, and an entry of a permutation has two, of opposite signs.
  flip_flip : ∀ e, flip (flip e) = e
  round_flip : ∀ e, (flip e).1.1 = e.1.1
  flip_eq : w = 2 → ∀ e, flip e = e
  sign_eq : w = 2 → ∀ g, sign g = true
  tag_point : w = 2 → ∀ d σ, (point (!d) σ).2.1 = (point d σ).2.1
  sign_injective : w = 1 → Function.Injective sign
  sign_flip : w = 1 → ∀ e, sign (flip e).1.2.1 = !sign e.1.2.1
  sign_point : w = 1 → ∀ d σ, sign (point d σ).2.1 = d
  flip_injective : w = 1 → ∀ z, Function.Injective fun y => (flip (z, y)).1
  -- A step queries the next round, moves one level and keeps the key.
  round_point : ∀ {d σ}, 0 < ahead d σ → before d (point d σ).1 + ahead d σ = r
  ahead_next : ∀ {d σ}, 0 < ahead d σ → ∀ y, ahead d (next d σ y) + 1 = ahead d σ
  key_next : ∀ d σ y, (next d σ y).2.1 = σ.2.1
  /-- A step can be undone, by the same entry. -/
  point_next : ∀ {d σ}, 0 < ahead d σ → ∀ y, point (!d) (next d σ y) = (flip (point d σ, y)).1
  next_next : ∀ {d σ}, 0 < ahead d σ → ∀ y, next (!d) (next d σ y) (flip (point d σ, y)).2 = σ
  /-- Two adjacent queries determine the encryption. -/
  between_point : ∀ {σ}, 0 < ahead true σ → 0 < ahead false σ → between (point false σ) (point true σ) = σ
  /-- A uniform answer makes the word of the next query uniform. -/
  word_next_injective : ∀ {d σ}, 2 ≤ ahead d σ → Function.Injective fun y => (point d (next d σ y)).2.2
  /-- For permutations, one query and the key determine it as well. -/
  eq_of_key : w = 1 → ∀ {d σ τ}, 0 < ahead d σ → 0 < ahead d τ → σ.2.1 = τ.2.1 → point d σ = point d τ → σ = τ
  /-- A uniform block makes the first query uniform. -/
  pr_point_start : ∀ [Finite X] [Nonempty X] (k d z), ((unif X).pr fun x => point d (start r k d x) = z) ≤ 1 / Nat.card W
  -- Exactly one path of `w` rounds leads to a given block.
  length_solve : ∀ d σ x, (solve d σ x).length = w
  walk_solve : ∀ {d σ}, w ≤ ahead d σ → ∀ x, ((solve d σ x).foldl (next d) σ).2.2 = x
  solve_walk : ∀ {d σ}, w ≤ ahead d σ → ∀ {ys : List W}, ys.length = w → solve d σ (ys.foldl (next d) σ).2.2 = ys

variable {d : Bool} {σ τ : Vertex r K X}

theorem ahead_not (d : Bool) (σ : Vertex r K X) : ahead (!d) σ + ahead d σ = r := by
  have := σ.1.2
  cases d <;> simp [ahead] <;> omega

theorem ahead_le (d : Bool) (σ : Vertex r K X) : ahead d σ ≤ r := by have := ahead_not d σ; omega

theorem before_not (d : Bool) (i : Fin r) : before (!d) i + before d i + 1 = r := by
  have := i.2
  cases d <;> simp [before] <;> omega

theorem before_injective {i j : Fin r} (h : before d i = before d j) : i = j := by
  have := i.2
  have := j.2
  cases d <;> simp [before] at h <;> omega

theorem vertex_eq (h : ahead d σ = ahead d τ) (key : σ.2.1 = τ.2.1) (block : σ.2.2 = τ.2.2) : σ = τ := by
  refine Prod.ext ?_ (Prod.ext key block)
  have := σ.1.2
  have := τ.1.2
  cases d <;> simp [ahead] at h <;> omega

@[simp] theorem ahead_start (k : K) (d : Bool) (x : X) : ahead d (start r k d x) = r := by cases d <;> simp [ahead, start]
@[simp] theorem key_start (k : K) (d : Bool) (x : X) : (start r k d x).2.1 = k := rfl
@[simp] theorem block_start (k : K) (d : Bool) (x : X) : (start r k d x).2.2 = x := rfl

theorem start_eq (h : ahead d σ = r) : start r σ.2.1 d σ.2.2 = σ := vertex_eq (d := d) (by simp [h]) rfl rfl

/-- To prove something of both directions, prove it of `d` and of `!d`. -/
theorem forall_dir {p : Bool → Prop} (d : Bool) (h : p d) (h' : p (!d)) : ∀ e, p e := (Bool.forall_bool' d).2 ⟨h, h'⟩

namespace Network
variable (net : Network r K Tag W X)

/-- A vertex is determined by its two points. -/
theorem eq_of_points (hσ : 0 < ahead d σ) (hσ' : 0 < ahead (!d) σ) (hτ : 0 < ahead d τ)
    (h : net.point d σ = net.point d τ) (h' : net.point (!d) σ = net.point (!d) τ) : σ = τ := by
  have hτ' : 0 < ahead (!d) τ := by
    have := h ▸ net.round_point hσ
    have := net.round_point hτ
    have := ahead_not d σ
    have := ahead_not d τ
    omega
  cases d
  · rw [← net.between_point hσ' hσ, ← net.between_point hτ' hτ]; exact congrArg₂ _ h h'
  · rw [← net.between_point hσ hσ', ← net.between_point hτ hτ']; exact congrArg₂ _ h' h

/-! ## Paths -/

/-- The vertex to which a list of answers leads. -/
abbrev walk (d : Bool) (σ : Vertex r K X) (ys : List W) : Vertex r K X := ys.foldl (net.next d) σ

/-- The entries along the way. -/
def path (d : Bool) : Vertex r K X → List W → List (Entry r Tag W)
  | _, [] => []
  | σ, y :: ys => (net.point d σ, y) :: path d (net.next d σ y) ys

@[simp] theorem length_path (d : Bool) (σ : Vertex r K X) (ys : List W) : (net.path d σ ys).length = ys.length := by
  induction ys generalizing σ <;> simp [path, *]

@[simp] theorem key_walk (d : Bool) (σ : Vertex r K X) (ys : List W) : (net.walk d σ ys).2.1 = σ.2.1 := by
  induction ys generalizing σ with
  | nil => rfl
  | cons y ys ih => exact (ih _).trans (net.key_next ..)

theorem ahead_walk {ys : List W} (h : ys.length ≤ ahead d σ) : ahead d (net.walk d σ ys) + ys.length = ahead d σ := by
  induction ys generalizing σ with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons] at h ⊢
    have := net.ahead_next (d := d) (σ := σ) (by omega) y
    have := ih (σ := net.next d σ y) (by omega)
    simp only [walk, List.foldl_cons] at this ⊢
    omega

/-- The path that follows the answers `ys` and is then adapted, in `w` more rounds, to arrive at the block `x`. -/
def fill (d : Bool) (σ : Vertex r K X) (ys : List W) (x : X) : List (Entry r Tag W) :=
  net.path d σ (ys ++ net.solve d (net.walk d σ ys) x)

/-! ## The real world -/

/-- The vertex that is reached after `n` rounds with the primitives `F`. -/
def run (F : Point r Tag W → W) (d : Bool) (n : ℕ) : Vertex r K X → Vertex r K X :=
  (fun σ => net.next d σ (F (net.point d σ)))^[n]

/-- The entries of a table, each read in both directions. -/
def both (T : List (Entry r Tag W)) : List (Entry r Tag W) := T.flatMap fun e => [e, net.flip e]

/-- No point has two different answers. -/
def Valid (T : List (Entry r Tag W)) : Prop := ∀ ⦃z y y'⦄, (z, y) ∈ net.both T → (z, y') ∈ net.both T → y = y'

/-- The network describes the construction `C` on a primitive with the given law. -/
structure Describes (C : (Point r Tag W → W) → K × Bool × X → X) (primitive : Law (Point r Tag W → W)) : Prop where
  flip : ∀ F ∈ primitive.support, ∀ z, F (net.flip (z, F z)).1 = (net.flip (z, F z)).2
  cipher : ∀ F ∈ primitive.support, ∀ k d x, C F (k, d, x) = (net.run F d r (start r k d x)).2.2
  /-- Every answer that is still possible has probability at least `1 / |W|`. -/
  likely : ∀ T e, net.Valid (T ++ [e]) → primitive.pr (Agrees · T) / Nat.card W ≤ primitive.pr (Agrees · (T ++ [e]))

end Network
end SixRounds.Birthday
