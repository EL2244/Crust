import RangeAvoidance.Proximity.Vanishing
import Shared.Complexity.Math.Counting

/-!
# The shape of the proximity proof

This is the proof of Ben-Sasson and Sudan (Definition 10.4), laid out so that no pointers have to be followed.

Write a polynomial of degree less than `2 ^ h` as `M(Z₀, …, Zₕ₋₁)`, where `M` is multilinear and the `Zₜ` are the vanishing
polynomials. The codeword evaluates all the `Zₜ` at the same point. To pass to the polynomial in two variables is to
evaluate the first half of them at one point and the second half at another, and the recursion goes on splitting. So
every entry of the proof is a value of `M`, with a point for each `Zₜ`. We sort these entries into polynomially many
tables on the cube. A *frame* describes one table, by saying how each point is made from the position.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

variable {F : Type} [Field F] [Algebra F2 F] {b : ℕ → F} {h k k₁ k₂ i : ℕ}

/-- A way to make a point from a position: keep its first so many bits, and add a constant. -/
abbrev Placement (h : ℕ) : Type := ℕ × Str (h + 3)

namespace Placement

/-- The coordinates of the point that is made from the position `a`. -/
def place (c : Placement h) (a : Str h) : Str (h + 3) := fun t => (if t.val < c.1 then orZero a t.val else 0) + c.2 t

/-- The value of `Zₜ` at that point. -/
def value (b : ℕ → F) (c : Placement h) (t : ℕ) (a : Str h) : F := (vanishing b t).eval (point b (c.place a))

/-- Adding the three bits `z` to the coordinates `j`, `j + 1` and `j + 2`. -/
def shift (c : Placement h) (j : ℕ) (z : Str 3) : Placement h :=
  (c.1, fun t => c.2 t + if j ≤ t.val then orZero z (t.val - j) else 0)

/-- Keeping `j` bits and adding nothing. -/
def plain (h j : ℕ) : Placement h := (j, fun _ => 0)

@[simp] theorem shift_zero (c : Placement h) (j : ℕ) : c.shift j 0 = c := by simp [shift, orZero]

theorem place_shift_plain (a : Str h) (z : Str 3) : ((plain h h).shift h z).place a = Fin.append a z := by
  funext t
  induction t using Fin.addCases with
  | left t => simp [place, shift, plain, orZero, t.2.not_ge]
  | right t => simp [place, shift, plain, orZero]

/-- The value of `Zₜ` depends only on the bits that are kept, from `t` on. -/
theorem value_congr {c : Placement h} {t : ℕ} {a a' : Str h}
    (same : ∀ k : Fin h, t ≤ k.val → k.val < c.1 → a k = a' k) : c.value b t a = c.value b t a' :=
  eval_vanishing_congr fun k le => by
    unfold place orZero
    split_ifs with kept lt
    · rw [same ⟨k, lt⟩ le kept]
    all_goals rfl

end Placement

/-- A placement for each of the `h` vanishing polynomials. -/
abbrev Frame (h : ℕ) : Type := Fin h → Placement h

/-- The arguments of `M` in the entry of the table `Φ` at the position `a`. -/
def Frame.arguments (b : ℕ → F) (Φ : Frame h) (a : Str h) : Fin h → F := fun t => (Φ t).value b t.val a

/-- A claim of the recursion concerns the interval of `len` variables from `start`. With the other variables fixed by `outer`,
`M` becomes a polynomial in `Z_start` of degree less than `2 ^ len`. The claim is that sixteen tables hold the values of one
such polynomial: eight cosets for each of two placements. (For a row of the paper, these are the two halves of
`L(β)`.) -/
structure Claim (h : ℕ) : Type where
  (start len : ℕ)
  outer : Frame h
  inner : Bool → Placement h

namespace Claim

/-- The placement of the variables of the interval in the table `(s, z)`. -/
def coset (ν : Claim h) (s : Bool) (z : Str 3) : Placement h := (ν.inner s).shift (ν.start + ν.len) z

/-- The frame of the table `(s, z)`. -/
def frame (ν : Claim h) (s : Bool) (z : Str 3) : Frame h :=
  fun t => if ν.start ≤ t.val ∧ t.val < ν.start + ν.len then ν.coset s z else ν.outer t

/-- The claim about the codeword itself. -/
def root (h : ℕ) : Claim h := ⟨0, h, fun _ => .plain h 0, fun _ => .plain h h⟩

/-- A row lets the first `k` variables vary. It passes through a table of `ν`, and through a grid that all rows share. -/
def row (ν : Claim h) (k : ℕ) (s : Bool) (z : Str 3) : Claim h :=
  ⟨ν.start, k, ν.frame s z, fun s' => cond s' (ν.coset s z) (.plain h (ν.start + k))⟩

/-- A column fixes the first `k₁` variables on the grid, and lets the other `k₂` vary. -/
def column (ν : Claim h) (k₁ k₂ : ℕ) (z : Str 3) : Claim h :=
  ⟨ν.start + k₁, k₂, fun t => if ν.start ≤ t.val ∧ t.val < ν.start + k₁ then
    (Placement.plain h (ν.start + k₁)).shift (ν.start + k₁) z else ν.outer t, ν.inner⟩

/-- The claims of the next level. One about a single variable is checked directly, and stays. -/
def children (ν : Claim h) : List (Claim h) :=
  if ν.len ≤ 1 then [ν] else (allOf (Option Bool × Str 3)).map fun x =>
    x.1.elim (ν.column (ν.len / 2) (ν.len - ν.len / 2) x.2) fun s => ν.row (ν.len / 2) s x.2

/-- The claims at the depth `d` of the recursion. -/
def level (h d : ℕ) : List (Claim h) := (fun l : List (Claim h) => l.flatMap children)^[d] [root h]

theorem row_frame_true {ν : Claim h} (le : k ≤ ν.len) (s : Bool) (z : Str 3) :
    (ν.row k s z).frame true 0 = ν.frame s z := by
  funext t
  simp only [frame, row, coset, Bool.cond_true, Placement.shift_zero]
  split_ifs <;> first | rfl | omega

/-- Rows and columns meet on the grid. -/
theorem row_frame_false {ν : Claim h} (len : ν.len = k₁ + k₂) (s : Bool) (z z' : Str 3) :
    (ν.row k₁ s z).frame false z' = (ν.column k₁ k₂ z').frame s z := by
  funext t
  simp only [frame, row, column, coset, Bool.cond_false, len, Nat.add_assoc]
  split_ifs <;> first | rfl | omega

/-- The variables of the interval see all its bits, and the variables before it see none of them. -/
structure Valid (ν : Claim h) : Prop where
  fits : ν.start + ν.len ≤ h
  nonempty : ν.len = 0 → h = 0
  inner : ∀ s, ν.start + ν.len ≤ (ν.inner s).1 ∧ (ν.inner s).1 ≤ h
  outer : ∀ t : Fin h, (t.val < ν.start → (ν.outer t).1 ≤ ν.start) ∧ (ν.outer t).1 ≤ h

theorem Valid.children {ν μ : Claim h} (valid : ν.Valid) (mem : μ ∈ ν.children) : μ.Valid ∧ 2 * μ.len ≤ ν.len + 1 := by
  unfold Claim.children at mem
  split at mem
  · obtain rfl := List.mem_singleton.1 mem
    exact ⟨valid, by omega⟩
  obtain ⟨fits, -, inner, outer⟩ := valid
  obtain ⟨⟨_ | s, z⟩, -, rfl⟩ := List.mem_map.1 mem
  · refine ⟨⟨?_, ?_, fun s => ?_, fun t => ?_⟩, ?_⟩ <;> dsimp only [Option.elim, column]
    · omega
    · omega
    · have := inner s; omega
    · have := outer t
      split <;> (try dsimp only [Placement.shift, Placement.plain]) <;> omega
    · omega
  · have := inner s
    refine ⟨⟨?_, ?_, fun s' => ?_, fun t => ?_⟩, ?_⟩ <;> dsimp only [Option.elim, row, frame]
    · omega
    · omega
    · cases s' <;> dsimp only [cond, coset, Placement.shift, Placement.plain] <;> omega
    · have := outer t
      split <;> (try dsimp only [coset, Placement.shift]) <;> omega
    · omega

theorem mem_level_succ {d : ℕ} {μ : Claim h} : μ ∈ level h (d + 1) ↔ ∃ ν ∈ level h d, μ ∈ ν.children := by
  rw [level, Function.iterate_succ_apply', List.mem_flatMap]; rfl

theorem valid_of_mem_level {d : ℕ} {ν : Claim h} (mem : ν ∈ level h d) : ν.Valid := by
  induction d generalizing ν with
  | zero =>
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨by simp [root], id, by simp [root, Placement.plain], by simp [root, Placement.plain]⟩
  | succ d ih =>
    obtain ⟨μ, hμ, child⟩ := mem_level_succ.1 mem
    exact ((ih hμ).children child).1

/-- The intervals halve at each level. -/
theorem len_le_of_mem_level {d r : ℕ} {ν : Claim h} (mem : ν ∈ level h d) (le : h ≤ 2 ^ (d + r)) : ν.len ≤ 2 ^ r := by
  induction d generalizing ν r with
  | zero =>
    obtain rfl := List.mem_singleton.1 mem
    rwa [Nat.zero_add] at le
  | succ d ih =>
    obtain ⟨μ, hμ, child⟩ := mem_level_succ.1 mem
    have := ih (r := r + 1) hμ (by rwa [Nat.add_right_comm] at le)
    have := ((valid_of_mem_level hμ).children child).2
    omega

/-- The claims at the bottom of the recursion. -/
def leaves (h : ℕ) : List (Claim h) := level h (h.log2 + 1)

theorem len_le_one {ν : Claim h} (mem : ν ∈ leaves h) : ν.len ≤ 1 := len_le_of_mem_level (r := 0) mem Nat.lt_log2_self.le

end Claim

/-! ## Varying the bits of an interval -/

/-- The position `a` with the bits from `i` on replaced by those of `y`, as far as these go. -/
def fill (a : Str h) (i : ℕ) (y : Str k) : Str h := fun t => if i ≤ t.val ∧ t.val < i + k then orZero y (t.val - i) else a t

theorem orZero_append (y₁ : Str k₁) (y₂ : Str k₂) (n : ℕ) :
    orZero (Fin.append y₁ y₂) n = if n < k₁ then orZero y₁ n else orZero y₂ (n - k₁) := by
  by_cases lt : n < k₁ + k₂
  · obtain ⟨t, rfl⟩ : ∃ t : Fin (k₁ + k₂), t.val = n := ⟨⟨n, lt⟩, rfl⟩
    rw [orZero, dite_eq_left lt, Fin.eta]
    induction t using Fin.addCases <;> simp [orZero]
  · rw [ite_eq_right (by omega), orZero, orZero, dite_eq_right lt, dite_eq_right (by omega)]

theorem fill_row (a : Str h) (i : ℕ) (y₁ : Str k₁) (y₂ : Str k₂) :
    fill (fill a (i + k₁) y₂) i y₁ = fill a i (Fin.append y₁ y₂) := by
  funext t
  simp only [fill, orZero_append, Nat.sub_sub]
  split_ifs <;> first | rfl | omega

theorem fill_column (a : Str h) (i : ℕ) (y₁ : Str k₁) (y₂ : Str k₂) :
    fill (fill a i y₁) (i + k₁) y₂ = fill a i (Fin.append y₁ y₂) := by
  funext t
  simp only [fill, orZero_append, Nat.sub_sub]
  split_ifs <;> first | rfl | omega

/-- The bits of an interval and the three bits after it give `8 · 2 ^ k` different points. -/
theorem Placement.value_injective (hb : Independent b (h + 3)) (c : Placement h) (a : Str h) (fits : i + k ≤ h)
    (kept : i + k ≤ c.1) : Function.Injective fun u : Str k × Str 3 => (c.shift (i + k) u.2).value b i (fill a i u.1) := by
  rintro ⟨y, z⟩ ⟨y', z'⟩ eq
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · have := hb.eq_of_vanishing eq ⟨i + t, by omega⟩ (Nat.le_add_right _ _)
    simpa [place, shift, orZero, fill, show i + t < c.1 by omega, show i + t < h by omega, t.2.not_ge] using this
  · have := hb.eq_of_vanishing eq ⟨i + k + t, by omega⟩ (by dsimp only; omega)
    simpa [place, shift, orZero, fill, show ¬i + k + t < i + k by omega] using this

end RangeAvoidance
