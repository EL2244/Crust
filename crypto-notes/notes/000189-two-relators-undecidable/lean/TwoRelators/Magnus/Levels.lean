import Shared.Algebra.Groups.ReducedWords
import Shared.Algebra.Groups.SemidirectProduct
import TwoRelators.Magnus.Support

/-!
# Trading a letter for subscripts

Fix a letter `a`, and read a word as a walk in which `a` goes up one level and `a⁻¹` goes down. The word is determined by
the height at which it ends and by its other letters, each marked with the level at which it is read. The marked letter
`(x, i)` stands for `aⁱ x a⁻ⁱ`. The word in marked letters is shorter, and Magnus's induction rests on this.
-/

namespace TwoRelators.Magnus

open FreeGroup hiding map_mul map_inv map_one

variable {X : Type} {Y : Set X} (a : X)

/-! ## Words in marked letters -/

/-- Moves the letters on each level `i` to the level `φ i`. -/
def move (φ : ℤ → ℤ) : FreeGroup (X × ℤ) →* FreeGroup (X × ℤ) := map fun p => (p.1, φ p.2)

/-- Raises every letter by `j` levels. -/
abbrev shift (j : ℤ) : FreeGroup (X × ℤ) →* FreeGroup (X × ℤ) := move (· + j)

@[simp] theorem move_of (φ : ℤ → ℤ) (p : X × ℤ) : move φ (of p) = of (p.1, φ p.2) := map.of

@[simp] theorem move_move (φ ψ : ℤ → ℤ) (v : FreeGroup (X × ℤ)) : move φ (move ψ v) = move (fun i => φ (ψ i)) v :=
  map.comp ..

@[simp] theorem move_id (v : FreeGroup (X × ℤ)) : move (fun i => i) v = v := map.id v

theorem mem_support_shift {j : ℤ} {v : FreeGroup (X × ℤ)} {p : X × ℤ} :
    p ∈ support (shift j v) ↔ (p.1, p.2 - j) ∈ support v := by
  have lower (j : ℤ) (v) (p : X × ℤ) (h : p ∈ support (shift j v)) : (p.1, p.2 - j) ∈ support v := by
    obtain ⟨q, hq, rfl⟩ := support_map_subset _ v h
    simpa using hq
  exact ⟨lower j v p, fun h => by simpa using lower (-j) (shift j v) (p.1, p.2 - j) (by simpa using h)⟩

/-- Replaces the marked letter `(x, i)` by `aⁱ x a⁻ⁱ`. -/
def unmark : FreeGroup (X × ℤ) →* FreeGroup X := lift fun p => of a ^ p.2 * of p.1 * (of a ^ p.2)⁻¹

@[simp] theorem unmark_of (p : X × ℤ) : unmark a (of p) = of a ^ p.2 * of p.1 * (of a ^ p.2)⁻¹ := lift_apply_of

theorem unmark_shift (j : ℤ) (v : FreeGroup (X × ℤ)) : unmark a (shift j v) = of a ^ j * unmark a v * (of a ^ j)⁻¹ := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of p => simp [add_comm p.2, zpow_add, mul_assoc]
  | inv_of p ih => rw [map_inv, map_inv, ih]; simp [mul_assoc]
  | mul v w hv hw => simp [hv, hw, mul_assoc]

/-! ## Marking a word -/

/-- The action of `ℤ` by shifts. -/
def shifts : Multiplicative ℤ →* MulAut (FreeGroup (X × ℤ)) :=
  .mk' (fun j => freeGroupCongr (.prodCongr (.refl X) (.addRight j.toAdd)))
    fun j k => MulEquiv.ext fun v => by
      show shift (j.toAdd + k.toAdd) v = shift j.toAdd (shift k.toAdd v)
      simp [add_assoc, add_comm j.toAdd]

variable [DecidableEq X]

/-- A word as a pair: its marked letters, and the height at which it ends. -/
def walk : FreeGroup X →* FreeGroup (X × ℤ) ⋊[shifts] Multiplicative ℤ :=
  lift fun x => ⟨if x = a then 1 else of (x, 0), .ofAdd (if x = a then 1 else 0)⟩

/-- The letters other than `a`, each marked with its level. -/
def mark (g : FreeGroup X) : FreeGroup (X × ℤ) := (walk a g).left

/-- The sum of the exponents of `a`. -/
def height (g : FreeGroup X) : ℤ := (walk a g).right.toAdd

variable (g h : FreeGroup X)

@[simp] theorem height_one : height a 1 = 0 := by simp [height]
@[simp] theorem height_of (x : X) : height a (of x) = if x = a then 1 else 0 := by simp [height, walk]
@[simp] theorem height_mul : height a (g * h) = height a g + height a h := by simp [height]
@[simp] theorem height_inv : height a g⁻¹ = -height a g := by simp [height]

/-- The height, as a homomorphism. -/
def heightHom : FreeGroup X →* Multiplicative ℤ := .mk' (fun g => .ofAdd (height a g)) (by simp)

@[simp] theorem height_zpow (n : ℤ) : height a (g ^ n) = height a g * n :=
  (congrArg Multiplicative.toAdd (map_zpow (heightHom a) g n)).trans (mul_comm n _)

@[simp] theorem mark_one : mark a 1 = 1 := by simp [mark]
@[simp] theorem mark_of (x : X) : mark a (of x) = if x = a then 1 else of (x, 0) := by simp [mark, walk]
@[simp] theorem mark_mul : mark a (g * h) = mark a g * shift (height a g) (mark a h) := by rw [mark, map_mul]; rfl
@[simp] theorem mark_inv : mark a g⁻¹ = shift (-height a g) (mark a g)⁻¹ := by rw [mark, map_inv]; rfl

@[simp] theorem mark_zpow_self (n : ℤ) : mark a (of a ^ n) = 1 := by
  have : walk a (of a) = .inr (.ofAdd 1) := by ext <;> simp [walk]
  rw [mark, map_zpow, this, ← map_zpow, SemidirectProduct.left_inr]

/-- The marked letters and the height determine the word. -/
theorem unmark_mark : unmark a (mark a g) = g * (of a ^ height a g)⁻¹ := by
  refine span_induction (mem_span_univ g) (by simp) (fun x _ => ?_) (fun g h hg hh => ?_) fun g hg => ?_
  · by_cases hx : x = a <;> simp [hx]
  · simp [unmark_shift, hg, hh, zpow_add, mul_assoc]
  · simp [unmark_shift, hg, mul_assoc]

variable {g}

theorem mark_mem_span (hg : g ∈ span Y) : mark a g ∈ span {p | p.1 ∈ Y ∧ p.1 ≠ a} := by
  have closed (j : ℤ) {v} (hv : v ∈ span {p : X × ℤ | p.1 ∈ Y ∧ p.1 ≠ a}) : shift j v ∈ span {p | p.1 ∈ Y ∧ p.1 ≠ a} :=
    map_mem_of_span _ hv fun p hp => by rw [move_of]; exact of_mem_span hp
  refine span_induction hg (by simp) (fun x hx => ?_) (fun g h hg hh => ?_) fun g hg => ?_
  · rw [mark_of]
    split_ifs with ha
    exacts [one_mem _, of_mem_span ⟨hx, ha⟩]
  · rw [mark_mul]; exact mul_mem hg (closed _ hh)
  · rw [mark_inv]; exact closed _ (inv_mem hg)

/-! ## Marking shortens -/

theorem norm_move_le (φ : ℤ → ℤ) (v : FreeGroup (X × ℤ)) : (move φ v).norm ≤ v.norm := by
  conv_lhs => rw [← mk_toWord (x := v), move, map.mk]
  exact norm_mk_le.trans (List.length_map _).le

/-- Marking shortens a word in which `a` occurs, even after a substitution `θ` that inserts powers of `a`. -/
theorem norm_mark_lt (θ : FreeGroup X →* FreeGroup X) (hθ : ∀ x, mark a (θ (of x)) = mark a (of x)) (ha : a ∈ support g) :
    (mark a (θ g)).norm < g.norm := by
  have letter (l : X × Bool) : (mark a (θ (cond l.2 (of l.1) (of l.1)⁻¹))).norm ≤ if l.1 = a then 0 else 1 := by
    obtain ⟨x, _ | _⟩ := l <;> by_cases hx : x = a <;> simp [hθ, hx, norm_inv_eq]
  have word (w : List (X × Bool)) : (mark a (θ (mk w))).norm ≤ w.length ∧
      ((mark a (θ (mk w))).norm = w.length → mk w ∈ span {a}ᶜ) := by
    induction w with
    | nil => simp [← one_eq_mk]
    | cons l w ih =>
      have le : (mark a (θ (mk (l :: w)))).norm ≤ (if l.1 = a then 0 else 1) + (mark a (θ (mk w))).norm := by
        rw [mk_cons, map_mul, mark_mul]
        exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add (letter l) (norm_move_le _ _))
      rw [List.length_cons]
      split_ifs at le with hl
      · exact ⟨by omega, by omega⟩
      · refine ⟨by omega, fun e => mk_cons l w ▸ mul_mem ?_ (ih.2 (by omega))⟩
        cases l.2
        exacts [inv_mem (of_mem_span hl), of_mem_span hl]
  have := word g.toWord
  rw [mk_toWord] at this
  exact this.1.lt_of_ne fun e => support_subset (this.2 e) ha rfl

/-! ## Changing the levels of a word -/

/-- The word that has the same letters as `g` apart from `a`, and is on the level `φ i` where `g` is on the level `i`. -/
def relevel (φ : ℤ → ℤ) (g : FreeGroup X) : FreeGroup X := unmark a (move φ (mark a g)) * of a ^ φ (height a g)

end TwoRelators.Magnus
