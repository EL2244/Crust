import RigidMatrices.AlmostLinear.Carries

/-!
# The registers as a stack

To put programs together without naming registers, we use the registers as a stack. A step pushes a matrix, or replaces
the top two by one.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

variable {p ν b b' L L' : ℕ} {P Q : Program p ν} {s s' s'' : List (IntMatrix ν)} {X Y Z : IntMatrix ν}

/-- The first registers hold the matrices `s`. -/
def OnTop (s : List (IntMatrix ν)) (E : Register → IntMatrix ν) : Prop :=
  ∀ (r : Register) X, s[r.val]? = some X → E r = X

/-- In `L` steps the program turns the stack `s` into `s'`, and the numbers that it computes have `b` bits. -/
def Transforms (b L : ℕ) (P : Program p ν) (s s' : List (IntMatrix ν)) : Prop :=
  ∀ E, OnTop s E → OnTop s' (run P E L) ∧ ∀ h, b ≤ h → (∀ r, Small h (E r)) → ∀ t ≤ L, ∀ r, Small h (run P E t r)

/-! ## One program after another -/

/-- The first `L` steps of `P`, and then `Q`. -/
def andThen (L : ℕ) (P Q : Program p ν) (t : ℕ) : Step p ν := if t < L then P t else Q (t - L)

theorem run_congr (same : ∀ t < L, P t = Q t) (E) : run P E L = run Q E L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [run, run, ih fun t _ => same t (by omega), same L L.lt_succ_self]

theorem run_add (E) (t : ℕ) : run P E (L + t) = run (fun t => P (L + t)) (run P E L) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, run, run, ih]

namespace Transforms

theorem mono (h : Transforms b L P s s') (le : b ≤ b') : Transforms b' L P s s' :=
  fun E top => ⟨(h E top).1, fun _ le' => (h E top).2 _ (le.trans le')⟩

theorem congr (h : Transforms b L P s s') (same : ∀ t < L, Q t = P t) : Transforms b L Q s s' := fun E top =>
  ⟨run_congr same E ▸ (h E top).1, fun _ le small t within =>
    run_congr (L := t) (fun u _ => same u (by omega)) E ▸ (h E top).2 _ le small t within⟩

theorem trans (h : Transforms b L P s s') (h' : Transforms b L' (fun t => P (L + t)) s' s'') :
    Transforms b (L + L') P s s'' := by
  intro E top
  obtain ⟨middle, first⟩ := h E top
  obtain ⟨final, second⟩ := h' _ middle
  refine ⟨run_add (P := P) E L' ▸ final, fun h le small t within => ?_⟩
  rcases le_total t L with early | late
  · exact first h le small t early
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le late
    exact run_add (P := P) E t ▸ second h le (first h le small L le_rfl) t (by omega)

theorem andThen (h : Transforms b L P s s') (h' : Transforms b L' Q s' s'') :
    Transforms b (L + L') (andThen L P Q) s s'' :=
  (h.congr fun _ lt => ite_eq_left lt).trans (h'.congr fun t _ => by simp [AlmostLinear.andThen])

/-- A loop with `n` passes of `L` steps each. -/
theorem loop {n : ℕ} {P : ℕ → Program p ν} {s : ℕ → List (IntMatrix ν)}
    (h : ∀ i < n, Transforms b L (P i) (s i) (s (i + 1))) :
    Transforms b (L * n) (fun t => P (t / L) (t % L)) (s 0) (s n) := by
  induction n with
  | zero => exact fun E top => ⟨top, fun _ _ small t le => Nat.le_zero.1 le ▸ small⟩
  | succ n ih =>
    exact (ih fun i _ => h i (by omega)).trans <| (h n n.lt_succ_self).congr fun t lt => by
      rw [Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.add_zero]

end Transforms

/-! ## Single steps -/

variable [Fact p.Prime]

/-- The assignment that copies a register. -/
def Assignment.copy (r : Register) : Assignment p ν := ⟨r, r, 0, 1, 0, .zero p⟩

@[simp] theorem Assignment.eval_copy (r : Register) (E : Register → IntMatrix ν) : (copy (p := p) r).eval E = E r := by
  simp [eval, copy]

/-- The first `L` steps of `P`. After them nothing changes. -/
def stopAfter (L : ℕ) (P : Program p ν) (t : ℕ) : Step p ν := andThen L P (fun _ => .copy) t

/-- The step that writes `top` into register 0, and moves the others cyclically by `offset`. -/
def shiftUnder (top : Assignment p ν) (offset : Register) : Step p ν :=
  fun r => if r = 0 then top else .copy (r + offset)

/-- The step that pushes a matrix. -/
def push (A : Assignment p ν) : Step p ν := shiftUnder A 31

/-- The step that replaces `X` and `Y`, the top two matrices, by `α X Y + β X + δ Y`. -/
def combine (α β δ : ℤ) : Step p ν := shiftUnder ⟨1, 0, α, β, δ, .zero p⟩ 1

namespace Transforms

theorem idle : Transforms (p := p) b L (fun _ => .copy) s s := fun E top => by
  have same t : run (p := p) (fun _ => .copy) E t = E := by induction t <;> simp [run, *]
  simp only [same]
  exact ⟨top, fun _ _ small _ _ => small⟩

/-- A program can be padded to any greater length. -/
theorem stopAfter (h : Transforms b L P s s') (le : L ≤ L') : Transforms b L' (stopAfter L P) s s' :=
  Nat.add_sub_of_le le ▸ h.andThen idle

theorem shiftUnder {A : Assignment p ν} {offset : Register} (small : Small b Z)
    (h : ∀ E, OnTop s E → A.eval E = Z ∧ ∀ (r : Register) X, r.val ≠ 0 → s'[r.val - 1]? = some X → E (r + offset) = X) :
    Transforms b 1 (fun _ => shiftUnder A offset) s (Z :: s') := fun E top => by
  obtain ⟨rfl, rest⟩ := h E top
  have after r : run (fun _ => AlmostLinear.shiftUnder A offset) E 1 r =
      if r = 0 then A.eval E else E (r + offset) := by
    by_cases zero : r = 0 <;> simp [run, AlmostLinear.shiftUnder, zero]
  refine ⟨fun r X held => ?_, fun h le before t within r => ?_⟩
  · rw [after]
    split_ifs with zero
    · simpa [zero] using held
    · have deeper : r.val ≠ 0 := Fin.val_ne_of_ne zero
      exact rest r X deeper (by rwa [List.getElem?_cons, ite_eq_right deeper] at held)
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · exact before r
    · rw [after]
      split_ifs
      exacts [small.mono le, before _]

theorem push {A : Assignment p ν} (small : Small b Z) (value : ∀ E, OnTop s E → A.eval E = Z) :
    Transforms b 1 (fun _ => push A) s (Z :: s) :=
  shiftUnder small fun E top =>
    ⟨value E top, fun r X _ held => top _ X (by rwa [show (r + 31).val = r.val - 1 by omega])⟩

theorem combine {α β δ : ℤ} (room : s.length + 2 ≤ 32) (small : Small b Z) (value : α • (X * Y) + β • X + δ • Y = Z) :
    Transforms b 1 (fun _ => combine (p := p) α β δ) (Y :: X :: s) (Z :: s) := by
  refine shiftUnder small fun E top => ⟨by simp [Assignment.eval, top 0 Y rfl, top 1 X rfl, ← value], ?_⟩
  refine fun r Z _ held => top _ Z ?_
  have := (List.getElem?_eq_some_iff.1 held).1
  rwa [show (r + 1).val = r.val - 1 + 2 by omega]

end Transforms

end RigidMatrices.AlmostLinear
