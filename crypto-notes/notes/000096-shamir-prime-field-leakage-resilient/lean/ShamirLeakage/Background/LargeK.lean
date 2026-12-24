import Shared.LinearAlgebra.Logb

/-!
# For `k` large

Every step of the proof assumes `C 2 ^ O(d) ≤ log k`. Here that condition becomes a quantifier, `ForLargeK`, so that no
constant ever has to be computed. Three classes of functions of `d` and `C` go with it: those of size `2 ^ O(d)`, of
size `C 2 ^ O(d)`, and of size `2 ^ (C 2 ^ O(d))`. The tactic `size_class` recognizes them by their shape, and a large
`k` exceeds any function of the third class.
-/

namespace ShamirLeakage

/-- Of size `2 ^ O(d)`. -/
def Tame (g : ℕ → ℕ → ℕ) : Prop := ∃ a, ∀ d C, g d C ≤ a ^ (d + 1)

/-- Of size `C 2 ^ O(d)`. -/
def Moderate (f : ℕ → ℕ → ℕ) : Prop := ∃ g, Tame g ∧ ∀ d C, f d C ≤ (C + 1) * g d C

/-- Of size `2 ^ (C 2 ^ O(d))`. -/
def BelowK (F : ℕ → ℕ → ℕ) : Prop := ∃ f, Moderate f ∧ ∀ d C, F d C ≤ 2 ^ f d C

/-- `P d C k` holds as soon as `k ≥ 2 ^ (C 2 ^ O(d))`. -/
def ForLargeK (P : ℕ → ℕ → ℕ → Prop) : Prop := ∃ F, BelowK F ∧ ∀ d C k, F d C ≤ k → P d C k

variable {f g : ℕ → ℕ → ℕ} {P Q : ℕ → ℕ → ℕ → Prop}

theorem Tame.const (c : ℕ) : Tame fun _ _ => c := ⟨c, fun d _ => Nat.le_self_pow d.succ_ne_zero c⟩

theorem Tame.degree : Tame fun d _ => d := ⟨2, fun d _ => d.le_succ.trans Nat.lt_two_pow_self.le⟩

theorem Tame.const_pow (c : ℕ) : Tame fun d _ => c ^ d :=
  ⟨c + 1, fun d _ => (Nat.pow_le_pow_left c.le_succ d).trans (Nat.pow_le_pow_right c.succ_pos d.le_succ)⟩

theorem Tame.mul : Tame f → Tame g → Tame fun d C => f d C * g d C :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun d C => (Nat.mul_le_mul (ha d C) (hb d C)).trans_eq (mul_pow ..).symm⟩

theorem Tame.add : Tame f → Tame g → Tame fun d C => f d C + g d C :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun d C => (Nat.add_le_add (ha d C) (hb d C)).trans <| by
    simp only [pow_succ, mul_add]
    gcongr <;> omega⟩

theorem Tame.pow (h : Tame f) : ∀ n, Tame fun d C => f d C ^ n
  | 0 => Tame.const 1
  | n + 1 => (h.pow n).mul h

theorem Tame.moderate (h : Tame f) : Moderate f := ⟨f, h, fun _ C => Nat.le_mul_of_pos_left _ C.succ_pos⟩

theorem Moderate.self : Moderate fun _ C => C := ⟨_, Tame.const 1, fun _ C => by simp⟩

theorem Moderate.of_le (le : ∀ d C, f d C ≤ g d C) : Moderate g → Moderate f :=
  fun ⟨_, a, ha⟩ => ⟨_, a, fun d C => (le d C).trans (ha d C)⟩

theorem Moderate.add : Moderate f → Moderate g → Moderate fun d C => f d C + g d C :=
  fun ⟨_, a, ha⟩ ⟨_, b, hb⟩ => ⟨_, a.add b, fun d C => (Nat.add_le_add (ha d C) (hb d C)).trans_eq (mul_add ..).symm⟩

theorem Moderate.mul_tame : Moderate f → Tame g → Moderate fun d C => f d C * g d C :=
  fun ⟨_, a, ha⟩ b => ⟨_, a.mul b, fun d C => (Nat.mul_le_mul_right _ (ha d C)).trans_eq (mul_assoc ..)⟩

theorem Tame.mul_moderate (hg : Tame g) (hf : Moderate f) : Moderate fun d C => g d C * f d C := by
  simpa only [mul_comm] using hf.mul_tame hg

theorem Moderate.comp (hf : Moderate f) (hg : Moderate g) : Moderate fun d C => f d (g d C) := by
  obtain ⟨_, ⟨a, ha⟩, hf⟩ := hf
  obtain ⟨b, hb, le⟩ := (hg.add (Tame.const 1).moderate).mul_tame (g := fun d _ => a ^ (d + 1)) ⟨a, fun _ _ => le_rfl⟩
  exact ⟨b, hb, fun d C => ((hf _ _).trans (Nat.mul_le_mul_left _ (ha _ _))).trans (le d C)⟩

theorem Moderate.belowK (h : Moderate f) : BelowK f := ⟨f, h, fun _ _ => Nat.lt_two_pow_self.le⟩

theorem Moderate.const_pow (h : Moderate f) (c : ℕ) : BelowK fun d C => c ^ f d C :=
  ⟨_, (Tame.const c).mul_moderate h, fun _ _ =>
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul ..).symm⟩

theorem BelowK.mul : BelowK f → BelowK g → BelowK fun d C => f d C * g d C :=
  fun ⟨_, a, ha⟩ ⟨_, b, hb⟩ => ⟨_, a.add b, fun d C => (Nat.mul_le_mul (ha d C) (hb d C)).trans_eq (pow_add ..).symm⟩

theorem BelowK.add : BelowK f → BelowK g → BelowK fun d C => f d C + g d C :=
  fun ⟨_, a, ha⟩ ⟨_, b, hb⟩ => ⟨_, (a.add b).add (Tame.const 1).moderate, fun d C =>
    (Nat.add_le_add (ha d C) (hb d C)).trans <| by
      simp only [pow_succ, mul_two]
      gcongr <;> omega⟩

theorem BelowK.pow : BelowK f → Tame g → BelowK fun d C => f d C ^ g d C :=
  fun ⟨_, a, ha⟩ b => ⟨_, a.mul_tame b, fun d C => (Nat.pow_le_pow_left (ha d C) _).trans_eq (pow_mul ..).symm⟩

/-- Shows that an expression in `d` and `C` is `Tame`, `Moderate` or `BelowK`. -/
scoped syntax "size_class" : tactic

macro_rules
  | `(tactic| size_class) => `(tactic| with_reducible first
    | assumption | exact Tame.const _ | exact Tame.degree | exact Tame.const_pow _ | exact Moderate.self
    | (apply Tame.add <;> size_class) | (apply Tame.mul <;> size_class) | (apply Tame.pow; size_class)
    | (apply Moderate.add <;> size_class) | (apply Tame.mul_moderate <;> size_class)
    | (apply Moderate.mul_tame <;> size_class)
    | (apply BelowK.add <;> size_class) | (apply BelowK.mul <;> size_class) | (apply Moderate.const_pow; size_class)
    | (apply BelowK.pow <;> size_class) | (apply Tame.moderate; size_class) | (apply Moderate.belowK; size_class))

namespace ForLargeK

theorem le (F : ℕ → ℕ → ℕ) (h : BelowK F := by size_class) : ForLargeK fun d C k => F d C ≤ k := ⟨F, h, fun _ _ _ => id⟩

theorem mono (h : ForLargeK P) (imp : ∀ d C k, P d C k → Q d C k) : ForLargeK Q :=
  let ⟨F, hF, h⟩ := h
  ⟨F, hF, fun d C k le => imp d C k (h d C k le)⟩

theorem and : ForLargeK P → ForLargeK Q → ForLargeK fun d C k => P d C k ∧ Q d C k :=
  fun ⟨_, a, ha⟩ ⟨_, b, hb⟩ =>
    ⟨_, a.add b, fun d C k h => ⟨ha d C k ((Nat.le_add_right ..).trans h), hb d C k ((Nat.le_add_left ..).trans h)⟩⟩

/-- What holds for `k` large also holds with `C` replaced by `C 2 ^ O(d)`. -/
theorem comp (h : ForLargeK P) (f : ℕ → ℕ → ℕ) (hf : Moderate f := by size_class) :
    ForLargeK fun d C k => P d (f d C) k :=
  let ⟨F, ⟨_, hg, le⟩, h⟩ := h
  ⟨fun d C => F d (f d C), ⟨_, hg.comp hf, fun d _ => le d _⟩, fun d _ k => h d _ k⟩

theorem exists_base (h : ForLargeK P) : ∃ a, ∀ d C k, 2 ^ ((C + 1) * a ^ (d + 1)) ≤ k → P d C k :=
  let ⟨_, ⟨_, ⟨_, ⟨a, h₁⟩, h₂⟩, h₃⟩, h⟩ := h
  ⟨a, fun d C k le => h d C k <| (h₃ d C).trans <|
    (Nat.pow_le_pow_right two_pos ((h₂ d C).trans (Nat.mul_le_mul_left _ (h₁ d C)))).trans le⟩

theorem succ (h : ForLargeK P) : ForLargeK fun d => P (d + 1) :=
  let ⟨a, h⟩ := h.exists_base
  (le fun d C => 2 ^ ((C + 1) * (a ^ d * a * a))).mono fun d => h (d + 1)

/-- An induction on `d` may multiply `C` by a constant, and add `2 ^ O(d)` to it, at every step. -/
theorem induction {A : ℕ} (zero : ∀ C k, P 0 C k)
    (step : ForLargeK fun d C k => P d (A * (C + 4 ^ d)) k → P (d + 1) C k) : ForLargeK P := by
  obtain ⟨a, step⟩ := step.exists_base
  refine (le fun d C => 2 ^ ((C + 4 ^ d) * (a + (A + 1)) ^ d)).mono fun d => ?_
  induction d with
  | zero => exact fun C k _ => zero C k
  | succ d ih =>
    refine fun C k large => step d C k (le_trans (Nat.pow_le_pow_right two_pos ?_) large)
      (ih _ k (le_trans (Nat.pow_le_pow_right two_pos ?_) large))
    · exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.one_le_pow _ _ four_pos) C) (Nat.pow_le_pow_left (by omega) _)
    · rw [pow_succ' (a + _), ← mul_assoc, pow_succ 4]
      exact Nat.mul_le_mul_right _ (Nat.le.intro (k := (C + 4 ^ d * 4) * a + 3 * 4 ^ d * (A + 1) + C) (by ring))

/-- The quantifier in the paper's words, for a real `C`. -/
theorem exists_const (h : ForLargeK P) :
    ∃ a : ℕ, ∀ (d k : ℕ) (C : ℝ), 1 ≤ d → 1 ≤ C → C * 2 ^ (a * d) ≤ Real.logb 2 k → P d ⌈C⌉₊ k := by
  obtain ⟨a, h⟩ := h.exists_base
  refine ⟨2 + 2 * a, fun d k C hd hC le => h d _ k ?_⟩
  have base : 4 * a ^ (d + 1) ≤ 2 ^ ((2 + 2 * a) * d) :=
    calc 4 * a ^ (d + 1) ≤ 2 ^ 2 * (2 ^ a) ^ (d + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 <| Nat.pos_of_ne_zero fun zero => by
    have : 0 < C * 2 ^ ((2 + 2 * a) * d) := by positivity
    simp only [zero, Nat.cast_zero, Real.logb_zero] at le
    linarith
  have : (((⌈C⌉₊ + 1) * a ^ (d + 1) : ℕ) : ℝ) ≤ Real.logb 2 k :=
    calc _ ≤ C * 4 * (a : ℝ) ^ (d + 1) := by
          push_cast
          gcongr
          linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]
      _ ≤ C * 2 ^ ((2 + 2 * a) * d) := by rw [mul_assoc]; gcongr; exact_mod_cast base
      _ ≤ _ := le
  rw [Real.le_logb_iff_rpow_le one_lt_two pos, Real.rpow_natCast] at this
  exact_mod_cast this

end ForLargeK

/-- To prove a statement for `k` large, assume the listed facts, each of which holds for `k` large. -/
scoped macro "for_large_k " "[" facts:term,+ "]" : tactic => do
  let all ← facts.getElems.pop.foldrM (init := facts.getElems.back!) fun h rest => `(ForLargeK.and $h $rest)
  `(tactic| refine ForLargeK.mono $all ?_)

end ShamirLeakage
