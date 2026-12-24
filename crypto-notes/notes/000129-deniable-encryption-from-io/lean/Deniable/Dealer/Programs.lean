import Deniable.Primitives

/-!
# The dealer's two programs (Appendix A)

The program `X` hides an input and an output in a random-looking string, an *explanation*. The program `Z` tests whether its
randomness is an explanation. If so it returns the hidden output, and otherwise it runs `S` on pseudorandom coins.

The matrix `U` is applied here only to the first part of the randomness, which is long enough.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable.Explain
open Complexity Cryptography Filter
open scoped Matrix

/-- An algorithm `S` on strings, with the lengths of its input, its output and its coins, and the length `M` of the paper. -/
structure Shape where
  (input output coins long : Length)
  long_eq : ∀ n, long n = input n + output n + coins n + 3 * n
  S : Algorithm (fun n => Str (input n) × Str (coins n)) fun n => Str (output n)

/-- What an explanation hides: an input, an output and a tag. -/
abbrev Shape.Payload (P : Shape) (n : ℕ) : Type := Str (P.input n) × Str (P.output n) × Tag n

abbrev Shape.Randomness (P : Shape) (n : ℕ) : Type := Str (P.long n) × P.Payload n

abbrev Shape.Hash (P : Shape) (n : ℕ) : Type := Matrix (Fin (P.coins n)) (Fin (P.long n)) F2

/-- The generator and the three pseudorandom functions. -/
structure Parts extends Shape where
  {K₁ K₂ K₃ : KeySpace}
  G : Generator Tag
  F₁ : PuncturablePRF (fun n => Str (input n) × toShape.Randomness n) (fun n => Str (coins n)) K₁
  F₂ : PuncturablePRF toShape.Payload (fun n => Str (long n)) K₂
  F₃ : PuncturablePRF (fun n => Str (long n)) toShape.Payload K₃

namespace Parts
variable (P : Parts) {n : ℕ}

/-- The dealer's usual output. -/
def fresh (U : P.Hash n) (κ₁ : P.K₁.Key n) (v : Str (P.input n)) (ρ : P.Randomness n) : Str (P.output n) :=
  P.S (v, P.F₁.eval (κ₁, v, ρ) + U *ᵥ ρ.1)

/-- The randomness that begins with `η₁` and hides `π`. -/
def hide (κ₃ : P.K₃.Key n) (π : P.Payload n) (η₁ : Str (P.long n)) : P.Randomness n := (η₁, P.F₃.eval (κ₃, η₁) + π)

/-- The program `X`. -/
def explainer : P.K₂.Key n × P.K₃.Key n → Str (P.input n) × Str (P.output n) × Seed n → P.Randomness n
  | (κ₂, κ₃), (v, o, ω) => P.hide κ₃ (v, o, P.G ω) (P.F₂.eval (κ₂, v, o, P.G ω))

/-- The program `Z`. Its variant has a payload `π'` and two strings wired in. It treats both strings as explanations of that
payload, and accepts no other. -/
def dealer : P.Hash n × P.K₁.Key n × P.K₂.Key n × P.K₃.Key n × Option (P.Payload n × P.Randomness n × P.Randomness n) →
    Str (P.input n) × P.Randomness n → Str (P.output n)
  | (U, κ₁, κ₂, κ₃, wired), (v, ρ) =>
    let π := ρ.2 - P.F₃.eval (κ₃, ρ.1)
    wired.elim (if π.1 = v ∧ ρ.1 = P.F₂.eval (κ₂, π) then π.2.1 else P.fresh U κ₁ v ρ) fun (π', η, η') =>
      if π'.1 = v ∧ (ρ = η ∨ ρ = η') then π'.2.1
      else if π ≠ π' ∧ π.1 = v ∧ ρ.1 = P.F₂.eval (κ₂, π) then π.2.1 else P.fresh U κ₁ v ρ

section RunningTimes
variable {α : Type} {e : α → Tree} {n : α → ℕ}

@[ptime] theorem fresh_time {U : ∀ a, P.Hash (n a)} {κ₁ : ∀ a, P.K₁.Key (n a)} {v : ∀ a, Str (P.input (n a))}
    {ρ : ∀ a, P.Randomness (n a)} (_ : PTime e n) (_ : PTime e U) (_ : PTime e κ₁) (_ : PTime e v) (_ : PTime e ρ) :
    PTime e fun a => P.fresh (U a) (κ₁ a) (v a) (ρ a) := by
  polytime

@[ptime] theorem hide_time {κ₃ : ∀ a, P.K₃.Key (n a)} {π : ∀ a, P.Payload (n a)} {η₁ : ∀ a, Str (P.long (n a))} (_ : PTime e n)
    (_ : PTime e κ₃) (_ : PTime e π) (_ : PTime e η₁) : PTime e fun a => P.hide (κ₃ a) (π a) (η₁ a) := by
  polytime

theorem explainer_time : PTime (ext enc fun n => (P.K₂.Key n × P.K₃.Key n) × Str (P.input n) × Str (P.output n) × Seed n)
    fun p => P.explainer p.2.1 p.2.2 := by
  simp only [explainer]
  ptime

theorem dealer_time : PTime (ext enc fun n => (P.Hash n × P.K₁.Key n × P.K₂.Key n × P.K₃.Key n ×
    Option (P.Payload n × P.Randomness n × P.Randomness n)) × Str (P.input n) × P.Randomness n) fun p => P.dealer p.2.1 p.2.2 := by
  simp only [dealer]
  ptime [PTime.sub']

end RunningTimes

variable (U : P.Hash n) (κ₁ : P.K₁.Key n) (κ₂ : P.K₂.Key n) (κ₃ : P.K₃.Key n)

/-- A payload has only one explanation, which may as well be wired in. -/
theorem dealer_wire_explanation (π : P.Payload n) (x : Str (P.input n) × P.Randomness n) :
    P.dealer (U, κ₁, κ₂, κ₃, none) x =
      P.dealer (U, κ₁, κ₂, κ₃, some (π, P.hide κ₃ π (P.F₂.eval (κ₂, π)), P.hide κ₃ π (P.F₂.eval (κ₂, π)))) x := by
  obtain ⟨v, ρ⟩ := x
  have unique : ρ = P.hide κ₃ π (P.F₂.eval (κ₂, π)) ↔ ρ.1 = P.F₂.eval (κ₂, π) ∧ ρ.2 - P.F₃.eval (κ₃, ρ.1) = π :=
    Prod.ext_iff.trans (and_congr_right fun (h : ρ.1 = P.F₂.eval (κ₂, π)) => by rw [sub_eq_iff_eq_add', h]; rfl)
  simp only [dealer, Option.elim, or_self, unique]
  by_cases h : ρ.2 - P.F₃.eval (κ₃, ρ.1) = π <;> simp [h]

/-- Randomness that explains nothing may be wired in with its usual output. -/
theorem dealer_wire_ordinary (v : Str (P.input n)) (t : Tag n) {ρ : P.Randomness n} (η : P.Randomness n)
    (outside : ¬∃ π, ρ.1 = P.F₂.eval (κ₂, π)) (x : Str (P.input n) × P.Randomness n) :
    P.dealer (U, κ₁, κ₂, κ₃, some ((v, P.fresh U κ₁ v ρ, t), η, η)) x =
      P.dealer (U, κ₁, κ₂, κ₃, some ((v, P.fresh U κ₁ v ρ, t), ρ, η)) x := by
  obtain ⟨v', ρ'⟩ := x
  by_cases h : v = v' ∧ ρ' = ρ
  · obtain ⟨rfl, rfl⟩ := h
    simp [dealer, not_exists.1 outside]
  · simp only [dealer, Option.elim, and_or_left, h, or_self, false_or]

end Parts

/-- Obfuscators for the two programs. -/
structure Programs extends Parts where
  {sizeX sizeZ : Length}
  X : Obfuscator @toParts.explainer sizeX
  Z : Obfuscator @toParts.dealer sizeZ

theorem exists_programs (h : Assumptions) (shape : Shape) : ∃ P : Programs, P.toShape = shape := by
  obtain ⟨G⟩ := h.generator Tag
  obtain ⟨_, ⟨F₁⟩⟩ := h.puncturable (fun n => Str (shape.input n) × shape.Randomness n) fun n => Str (shape.coins n)
  obtain ⟨_, ⟨F₂⟩⟩ := h.puncturable shape.Payload fun n => Str (shape.long n)
  obtain ⟨_, ⟨F₃⟩⟩ := h.puncturable (fun n => Str (shape.long n)) shape.Payload
  obtain ⟨P, rfl⟩ : ∃ P : Parts, P.toShape = shape := ⟨⟨shape, G, F₁, F₂, F₃⟩, rfl⟩
  obtain ⟨_, ⟨X⟩⟩ := h.obfuscator @P.explainer (writable fun _ => 0) (writable fun _ => 0) P.explainer_time
  obtain ⟨_, ⟨Z⟩⟩ := h.obfuscator @P.dealer (writable fun _ => 0) (writable fun _ => 0) P.dealer_time
  exact ⟨⟨P, X, Z⟩, rfl⟩

end Deniable.Explain
