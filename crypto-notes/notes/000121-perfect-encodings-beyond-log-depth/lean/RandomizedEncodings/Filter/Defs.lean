import Mathlib

/-!
# Filters for powers

Let `z` be a linear form in many variables, acting by multiplication on the functions on a set of points. A filter is a
pair of matrices `A` and `B`, with a weighted list of lines of linear forms. It kills the `l`th power if `B zˡ A = 0`
for each of these forms, and passes it if the weighted sum of the matrices `B zˡ A` is the identity. We want a filter
with many rows and few lines that passes the power `Q - 1` and kills all lower ones.
-/

noncomputable section

namespace RandomizedEncodings

open Finset

/-- The data of Lemma 10.4. The line `y` consists of the linear forms `base y + t • direction y`. -/
structure PowerFilter (F : Type) : Type 1 where
  (Var Point Row Line : Type)
  [fintypeVar : Fintype Var] [fintypePoint : Fintype Point] [fintypeRow : Fintype Row] [fintypeLine : Fintype Line]
  [decidableEqRow : DecidableEq Row]
  point : Point → Var → F
  A : Point → Row → F
  B : Row → Point → F
  base : Line → Var → F
  direction : Line → Var → F
  weight : Line → F → F

namespace PowerFilter

attribute [instance] fintypeVar fintypePoint fintypeRow fintypeLine decidableEqRow

/-- The filter has at most `vars` variables, `2 ^ n` points and `lines` lines, and at least one row for every `loss`
points. -/
structure Within {F : Type} (Φ : PowerFilter F) (vars n loss lines : ℕ) : Prop where
  nonempty : Nonempty Φ.Point
  card_var : Fintype.card Φ.Var ≤ vars
  card_point : Fintype.card Φ.Point ≤ 2 ^ n
  card_row : Fintype.card Φ.Point ≤ loss * Fintype.card Φ.Row
  card_line : Fintype.card Φ.Line ≤ lines

variable {F F' : Type} {vars n loss lines vars' n' loss' lines' : ℕ}

theorem Within.mono {Φ : PowerFilter F} (h : Φ.Within vars n loss lines) (hv : vars ≤ vars') (hn : n ≤ n')
    (hr : loss ≤ loss') (hl : lines ≤ lines') : Φ.Within vars' n' loss' lines' :=
  ⟨h.nonempty, h.card_var.trans hv, h.card_point.trans (Nat.pow_le_pow_right two_pos hn),
    h.card_row.trans (Nat.mul_le_mul_right _ hr), h.card_line.trans hl⟩

variable [Field F] [Field F'] [Fintype F']

/-- The entry `(σ, τ)` of `B zˡ A`, where `z` is the form at the place `t` of the line `y`. -/
def response (Φ : PowerFilter F) (l : ℕ) (y : Φ.Line) (t : F) (σ τ : Φ.Row) : F :=
  ∑ β, Φ.B σ β * Φ.A β τ * (∑ i, (Φ.base y i + t * Φ.direction y i) * Φ.point β i) ^ l

def Kills (Φ : PowerFilter F) (l : ℕ) : Prop := ∀ y t σ τ, Φ.response l y t σ τ = 0

def Passes [Fintype F] (Φ : PowerFilter F) (l : ℕ) : Prop :=
  ∀ σ τ, ∑ y, ∑ t, Φ.weight y t * Φ.response l y t σ τ = if σ = τ then 1 else 0

/-- The filter passes the power `n` and kills all lower ones. -/
structure Selects [Fintype F] (Φ : PowerFilter F) (n : ℕ) : Prop where
  kills : ∀ l < n, Φ.Kills l
  passes : Φ.Passes n

theorem Passes.nonempty_line [Fintype F] {Φ : PowerFilter F} {l : ℕ} (h : Φ.Passes l)
    (size : Φ.Within vars n loss lines) : Nonempty Φ.Line := by
  obtain ⟨σ⟩ := Fintype.card_pos_iff.1
    (Nat.pos_of_mul_pos_left ((Fintype.card_pos_iff.2 size.nonempty).trans_le size.card_row))
  by_contra none
  have := not_nonempty_iff.1 none
  simpa using h σ σ

/-! ## Two filters at once (first paragraph of the proof of Lemma 10.5) -/

/-- The tensor product with a filter over a subfield. Its forms are the products `z z'`. -/
abbrev tensor (Φ : PowerFilter F) (Ψ : PowerFilter F') (f : F' →+* F) : PowerFilter F where
  Var := Φ.Var × Ψ.Var
  Point := Φ.Point × Ψ.Point
  Row := Φ.Row × Ψ.Row
  Line := (Ψ.Line × F') × Φ.Line
  point β i := Φ.point β.1 i.1 * f (Ψ.point β.2 i.2)
  A β τ := Φ.A β.1 τ.1 * f (Ψ.A β.2 τ.2)
  B σ β := Φ.B σ.1 β.1 * f (Ψ.B σ.2 β.2)
  base y i := Φ.base y.2 i.1 * f (Ψ.base y.1.1 i.2 + y.1.2 * Ψ.direction y.1.1 i.2)
  direction y i := Φ.direction y.2 i.1 * f (Ψ.base y.1.1 i.2 + y.1.2 * Ψ.direction y.1.1 i.2)
  weight y t := Φ.weight y.2 t * f (Ψ.weight y.1.1 y.1.2)

theorem sum_prod_eq_mul {α β : Type} [Fintype α] [Fintype β] {u : α → F} {v : β → F} {w : α × β → F}
    (h : ∀ a b, w (a, b) = u a * v b) : ∑ x, w x = (∑ a, u a) * ∑ b, v b := by
  simp only [Fintype.sum_prod_type, h, Finset.sum_mul_sum]

variable {Φ : PowerFilter F} {Ψ : PowerFilter F'} (f : F' →+* F)

theorem response_tensor (l : ℕ) (y : (Ψ.Line × F') × Φ.Line) (t : F) (σ τ : Φ.Row × Ψ.Row) :
    (Φ.tensor Ψ f).response l y t σ τ = Φ.response l y.2 t σ.1 τ.1 * f (Ψ.response l y.1.1 y.1.2 σ.2 τ.2) := by
  rw [response, response, response, map_sum]
  refine sum_prod_eq_mul fun β β' => ?_
  have form : ∑ i, ((Φ.tensor Ψ f).base y i + t * (Φ.tensor Ψ f).direction y i) * (Φ.tensor Ψ f).point (β, β') i =
      (∑ i, (Φ.base y.2 i + t * Φ.direction y.2 i) * Φ.point β i) *
        f (∑ i, (Ψ.base y.1.1 i + y.1.2 * Ψ.direction y.1.1 i) * Ψ.point β' i) := by
    rw [map_sum]
    exact sum_prod_eq_mul fun i i' => by simp only [map_mul, map_add]; ring
  rw [form]
  simp only [map_mul, map_pow, mul_pow]
  ring

theorem Within.tensor (h : Φ.Within vars n loss lines) (h' : Ψ.Within vars' n' loss' lines') :
    (Φ.tensor Ψ f).Within (vars * vars') (n + n') (loss * loss') (lines' * Fintype.card F' * lines) where
  nonempty := ⟨h.nonempty.some, h'.nonempty.some⟩
  card_var := (Fintype.card_prod _ _).trans_le (Nat.mul_le_mul h.card_var h'.card_var)
  card_point := (Fintype.card_prod _ _).trans_le (pow_add 2 n n' ▸ Nat.mul_le_mul h.card_point h'.card_point)
  card_row := by
    show Fintype.card (Φ.Point × Ψ.Point) ≤ _ * Fintype.card (Φ.Row × Ψ.Row)
    rw [Fintype.card_prod, Fintype.card_prod, mul_mul_mul_comm]
    exact Nat.mul_le_mul h.card_row h'.card_row
  card_line := by
    show Fintype.card ((Ψ.Line × F') × Φ.Line) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h'.card_line) h.card_line

/-- Over a field with `q` elements, a positive exponent matters only modulo `q - 1`. -/
theorem response_periodic {l : ℕ} (hl : l ≠ 0) (c : ℕ) : Ψ.response (l + (Fintype.card F' - 1) * c) = Ψ.response l := by
  have periodic (x : F') : x ^ (l + (Fintype.card F' - 1) * c) = x ^ l := by
    by_cases hx : x = 0
    · rw [hx, pow_add, zero_pow hl, zero_mul]
    · rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]
  funext y t σ τ
  simp only [response, periodic]

/-- The first filter kills the multiples of `q - 1`, and the filter over the field with `q` elements kills the rest. -/
theorem selects_tensor [Fintype F] {n : ℕ} (hn : n ≠ 0) (hdvd : Fintype.card F' - 1 ∣ n)
    (kills : ∀ l < n, Fintype.card F' - 1 ∣ l → Φ.Kills l) (passes : Φ.Passes n)
    (hΨ : Ψ.Selects (Fintype.card F' - 1)) : (Φ.tensor Ψ f).Selects n := by
  have hq : 0 < Fintype.card F' - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  refine ⟨fun l hl y t σ τ => ?_, fun σ τ => ?_⟩
  · rw [response_tensor]
    by_cases h : Fintype.card F' - 1 ∣ l
    · rw [kills l hl h, zero_mul]
    · have := response_periodic (Ψ := Ψ) (mt Nat.dvd_of_mod_eq_zero h) (l / (Fintype.card F' - 1))
      rw [Nat.mod_add_div] at this
      rw [this, hΨ.kills _ (Nat.mod_lt _ hq), map_zero, mul_zero]
  · have top : Ψ.response n = Ψ.response (Fintype.card F' - 1) := by
      obtain ⟨_ | c, rfl⟩ := hdvd
      · exact (hn rfl).elim
      · rw [Nat.mul_succ, add_comm, response_periodic hq.ne']
    calc ∑ y, ∑ t, (Φ.tensor Ψ f).weight y t * (Φ.tensor Ψ f).response n y t σ τ
        = f (∑ y : Ψ.Line × F', Ψ.weight y.1 y.2 * Ψ.response n y.1 y.2 σ.2 τ.2) *
            ∑ y, ∑ t, Φ.weight y t * Φ.response n y t σ.1 τ.1 := by
          rw [map_sum]
          refine sum_prod_eq_mul fun y' y => ?_
          rw [mul_sum]
          exact sum_congr rfl fun t _ => by rw [response_tensor]; simp only [map_mul]; ring
      _ = if σ = τ then 1 else 0 := by
          rw [Fintype.sum_prod_type, top, hΨ.passes, passes]
          by_cases h₁ : σ.1 = τ.1 <;> by_cases h₂ : σ.2 = τ.2 <;> simp [Prod.ext_iff, h₁, h₂]

end PowerFilter

end RandomizedEncodings
