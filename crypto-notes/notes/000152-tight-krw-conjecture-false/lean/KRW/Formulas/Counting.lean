import KRW.Formulas.Functions
import Shared.Probability.Uniform
import Shared.Complexity.Boolean.Counting

/-!
# Counting formulas (Fact 8.1(e))

A formula is a circuit, and there are few small circuits. That loses nothing at the sizes that are needed here.
-/

noncomputable section

namespace KRW

open Complexity Filter Finset

variable {ι : Type}

namespace BinaryFormula

/-- A De Morgan formula is a formula over the full binary basis. -/
theorem exists_of_deMorgan (F : DeMorganFormula ι) : ∃ B : BinaryFormula ι, B.eval = F.eval ∧ B.size = F.size := by
  induction F with
  | const b => exact ⟨.const b, rfl, rfl⟩
  | lit i b => exact ⟨.lit i b, rfl, rfl⟩
  | and F G hF hG =>
    obtain ⟨⟨A, eA, sA⟩, B, eB, sB⟩ := And.intro hF hG
    exact ⟨.gate and A B, funext fun x => by rw [eval, eA, eB]; rfl, by rw [size, sA, sB]; rfl⟩
  | or F G hF hG =>
    obtain ⟨⟨A, eA, sA⟩, B, eB, sB⟩ := And.intro hF hG
    exact ⟨.gate or A B, funext fun x => by rw [eval, eA, eB]; rfl, by rw [size, sA, sB]; rfl⟩

private theorem eval_of_size_zero {F : BinaryFormula ι} (h : F.size = 0) (x : ι → Bool) : F.eval x = F.eval default := by
  induction F with
  | const b => rfl
  | lit i b => cases h
  | gate op F G hF hG =>
    rw [size] at h
    rw [eval, eval, hF (by omega), hG (by omega)]

/-- A gate with a constant argument is absorbed into the function `φ` that is applied to its result. -/
private theorem inSize (F : BinaryFormula ι) (φ : Bool → Bool) : InSize .binary (fun x => φ (F.eval x)) (2 * F.size - 1) := by
  induction F generalizing φ with
  | const b => exact .const (φ b)
  | lit i b => exact InSize.op (fun a _ => φ (a == b)) (.input (s := 0) i) (.input (s := 0) i)
  | gate op F G hF hG =>
    rw [size]
    by_cases left : F.size = 0
    · exact ((hG fun b => φ (op (F.eval default) b)).mono (by omega)).congr fun x => by rw [eval, eval_of_size_zero left]
    by_cases right : G.size = 0
    · exact ((hF fun a => φ (op a (G.eval default))).mono (by omega)).congr fun x => by rw [eval, eval_of_size_zero right]
    exact (InSize.op (fun a b => φ (op a b)) (hF id) (hG id)).mono (by omega)

/-- A family of distinct functions, all of which have small formulas, is small. -/
theorem card_le [Fintype ι] {Θ : Type} {A : Finset Θ} {g : Θ → BoolFn ι} {s : ℕ} (distinct : g.Injective)
    (small : ∀ θ ∈ A, ∃ F : BinaryFormula ι, F.eval = g θ ∧ F.size ≤ s) :
    #A ≤ (4 * (Fintype.card ι + 2 + 2 * s)) ^ (2 * (2 * s) + 1) := by
  obtain ⟨B, card, mem⟩ := exists_finset_inSize ι (2 * s)
  refine (card_le_card_of_injOn g (fun θ hθ => ?_) distinct.injOn).trans card
  obtain ⟨F, e, size⟩ := small θ hθ
  exact e ▸ mem F.eval ((F.inSize id).mono (by omega))

end BinaryFormula

/-- Few functions have a measure that is `log m + 5` below `m`. -/
theorem card_cheap_le (M : Measure) {m r : ℕ} (hm : 1 ≤ m) (hr : r + 5 + lg m ≤ m) {A : Finset (BoolFn (Fin m))}
    (cheap : ∀ f ∈ A, M.of f ≤ r) : #A * 2 ^ m ≤ 2 ^ 2 ^ m := by
  have count := BinaryFormula.card_le (A := A) (s := 2 ^ r) Function.injective_id fun f hf => by
    obtain ⟨F, eF, cost⟩ := M.exists_cost_eq f
    obtain ⟨B, eB, size⟩ := BinaryFormula.exists_of_deMorgan F
    exact ⟨B, eB.trans eF, size.le.trans (lg_le_natCast_iff.1 ((M.lg_size_le_cost F).trans (cost.le.trans (cheap f hf))))⟩
  have room : 2 ^ (r + 5) * m ≤ 2 ^ m := lg_le_natCast_iff.1 ((lg_mul_le _ _).trans (by simpa using hr))
  rw [pow_add, mul_right_comm] at room
  have h1 : m ≤ 2 ^ r * m := Nat.le_mul_of_pos_left m (Nat.two_pow_pos r)
  have h2 : 2 ^ r ≤ 2 ^ r * m := Nat.le_mul_of_pos_right _ hm
  calc #A * 2 ^ m ≤ (2 ^ m) ^ (2 * (2 * 2 ^ r) + 1) * 2 ^ m :=
        Nat.mul_le_mul_right _ (count.trans (Nat.pow_le_pow_left (by rw [Fintype.card_fin]; omega) _))
    _ ≤ 2 ^ 2 ^ m := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by linarith)

/-- A random function on `m` bits has measure at least `m - o(m)`. -/
theorem forRandom_le_of (M : Measure) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ForRandom m fun f => (1 - ε) * m ≤ M.of f := by
  filter_upwards [eventually_ge_atTop 2, eventually_lg_le hε 7, eventually_lg_le one_pos 7] with m hm small le
  have one := one_le_lg hm
  have few := card_cheap_le M (m := m) (r := ⌈m - 7 * lg m⌉₊) (A := {f | ¬ (1 - ε) * m ≤ M.of f}) (by omega)
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ m - 7 * lg m by linarith)])
    fun f hf => by linarith [not_le.1 (mem_filter.1 hf).2, Nat.le_ceil (m - 7 * lg m)]
  have rare : (unif (BoolFn (Fin m))).pr (fun f => ¬ (1 - ε) * m ≤ M.of f) ≤ 1 / 2 ^ m := by
    rw [pr_unif, show Fintype.card (BoolFn (Fin m)) = 2 ^ 2 ^ m by simp, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast few
  rw [Law.pr_not] at rare
  unfold ForRandom
  linarith

theorem ForRandom.exists {m : ℕ} {P : BoolFn (Fin m) → Prop} (h : ForRandom m P) (hm : 1 ≤ m) : ∃ f, P f :=
  Law.exists_of_pr_pos _ (lt_of_lt_of_le (sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))) h)

theorem exists_le_of (M : Measure) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ f : BoolFn (Fin m), (1 - ε) * m ≤ M.of f := by
  filter_upwards [forRandom_le_of M hε, eventually_ge_atTop 1] with m h hm using h.exists hm

end KRW
