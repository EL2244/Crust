import RigidMatrices.Universal.Network
import RigidMatrices.Universal.Tables

/-!
# Arithmetic and look-ups as constraints

An array of numbers is held in `b` variables, one for each binary digit. Each operation on such arrays takes a number of
constraints that is polynomial in `b`.
-/

noncomputable section

namespace RigidMatrices

open Position Words

/-- The numbers whose `b` digits are held in the stacks `X 0, X 1, …`. -/
def words {μ ν : ℕ} (b : ℕ) (X : ℕ → Stack μ ν) : Words μ ν := fun x => binary b fun t => X t x

/-- The numbers whose digits are held in the unknowns with the addresses `X 0, X 1, …`. -/
abbrev wordsAt {μ ν : ℕ} (b : ℕ) (y : ℕ → Stack μ ν) (X : ℕ → ℕ) : Words μ ν := words b fun t => y (X t)

section

variable {μ ν b n : ℕ} {X Y Z : ℕ → Stack μ ν} {F : Words μ ν}

theorem fit_iff : Fit b F ↔ ∃ X, words b X = F :=
  ⟨fun fit => ⟨fun t x => (F x).testBit t, funext fun x => (Nat.ofBits_testBit _ b).trans (Nat.mod_eq_of_lt (fit x))⟩,
    fun ⟨_, e⟩ _ => e ▸ binary_lt ..⟩

/-- To guess an array of words is to guess the stacks of its digits. -/
theorem exists_fit {P : Words μ ν → Prop} : (∃ F, Fit b F ∧ P F) ↔ ∃ X, P (words b X) := by simp [fit_iff]

/-- The same for a list of arrays. -/
theorem exists_fits {P : (ℕ → Words μ ν) → Prop} :
    (∃ F : ℕ → Words μ ν, (∀ i, Fit b (F i)) ∧ P F) ↔ ∃ X : ℕ → _, P fun i => words b (X i) := by
  refine ⟨fun ⟨F, fit, h⟩ => ?_, fun ⟨X, h⟩ => ⟨_, fun i => fit_iff.2 ⟨_, rfl⟩, h⟩⟩
  choose X e using fun i => fit_iff.1 (fit i)
  exact ⟨X, by simpa only [e] using h⟩

theorem words_inj : words b X = words b Y ↔ ∀ t < b, X t = Y t := by
  simp only [funext_iff, words, binary_inj]
  exact ⟨fun h t lt x => h x t lt, fun h x t lt => h t lt x⟩

/-- Equality with an array of short numbers, digit by digit. -/
theorem words_eq_iff (le : n ≤ b) (fit : Fit n F) :
    words b X = F ↔ (∀ t < n, ∀ x, X t x = (F x).testBit t) ∧ ∀ t < b, n ≤ t → ∀ x, X t x = false := by
  have small {t} (h : n ≤ t) x : F x < 2 ^ t := (fit x).trans_le (Nat.pow_le_pow_right Nat.two_pos h)
  have digits x : words b X x = F x ↔ ∀ t < b, X t x = (F x).testBit t := by
    rw [← binary_eq_mod_iff, Nat.mod_eq_of_lt (small le x), words]
  have high {t} (h : n ≤ t) x := Nat.testBit_lt_two_pow (small h x)
  simp only [funext_iff, digits]
  exact ⟨fun h => ⟨fun t _ x => h x t (by omega), fun t lt le x => (h x t lt).trans (high le x)⟩, fun h x t lt =>
    (Nat.lt_or_ge t n).elim (h.1 t · x) fun le => (h.2 t lt le x).trans (high le x).symm⟩

/-- A sum is checked with one stack of carries for each digit. -/
theorem words_add_iff : words b X + words b Y = words b Z ↔ ∃ carry : ℕ → Stack μ ν, (∀ x, carry 0 x = false) ∧
    (∀ x, carry b x = false) ∧ ∀ t < b, ∀ x, FullAdder (X t x) (Y t x) (carry t x) (Z t x) (carry (t + 1) x) := by
  simp only [funext_iff, Pi.add_apply, words, binary_add_iff]
  refine ⟨fun h => ?_, fun ⟨c, first, last, rules⟩ x => ⟨(c · x), first x, last x, fun t lt => rules t lt x⟩⟩
  choose c first last rules using h
  exact ⟨fun t x => c x t, first, last, fun t lt x => rules x t lt⟩

/-- A product is checked by sums, with the partial results `s i` of Horner's rule. The last of them is zero. -/
theorem words_mul_iff : words b X * words b Y = words b Z ↔
    ∃ s : ℕ → Words μ ν, (∀ i, Fit b (s i)) ∧ s 0 = words b Z ∧ s b + s b = s b ∧ ∀ i < b,
      ∃ double, Fit b double ∧ ∃ part : ℕ → Stack μ ν, (∀ t < b, ∀ x, part t x = (X t x && Y i x)) ∧
        s (i + 1) + s (i + 1) = double ∧ double + words b part = s i := by
  constructor
  · intro e
    choose s le first last steps using fun x => exists_horner (words b X x) b (Y · x)
    have result x : s x 0 = words b Z x := (first x).trans (congrFun e x)
    have fit i x : s x i < 2 ^ b := (le x i).trans_lt (result x ▸ binary_lt ..)
    refine ⟨fun i x => s x i, fit, funext result, funext fun x => by simp [last], fun i lt =>
      ⟨_, fun x => ?_, fun t x => X t x && Y i x, fun _ _ _ => rfl, rfl, funext fun x => ?_⟩⟩ <;> have := steps x i lt
    · have := fit i x
      simp only [Pi.add_apply]
      omega
    · simp only [Pi.add_apply, words, binary_and] at this ⊢
      omega
  · rintro ⟨s, -, first, last, steps⟩
    ext x
    have last : s b x + s b x = s b x := congrFun last x
    rw [← first, horner (s := (s · x)) (a := words b X x) (y := (Y · x)) (b := b) fun i lt => ?_,
      show s b x = 0 by omega]
    · rfl
    obtain ⟨_, -, part, bits, rfl, sum⟩ := steps i lt
    simp only [← sum, Pi.add_apply, words, ← binary_and, binary_inj.2 fun t lt => bits t lt x]
    omega

end

namespace Expressible

variable {Γ : Type} [Context Γ] {p : Γ → Layout} {w v : Γ → ℕ} {X Y Z U : Γ → ℕ → ℕ} (hp : Layout.Known p)
  (hX : Addresses X) (hY : Addresses Y) (hZ : Addresses Z) (hU : Addresses U)
include hp hX

include hY in
theorem words_eq : Expressible (fun γ => (p γ).language) w v fun γ y =>
    wordsAt (p γ).b y (X γ) = wordsAt (p γ).b y (Y γ) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  simp only [words_inj]
  bitwise

/-- The array that is filled with one known number. -/
theorem words_const {c : Γ → ℕ} (hc : Accessible c) (small : ∀ γ, c γ ≤ 2 ^ ((p γ).μ + 2 * (p γ).ν)) :
    Expressible (fun γ => (p γ).language) w v fun γ y => wordsAt (p γ).b y (X γ) = fun _ => c γ := by
  have ⟨_, _, _, _, _, _⟩ := hp
  refine .congr ?_ fun γ _ => words_eq_iff (n := (p γ).μ + 2 * (p γ).ν + 1) (p γ).wide fun _ =>
    (small γ).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  bitwise

/-- The array of the lowest `n` bits of the index. -/
theorem words_index {n : Γ → ℕ} (hn : Accessible n) (small : ∀ γ, n γ ≤ (p γ).μ + 2 * (p γ).ν) :
    Expressible (fun γ => (p γ).language) w v fun γ y => wordsAt (p γ).b y (X γ) = fun x => number x % 2 ^ n γ := by
  have ⟨_, _, _, _, _, _⟩ := hp
  refine .congr (.and (.few_lt hn (Layout.ignorable fun γ _ => by have := small γ; omega) ?_) (by bitwise)) fun γ _ =>
    words_eq_iff ((small γ).trans (p γ).wide.le) fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [Nat.testBit_mod_two_pow, Fin.is_lt, decide_true, Bool.true_and, index_bit_iff]
  bitwise

include hY hZ in
theorem words_add : Expressible (fun γ => (p γ).language) w v fun γ y =>
    wordsAt (p γ).b y (X γ) + wordsAt (p γ).b y (Y γ) = wordsAt (p γ).b y (Z γ) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  simp only [words_add_iff, FullAdder, forall_and]
  bitwise

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible first | apply words_eq | apply words_add)

include hY hZ in
theorem words_mul : Expressible (fun γ => (p γ).language) w v fun γ y =>
    wordsAt (p γ).b y (X γ) * wordsAt (p γ).b y (Y γ) = wordsAt (p γ).b y (Z γ) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  simp only [words_mul_iff, exists_fits, exists_fit]
  bitwise

include hY hZ hU in
/-- Keys and values pass through the network together. -/
theorem lookUp : Expressible (fun γ => (p γ).language) w v fun γ y =>
    LookUp (wordsAt (p γ).b y (X γ)) (wordsAt (p γ).b y (Y γ))
      (wordsAt (p γ).b y (Z γ)) (wordsAt (p γ).b y (U γ)) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  refine (connector hp (X := fun γ t => if t < (p γ).b then X γ t else Y γ (t - (p γ).b))
    (Y := fun γ t => if t < (p γ).b then Z γ t else U γ (t - (p γ).b))
    (by checkable) (by checkable)).congr fun γ y => ?_
  simp only [Position.connector_iff, LookUp, words, binary_inj, funext_iff, strings]
  refine forall_congr' fun x => exists_congr fun z => ⟨fun h t => ?_, fun h => ⟨fun t lt => ?_, fun t lt => ?_⟩⟩
  · split_ifs with lt
    exacts [h.1 t lt, h.2 _ (by omega)]
  · simpa [lt] using h ⟨t, by omega⟩
  · simpa using h ⟨(p γ).b + t, by omega⟩

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible first
  | apply words_mul | apply lookUp | apply words_const | apply words_index)

/-- That the keys of a table increase is checked by a look-up in the table itself. -/
theorem increasing : Expressible (fun γ => (p γ).language) w v fun γ y => Increasing (wordsAt (p γ).b y (X γ)) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  refine .congr ?_ fun γ _ => increasing_iff (p γ).wide.le (fit_iff.2 ⟨_, rfl⟩)
  simp only [exists_fit]
  bitwise

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible apply increasing)

end Expressible

end RigidMatrices
