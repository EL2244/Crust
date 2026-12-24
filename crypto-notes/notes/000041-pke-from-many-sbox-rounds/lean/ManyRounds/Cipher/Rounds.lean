import Foundations.Prob.Indist
import ManyRounds.Cipher.Field

/-! # The rounds of the cipher, one at a time

In the proof the cipher has R + 1 rounds, numbered from 0, and all its S-boxes fix the word 0. This loses nothing: every
key is equivalent to such a key followed by the addition of a constant (`Cipher.Normalization`). -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ} {K : Type} [Field K]

/-- An S-box that fixes 0. -/
abbrev SBox (K : Type) [Field K] : Type := {S : Equiv.Perm (Word K) // S 0 = 0}

instance : Inhabited (SBox K) := ⟨⟨Equiv.refl _, rfl⟩⟩

abbrev Layer (D : ℕ) (K : Type) [Field K] : Type := Cell D → SBox K

def substitute (S : Layer D K) (x : State D K) : State D K := fun β => (S β).1 (x β)

@[simp] theorem SBox.map_zero (S : SBox K) : S.1 0 = 0 := S.2

@[simp] theorem substitute_zero (S : Layer D K) : substitute S 0 = 0 := funext fun β => (S β).2

theorem substitute_injective (S : Layer D K) : Injective (substitute S) :=
  fun _ _ h => funext fun β => (S β).1.injective (congrFun h β)

/-- The cell whose half s comes from the column c, and whose other half comes from the column ν. -/
def Cell.fedBy (s : Fin 2) (c ν : Fin D) : Cell D := fun s' => if s' = s then c else ν

theorem other_half_ne (s : Fin 2) : s + 1 ≠ s := by revert s; decide

theorem half_eq_or_other (s s' : Fin 2) : s' = s ∨ s' = s + 1 := by revert s s'; decide

@[simp] theorem Cell.fedBy_self (s : Fin 2) (c ν : Fin D) : Cell.fedBy s c ν s = c := ite_eq_left rfl

@[simp] theorem Cell.fedBy_other (s : Fin 2) (c ν : Fin D) : Cell.fedBy s c ν (s + 1) = ν := ite_eq_right (other_half_ne s)

/-- Two words, or two cells, are equal if they agree in both halves. -/
theorem halves_ext {α : Type} {a b : Fin 2 → α} (s : Fin 2) (h : a s = b s) (h' : a (s + 1) = b (s + 1)) : a = b :=
  funext fun s' => by rcases half_eq_or_other s s' with rfl | rfl <;> assumption

namespace Design
variable (C : Design D u)

/-- The S-boxes of the rounds 0, …, R. -/
abbrev Key (R : ℕ) : Type := Fin (R + 1) → Layer D C.K

def round (j : ℕ) (S : Layer D C.K) (x : State D C.K) : State D C.K := C.mix j (substitute S x)

variable {C}

def Key.layer (key : C.Key R) (j : ℕ) : Layer D C.K := if h : j < R + 1 then key ⟨j, h⟩ else default

/-- The state with which the plaintext p enters round j. -/
def Key.state (key : C.Key R) : ℕ → State D C.K → State D C.K
  | 0, p => p
  | j + 1, p => C.round j (key.layer j) (Key.state key j p)

def Key.encrypt (key : C.Key R) (p : State D C.K) : State D C.K := substitute (key.layer R) (key.state R p)

/-! ## Sizes -/

variable (C)

theorem card_word : Fintype.card (Word C.K) = 4 ^ u := by
  rw [Fintype.card_fun, C.K.card, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]; rfl

theorem card_cell : Fintype.card (Cell D) = D ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem card_state : Fintype.card (State D C.K) = (4 ^ u) ^ D ^ 2 := by
  rw [Fintype.card_fun, C.card_word, card_cell]

/-! ## Columns -/

/-- The cell of the column c, in round j, whose half s comes from the column k. -/
def cell (j : ℕ) (c : Fin D) (s : Fin 2) (k : Fin D) : Cell D := ((C.latin j s).2 (k, c)).choose

@[simp] theorem cell_apply (j : ℕ) (c : Fin D) (s : Fin 2) (k : Fin D) : C.cell j c s k s = k :=
  congrArg Prod.fst ((C.latin j s).2 (k, c)).choose_spec

@[simp] theorem column_cell (j : ℕ) (c : Fin D) (s : Fin 2) (k : Fin D) : C.column j (C.cell j c s k) = c :=
  congrArg Prod.snd ((C.latin j s).2 (k, c)).choose_spec

@[simp] theorem cell_column (j : ℕ) (s : Fin 2) (β : Cell D) : C.cell j (C.column j β) s (β s) = β :=
  (C.latin j s).1 (Prod.ext (C.cell_apply ..) (C.column_cell ..))

theorem cell_injective (j : ℕ) (c : Fin D) (s : Fin 2) : Injective (C.cell j c s) := fun k k' h => by
  simpa using congrFun h s

theorem cells_of_column (j : ℕ) (c : Fin D) (s : Fin 2) :
    univ.filter (fun β => C.column j β = c) = univ.image (C.cell j c s) := by
  ext β
  simp only [mem_filter, mem_univ, true_and, mem_image]
  exact ⟨fun h => ⟨β s, by rw [← h, cell_column]⟩, fun ⟨k, h⟩ => by rw [← h, column_cell]⟩

theorem card_column (j : ℕ) (c : Fin D) : #(univ.filter fun β => C.column j β = c) = D := by
  rw [C.cells_of_column j c 0, card_image_of_injective _ (C.cell_injective j c 0), card_univ, Fintype.card_fin]

/-! ## The linear layer -/

theorem mix_apply (j : ℕ) (y : State D C.K) (β : Cell D) (s : Fin 2) :
    C.mix j y β s = ∑ k, C.matrix j (β s) s (β (s + 1)) k * y (C.cell j (β s) 0 k) s := by
  unfold mix
  rw [C.cells_of_column j (β s) 0, sum_image fun _ _ _ _ h => C.cell_injective j _ 0 h]
  simp only [cell_apply]

theorem mix_add (j : ℕ) (y y' : State D C.K) : C.mix j (y + y') = C.mix j y + C.mix j y' := by
  funext β s
  simp only [mix, Pi.add_apply, mul_add, sum_add_distrib]

@[simp] theorem mix_zero (j : ℕ) : C.mix j 0 = 0 := by
  funext β s
  simp [mix]

/-- A half depends only on the same halves in the column that feeds it. -/
theorem mix_congr {j : ℕ} {y y' : State D C.K} {β : Cell D} {s : Fin 2} (h : ∀ γ, C.column j γ = β s → y γ s = y' γ s) :
    C.mix j y β s = C.mix j y' β s :=
  sum_congr rfl fun γ hγ => by rw [h γ (mem_filter.1 hγ).2]

theorem mix_single (j : ℕ) (γ β : Cell D) (w : Word C.K) (s : Fin 2) :
    C.mix j (Pi.single γ w) β s = if C.column j γ = β s then C.matrix j (β s) s (β (s + 1)) (γ 0) * w s else 0 := by
  unfold mix
  rw [sum_filter, sum_eq_single γ (fun γ' _ h => by simp [Pi.single_eq_of_ne h]) (by simp), Pi.single_eq_same]

/-! ## Rounds -/

@[simp] theorem round_zero (j : ℕ) (S : Layer D C.K) : C.round j S 0 = 0 := by
  rw [round, substitute_zero, mix_zero]

theorem round_congr {j : ℕ} {S : Layer D C.K} {x x' : State D C.K} {β : Cell D} {s : Fin 2}
    (h : ∀ γ, C.column j γ = β s → x γ = x' γ) : C.round j S x β s = C.round j S x' β s :=
  C.mix_congr fun γ hγ => by simp only [substitute, h γ hγ]

/-- A round is additive on states that occupy different cells. -/
theorem round_add {j : ℕ} {S : Layer D C.K} {x x' : State D C.K} (h : ∀ γ, x γ = 0 ∨ x' γ = 0) :
    C.round j S (x + x') = C.round j S x + C.round j S x' := by
  unfold round
  rw [← mix_add]
  congr 1
  funext γ
  rcases h γ with h | h <;> simp [substitute, h]

theorem round_single (j : ℕ) (S : Layer D C.K) (γ β : Cell D) (w : Word C.K) (s : Fin 2) :
    C.round j S (Pi.single γ w) β s =
      if C.column j γ = β s then C.matrix j (β s) s (β (s + 1)) (γ 0) * (S γ).1 w s else 0 := by
  rw [← mix_single, round]
  congr 1
  funext γ'
  by_cases h : γ' = γ
  · subst h; simp [substitute]
  · simp [substitute, Pi.single_eq_of_ne h]

variable {C}

@[simp] theorem Key.state_zero_plaintext (key : C.Key R) (j : ℕ) : key.state j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Key.state, ih, round_zero]

/-- The state at round j depends only on the S-boxes of the earlier rounds. -/
theorem Key.state_congr {key key' : C.Key R} {j : ℕ} (h : ∀ i < j, key.layer i = key'.layer i) :
    key.state j = key'.state j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext p
    rw [Key.state, Key.state, h j (Nat.lt_succ_self j), ih fun i hi => h i (by omega)]

end Design
end ManyRounds
