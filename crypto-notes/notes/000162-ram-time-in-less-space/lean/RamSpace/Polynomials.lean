import RamSpace.Definitions
import Shared.Algebra.MvPolynomial.Functions

/-!
# Section 4: a block of steps as a polynomial map

We build the map `extend` that adds one block to the history of an epoch, and show that it has low degree. The content of a
fixed cell is a polynomial in the history. Addresses depend on the words that were read, so we sum over all guesses for those
words; within a guess every address is fixed, and the degrees of the tests merely add.

Throughout, the epoch begins after step `τ`, the block begins `m` steps later, and it has `a` steps. Positions in a register are
counted from 0. The paper works in characteristic two; everything here holds over any commutative ring `F`.
-/

namespace RamSpace

open Finset

variable {F : Type} [CommRing F] {w a b : ℕ} (M : Machine w)

theorem Machine.state_succ (i : ℕ) : M.state (i + 1) = M.next (M.state i) (M.memory i (M.raddr (M.state i))) := rfl

theorem Machine.memory_succ (i : ℕ) (α : Word w) :
    M.memory (i + 1) α = if α = M.waddr (M.state (i + 1)) then M.wdata (M.state (i + 1)) else M.memory i α :=
  Function.update_apply (M.memory i) ..

/-- Entry `k` of a table, or zero beyond its end. -/
def entry {β : Type} [Zero β] {n : ℕ} (f : Fin n → β) (k : ℕ) : β := if h : k < n then f ⟨k, h⟩ else 0

@[simp] theorem entry_val {β : Type} [Zero β] {n : ℕ} (f : Fin n → β) (k : Fin n) : entry f k = f k := dite_eq_left k.2

/-! ## Histories -/

/-- A register has room for `b` words, with one scalar for each bit. -/
abbrev Register (F : Type) (b w : ℕ) : Type := Fin b → Fin w → F

/-- A word as a vector of zeros and ones. -/
def vectorOf (s : Word w) (ℓ : Fin w) : F := if s.getLsbD ℓ then 1 else 0

/-- The vector `Y`: the `m` states after step `τ`, padded with zeros. -/
def history (τ m : ℕ) : Register F b w := fun k ℓ => if k < m then vectorOf (M.state (τ + k + 1)) ℓ else 0

theorem entry_history {τ m k : ℕ} (hk : k < m) (hm : m ≤ b) :
    entry (history M τ m : Register F b w) k = vectorOf (M.state (τ + k + 1)) :=
  (dite_eq_left (hk.trans_le hm)).trans (funext fun _ => ite_eq_left hk)

/-! ## The polynomials -/

/-- `eq(Z, s)`: is `Z` the word `s`? -/
def eqTest (Z : Fin w → F) (s : Word w) : F := ∏ ℓ : Fin w, if s.getLsbD ℓ then Z ℓ else 1 - Z ℓ

/-- `H(α, v)`: does the state `Z` write `v` at `α`? -/
def hit (Z : Fin w → F) (α v : Word w) : F := ∑ s : Word w, if α = M.waddr s ∧ M.wdata s = v then eqTest Z s else 0

/-- `N(α)`: does the state `Z` write elsewhere than at `α`? -/
def miss (Z : Fin w → F) (α : Word w) : F := ∑ s : Word w, if α ≠ M.waddr s then eqTest Z s else 0

/-- `Mₖ(α, v)`: does the cell `α`, which held `old` when the epoch began, hold `v` after `k` steps of the history `X`? -/
def memoryTest (X : Register F b w) (old α v : Word w) : (k : ℕ) → F
  | 0 => if old = v then 1 else 0
  | k + 1 => hit M (entry X k) α v + miss M (entry X k) α * memoryTest X old α v k

/-- **Definition 4.2.** A guess is the state at the start of a block and the `a` words that the block reads. -/
abbrev Guess (a w : ℕ) : Type := Fin (a + 1) → Word w

/-- The states `qᵢ` that a guess determines. -/
def guessState (g : Guess a w) : (i : ℕ) → Word w
  | 0 => entry g 0
  | i + 1 => M.next (guessState g i) (entry g (i + 1))

/-- `C₀`: is `q` the state at the start of the block, if `old` was the state when the epoch began? -/
def startTest (m : ℕ) (X : Register F b w) (old q : Word w) : F :=
  if m = 0 then if old = q then 1 else 0 else eqTest (entry X (m - 1)) q

/-- Does the cell `α` hold `v` after `r` steps of the guess? The last write of the guess at `α` decides, if there is one. -/
def readTest (m : ℕ) (X : Register F b w) (g : Guess a w) (old α v : Word w) : (r : ℕ) → F
  | 0 => memoryTest M X old α v m
  | r + 1 =>
    if α = M.waddr (guessState M g (r + 1)) then if M.wdata (guessState M g (r + 1)) = v then 1 else 0
    else readTest m X g old α v r

/-- `C₀ C₁ ⋯ Cₙ`: the tests of the starting state and of the first `n` reads. For `n = a` this is the weight `W_g` of the guess.
The earlier epochs enter only through the constants `M.state τ` and `M.memory τ α`. -/
def weight (τ m : ℕ) (X : Register F b w) (g : Guess a w) : (n : ℕ) → F
  | 0 => startTest m X (M.state τ) (entry g 0)
  | i + 1 =>
    let α := M.raddr (guessState M g i)
    weight τ m X g i * readTest M m X g (M.memory τ α) α (entry g (i + 1)) i

/-- The first `m` words of a register. -/
def firstWords (m : ℕ) (X : Register F b w) : Register F b w := fun k ℓ => if k < m then X k ℓ else 0

/-- The states of a guess, in the places of the block. -/
def blockOf (m : ℕ) (g : Guess a w) : Register F b w :=
  fun k ℓ => if m ≤ k ∧ k < m + a then vectorOf (guessState M g (k + 1 - m)) ℓ else 0

/-- The map `P` of equation (4.3). -/
def extend (a τ m : ℕ) (X : Register F b w) : Register F b w :=
  firstWords m X + ∑ g : Guess a w, weight M τ m X g a • blockOf M m g

theorem extend_apply (τ m : ℕ) (X : Register F b w) (k : Fin b) (ℓ : Fin w) :
    extend M a τ m X k ℓ = firstWords m X k ℓ + ∑ g : Guess a w, weight M τ m X g a * blockOf M m g k ℓ := by
  simp [extend]

/-! ## Their values on the true history -/

section Values

variable {τ m : ℕ}

theorem eqTest_vectorOf (s' s : Word w) : eqTest (vectorOf s') s = if s' = s then (1 : F) else 0 := by
  have bit (ℓ : Fin w) : (if s.getLsbD ℓ then vectorOf s' ℓ else 1 - vectorOf s' ℓ) =
      if s'.getLsbD ℓ = s.getLsbD ℓ then (1 : F) else 0 := by
    rw [vectorOf]
    cases s.getLsbD ℓ <;> cases s'.getLsbD ℓ <;> simp
  simp only [eqTest, bit, Fintype.prod_boole, BitVec.eq_of_getLsbD_eq_iff, Fin.forall_iff]

theorem sum_eqTest_vectorOf (p : Word w → Prop) [DecidablePred p] (s' : Word w) :
    (∑ s, if p s then eqTest (vectorOf s') s else 0) = if p s' then (1 : F) else 0 := by
  rw [sum_eq_single_of_mem s' (mem_univ _) fun s _ ne => by simp [eqTest_vectorOf, ne.symm], eqTest_vectorOf, ite_eq_left rfl]

/-- **Lemma 4.1**, the value. -/
theorem memoryTest_history (hm : m ≤ b) (α v : Word w) : ∀ k ≤ m,
    memoryTest M (history M τ m : Register F b w) (M.memory τ α) α v k = if M.memory (τ + k) α = v then 1 else 0
  | 0, _ => rfl
  | k + 1, hk => by
    rw [memoryTest, memoryTest_history hm α v k (by omega), entry_history M hk hm, hit, miss, sum_eqTest_vectorOf,
      sum_eqTest_vectorOf, ← add_assoc, M.memory_succ]
    by_cases written : α = M.waddr (M.state (τ + k + 1)) <;> simp [written]

/-- The entries of the right guess for the block that begins after step `σ`. -/
def truth (σ : ℕ) : ℕ → Word w
  | 0 => M.state σ
  | i + 1 => M.memory (σ + i) (M.raddr (M.state (σ + i)))

theorem guessState_of_right {g : Guess a w} {σ : ℕ} : ∀ {n}, (∀ i < n + 1, truth M σ i = entry g i) →
    guessState M g n = M.state (σ + n)
  | 0, right => (right 0 one_pos).symm
  | n + 1, right => by
    rw [guessState, guessState_of_right fun i hi => right i (by omega), ← right _ (by omega)]
    rfl

theorem readTest_history (hm : m ≤ b) {g : Guess a w} (α v : Word w) : ∀ {r}, (∀ i < r + 1, truth M (τ + m) i = entry g i) →
    readTest M m (history M τ m : Register F b w) g (M.memory τ α) α v r = if M.memory (τ + m + r) α = v then 1 else 0
  | 0, _ => memoryTest_history M hm α v m le_rfl
  | r + 1, right => by
    rw [readTest, readTest_history hm α v fun i hi => right i (by omega), guessState_of_right M right, ← add_assoc,
      M.memory_succ]
    split <;> rfl

/-- **Lemma 4.3.** The right guess has weight 1. Any other fails the test of its first wrong entry. -/
theorem weight_history (hm : m ≤ b) (g : Guess a w) (n : ℕ) :
    weight M τ m (history M τ m : Register F b w) g n = if ∀ i < n + 1, truth M (τ + m) i = entry g i then 1 else 0 := by
  induction n with
  | zero =>
    cases m with
    | zero => simp [weight, startTest, truth]
    | succ m => simp [weight, startTest, truth, entry_history M m.lt_succ_self hm, eqTest_vectorOf, add_assoc]
  | succ n ih =>
    simp only [weight, ih, Nat.forall_lt_succ_right (n := n + 1)]
    by_cases right : ∀ i < n + 1, truth M (τ + m) i = entry g i
    · rw [ite_eq_left right, readTest_history M hm _ _ right, guessState_of_right M right, one_mul]
      exact if_congr (and_iff_right right).symm rfl rfl
    · rw [ite_eq_right right, zero_mul, ite_eq_right fun h => right h.1]

/-- **Proposition 4.4**, the value: `P` extends the history by one block. -/
theorem extend_history (hm : m ≤ b) : extend M a τ m (history M τ m : Register F b w) = history M τ (m + a) := by
  let right : Guess a w := fun i => truth M (τ + m) i
  have unique (g : Guess a w) : (∀ i < a + 1, truth M (τ + m) i = entry g i) ↔ right = g :=
    ⟨fun h => funext fun i => (h i i.2).trans (entry_val g i), fun h i hi => h ▸ (entry_val right ⟨i, hi⟩).symm⟩
  have states {i} (hi : i ≤ a) : guessState M right i = M.state (τ + m + i) :=
    guessState_of_right M fun j hj => (unique right).2 rfl j (by omega)
  funext k ℓ
  simp only [extend_apply, weight_history M hm, unique, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [firstWords, blockOf, history]
  split_ifs <;> first | omega | simp only [add_zero, zero_add]
  rw [states (by omega), show τ + m + (k + 1 - m) = τ + k + 1 by omega]

end Values

/-! ## Their degrees -/

/-- `f X` is a polynomial of total degree at most `d` in the coordinates of `X`. -/
abbrev DegreeLE (f : Register F b w → F) (d : ℕ) : Prop := HasDegreeLEIn (fun X (i : Fin b × Fin w) => X i.1 i.2) f d

theorem degree_ite {p : Prop} [Decidable p] {f g : Register F b w → F} {d : ℕ} (hf : DegreeLE f d) (hg : DegreeLE g d) :
    DegreeLE (fun X => if p then f X else g X) d := by
  by_cases h : p <;> simpa [h]

theorem degree_coordinate (k : Fin b) (ℓ : Fin w) : DegreeLE (fun X : Register F b w => X k ℓ) 1 := .coord (k, ℓ)

theorem degree_eqTest (k : ℕ) (s : Word w) : DegreeLE (fun X : Register F b w => eqTest (entry X k) s) w := by
  have linear (ℓ) : DegreeLE (fun X : Register F b w => entry X k ℓ) 1 := by
    by_cases h : k < b <;> simp only [entry, h, dite_true, dite_false]
    exacts [degree_coordinate .., .const 0]
  exact (HasDegreeLEIn.prod fun ℓ _ => degree_ite (linear ℓ) (.sub (.const 1) (linear ℓ))).mono (by simp)

/-- **Lemma 4.1**, the degree. -/
theorem degree_memoryTest (old α v : Word w) : ∀ k, DegreeLE (fun X : Register F b w => memoryTest M X old α v k) (k * w)
  | 0 => .const _
  | k + 1 =>
    have hit : DegreeLE (fun X : Register F b w => hit M (entry X k) α v) w :=
      .sum fun s _ => degree_ite (degree_eqTest k s) (.const 0)
    have miss : DegreeLE (fun X : Register F b w => miss M (entry X k) α) w :=
      .sum fun s _ => degree_ite (degree_eqTest k s) (.const 0)
    ((hit.mono (Nat.le_add_right ..)).add (miss.mul (degree_memoryTest old α v k))).mono (le_of_eq (by ring))

theorem degree_readTest (m : ℕ) (g : Guess a w) (old α v : Word w) :
    ∀ r, DegreeLE (fun X : Register F b w => readTest M m X g old α v r) (m * w)
  | 0 => degree_memoryTest M old α v m
  | r + 1 => degree_ite (.const _) (degree_readTest m g old α v r)

theorem degree_weight (τ m : ℕ) (g : Guess a w) :
    ∀ n, DegreeLE (fun X : Register F b w => weight M τ m X g n) (w + n * (m * w))
  | 0 => (degree_ite (.const _) (degree_eqTest ..)).mono (Nat.le_add_right ..)
  | n + 1 => ((degree_weight τ m g n).mul (degree_readTest ..)).mono (le_of_eq (by ring))

/-- **Proposition 4.4**, the degree. -/
theorem degree_extend {τ m : ℕ} (hm : m ≤ b) (k : Fin b) (ℓ : Fin w) :
    DegreeLE (fun X : Register F b w => extend M a τ m X k ℓ) ((a + 1) * b * w) := by
  simp only [extend_apply]
  refine .add ((degree_ite (degree_coordinate k ℓ) (.const 0)).mono (Nat.mul_pos (Nat.mul_pos a.succ_pos k.pos) ℓ.pos))
    (.sum fun g _ => ((degree_weight M τ m g a).mul_const _).mono ?_)
  calc w + a * (m * w) ≤ b * w + a * (b * w) := Nat.add_le_add (Nat.le_mul_of_pos_left w k.pos) (by gcongr)
    _ = (a + 1) * b * w := by ring

end RamSpace
