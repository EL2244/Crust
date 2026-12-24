import FeistelBeyondBirthday.Networks

/-! # The words of a contracting network (Section 9.1)

A plaintext generates a sequence of words `z₀, z₁, …`. Its state before round `h` is `z_h, …, z_(h+n)`, and the last `n` of these
words are the input of the round. Any `n + 1` consecutive words determine the plaintext. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function

abbrev Block (G : Type) (n : ℕ) := Fin (n + 1) → G
abbrev Table (G : Type) (n : ℕ) := (Fin n → G) → G

variable {G : Type} [AddCommGroup G] {n r h h' i j : ℕ} {key key' : Fin r → Table G n} {x x' : Block G n}

/-- The state of a plaintext before round `h`. -/
def state (key : Fin r → Table G n) (h : ℕ) : Perm (Block G n) := firstRounds contractingRound key h

/-- The entry that a plaintext reads in round `h`. -/
def input (key : Fin r → Table G n) (h : ℕ) (x : Block G n) : Fin n → G := Fin.tail (state key h x)

/-- The same, for a plaintext that is named by its state `y` before round `i`. -/
def inputFrom (key : Fin r → Table G n) (i h : ℕ) (y : Block G n) : Fin n → G := input key h ((state key i)⁻¹ y)

/-- **The peeling property** (Definition 9.4). In every set of at most `D` plaintexts, some member is alone for `n` consecutive
rounds among the first `ℓ`. -/
def Peels (ℓ D : ℕ) (key : Fin r → Table G n) : Prop :=
  ∀ T : Finset (Block G n), T.Nonempty → #T ≤ D →
    ∃ x ∈ T, ∃ h, h + n ≤ ℓ ∧ ∀ j ∈ Ico h (h + n), ∀ x' ∈ T, x' ≠ x → input key j x' ≠ input key j x

/-! ## One round after another -/

theorem state_succ (hr : h < r) (x : Block G n) :
    state key (h + 1) x = Fin.snoc (input key h x) (state key h x 0 + key ⟨h, hr⟩ (input key h x)) := by
  rw [state, firstRounds_succ _ _ hr]; rfl

theorem init_state_succ (hr : h < r) (x : Block G n) : Fin.init (state key (h + 1) x) = input key h x := by
  rw [state_succ hr, Fin.init_snoc]

theorem state_succ_last (hr : h < r) (x : Block G n) :
    state key (h + 1) x (Fin.last n) = state key h x 0 + key ⟨h, hr⟩ (input key h x) := by
  rw [state_succ hr, Fin.snoc_last]

/-- Word `a` of the state before round `h` depends only on `h + a`. -/
theorem state_shift {a a' : Fin (n + 1)} (hr : h ≤ r) (hr' : h' ≤ r) (e : h + a = h' + a') (x : Block G n) :
    state key h x a = state key h' x a' := by
  wlog le : h ≤ h' generalizing h h' a a'
  · exact (this hr' hr e.symm (by omega)).symm
  induction h', le using Nat.le_induction generalizing a' with
  | base => rw [show a = a' by omega]
  | succ h' le ih =>
    have lt : a'.val < n := by omega
    rw [ih (a' := (⟨a', lt⟩ : Fin n).succ) (by omega) (by simp; omega)]
    exact (congrFun (init_state_succ hr' x) ⟨a', lt⟩).symm

/-- Plaintexts that collide in round `h` share the words `z_(h+1), …, z_(h+n)`. -/
theorem state_eq_of_collide (collide : input key h x = input key h x') (hr : h ≤ r) (hr' : h' ≤ r) (a : Fin (n + 1))
    (lo : h < h' + a) (hi : h' + a ≤ h + n) : state key h' x a = state key h' x' a := by
  have shift := state_shift (key := key) (a := (⟨h' + a - h - 1, by omega⟩ : Fin n).succ) (a' := a) hr hr' (by simp; omega)
  rw [← shift, ← shift]
  exact congrFun collide _

/-- Two different plaintexts cannot collide twice within `n` rounds. -/
theorem eq_of_collide_twice (first : input key h x = input key h x') (second : input key j x = input key j x') (lt : h < j)
    (near : j ≤ h + n) (hr : j ≤ r) : x = x' := by
  refine (state key j).injective (funext fun a => ?_)
  by_cases ha : a.val = 0
  · exact state_eq_of_collide first (by omega) hr a (by omega) (by omega)
  · exact state_eq_of_collide second hr hr a (by omega) (by omega)

/-- An entry fixes all but one word of the state, so few plaintexts can share it. -/
theorem card_inputFrom_eq_le [Fintype G] [DecidableEq G] (key : Fin r → Table G n) (i h : ℕ) (u : Fin n → G) :
    #{y | inputFrom key i h y = u} ≤ Fintype.card G := by
  refine card_le_card_of_injOn (t := univ) (fun y => state key h ((state key i)⁻¹ y) 0) (fun _ _ => by simp) fun y hy y' hy' e => ?_
  have tail : inputFrom key i h y = inputFrom key i h y' := (mem_filter.1 hy).2.trans (mem_filter.1 hy').2.symm
  exact (state key i)⁻¹.injective ((state key h).injective (funext (Fin.cases e (congrFun tail))))

/-! ## What depends on which tables -/

/-- A plaintext is affected only by the entries that it reads. -/
theorem state_apply_congr (same : ∀ j : Fin r, key' j (input key j x) = key j (input key j x)) (hr : h ≤ r) :
    state key' h x = state key h x := by
  induction h with
  | zero => rfl
  | succ h ih => rw [state_succ hr, state_succ hr, ← same ⟨h, hr⟩, input, ih (by omega)]; rfl

theorem input_congr (same : ∀ j : Fin r, j.val < h → key j = key' j) : input key h = input key' h := by
  unfold input state
  rw [firstRounds_congr _ same]

/-- To go from one state to another, forwards or backwards, takes only the tables in between. -/
theorem state_mul_inv_congr (same : ∀ j : Fin r, min i h ≤ j.val → j.val < max i h → key j = key' j) :
    state key h * (state key i)⁻¹ = state key' h * (state key' i)⁻¹ := by
  wlog le : i ≤ h generalizing i h
  · simpa using congrArg (·⁻¹) (this (i := h) (h := i) (fun j _ _ => same j (by omega) (by omega)) (by omega))
  induction h, le using Nat.le_induction with
  | base => simp
  | succ h le ih =>
    have ih := ih fun j _ _ => same j (by omega) (by omega)
    simp only [state, firstRounds, mul_assoc] at ih ⊢
    rw [ih]
    split_ifs with hr
    · rw [same ⟨h, hr⟩ (by simp; omega) (by simp)]
    · rfl

theorem dependsOn_peels (ℓ D : ℕ) : DependsOn (Peels (G := G) (n := n) ℓ D) {j : Fin r | j.val < ℓ} := fun key key' same => by
  refine propext (forall₃_congr fun T _ _ => exists_congr fun x => and_congr_right' (exists_congr fun h =>
    and_congr_right fun hℓ => forall₂_congr fun j hj => ?_))
  rw [input_congr fun i hi => same i (hi.trans ((mem_Ico.1 hj).2.trans_le hℓ))]

end FeistelBeyondBirthday.Contracting
