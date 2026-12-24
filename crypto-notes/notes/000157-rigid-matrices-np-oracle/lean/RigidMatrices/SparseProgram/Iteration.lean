import RigidMatrices.SparseProgram.Computes

/-!
# Repeating a small gain

If any `29 D` values can be computed from `28 D`, then any number of values can be computed from `O(D)`. The sizes of
the stages form a geometric series, so the whole program has a constant number of instructions for each value.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset

variable {V : Type} [AddCommMonoid V]

/-- Any `W` members of `A` are computed from `W'` members of `A'`. -/
def Shrinks (ops : Set (V → V)) (allowed : Set V) (A : Set V) (W : ℕ) (A' : Set V) (W' size depth : ℕ) : Prop :=
  ∀ outputs : Finset V, #outputs ≤ W → (∀ x ∈ outputs, x ∈ A) →
    ∃ inputs : Finset V, #inputs ≤ W' ∧ (∀ x ∈ inputs, x ∈ A') ∧ Computes ops allowed inputs outputs size depth

namespace Shrinks

variable {ops : Set (V → V)} {U A A' A'' : Set V} {W W' W'' X X' D size size' depth depth' : ℕ}

theorem mono (h : Shrinks ops U A W A' W' size depth) (hW : X ≤ W) (hW' : W' ≤ X') (hsize : size ≤ size')
    (hdepth : depth ≤ depth') : Shrinks ops U A X A' X' size' depth' := fun S card mem =>
  (h S (card.trans hW) mem).imp fun _ h => ⟨h.1.trans hW', h.2.1, h.2.2.mono hsize hdepth⟩

theorem inputs (h : Shrinks ops U A W A' W' size depth) (sub : A' ⊆ A'') : Shrinks ops U A W A'' W' size depth :=
  fun S card mem => (h S card mem).imp fun _ h => ⟨h.1, fun x hx => sub (h.2.1 x hx), h.2.2⟩

theorem trans (h : Shrinks ops U A W A' W' size depth) (h' : Shrinks ops U A' W' A'' W'' size' depth') :
    Shrinks ops U A W A'' W'' (size' + size) (depth' + depth) := fun S card mem =>
  let ⟨S', card', mem', computes⟩ := h S card mem
  (h' S' card' mem').imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans computes⟩

/-- Batches are handled side by side. -/
theorem batches (h : Shrinks ops U A W A' W' size depth) (k : ℕ) :
    Shrinks ops U A (k * W) A' (k * W') (k * size) depth := by
  classical
  induction k with
  | zero =>
    intro S card _
    obtain rfl : S = ∅ := card_eq_zero.1 (by omega)
    exact ⟨∅, by simp, by simp, .of_subset subset_rfl⟩
  | succ k ih =>
    intro S card mem
    simp only [Nat.succ_mul] at card ⊢
    obtain ⟨batch, sub, full⟩ := exists_subset_card_eq (min_le_right W #S)
    have := card_sdiff_add_card_eq_card sub
    obtain ⟨T, cardT, memT, first⟩ := ih (S \ batch) (by omega) fun x hx => mem x (mem_sdiff.1 hx).1
    obtain ⟨T', cardT', memT', last⟩ := h batch (by omega) fun x hx => mem x (sub hx)
    refine ⟨T ∪ T', (card_union_le ..).trans (by omega), fun x hx => (mem_union.1 hx).elim (memT x) (memT' x), ?_⟩
    rw [← sdiff_union_of_subset sub, coe_union, coe_union]
    exact (first.relax subset_rfl subset_rfl Set.subset_union_left subset_rfl).union
      (last.relax subset_rfl subset_rfl Set.subset_union_right subset_rfl)

/-- `n` stages, in which the values pass through the classes `A 0, …, A n`. -/
theorem iterate {A : ℕ → Set V} {n x : ℕ}
    (stage : ∀ i < n, Shrinks ops U (A i) (29 * D) (A (i + 1)) (28 * D) size depth)
    (enough : x * 28 ^ n < 29 ^ n) :
    Shrinks ops U (A 0) ((60 + x) * (29 * D)) (A n) (60 * (29 * D)) ((60 * n + 29 * x) * size) (n * depth) := by
  induction n generalizing A x with
  | zero =>
    obtain rfl : x = 0 := by omega
    exact fun S card mem => ⟨S, card, mem, .of_subset subset_rfl⟩
  | succ n ih =>
    have rest := ih (A := fun i => A (i + 1)) (x := 28 * x / 29) (fun i lt => stage (i + 1) (by omega)) <| by
      have := Nat.mul_le_mul_right (28 ^ n) (Nat.div_mul_le_self (28 * x) 29)
      rw [pow_succ, pow_succ] at enough
      nlinarith
    refine ((((stage 0 n.succ_pos).batches (60 + x)).mono le_rfl ?_ le_rfl le_rfl).trans rest).mono le_rfl le_rfl ?_
      (Nat.succ_mul ..).ge
    · simp only [← mul_assoc]
      exact Nat.mul_le_mul_right D (by omega)
    · rw [← add_mul]
      exact Nat.mul_le_mul_right size (by omega)

/-- Twenty stages halve the number of values, so `20 w` stages serve for `2 ^ w` of them. -/
theorem repeated {A : ℕ → Set V} {w t C : ℕ}
    (stage : ∀ i < 20 * w, Shrinks ops U (A i) (29 * D) (A (i + 1)) (28 * D) (C * t) depth) (pos : 0 < t) (le : t ≤ D)
    (few : W < 2 ^ w) :
    Shrinks ops U (A 0) W (A (20 * w)) (60 * (29 * D)) (C * (60 * (20 * w * t) + 29 * W)) (20 * w * depth) := by
  have enough : W / t * 28 ^ (20 * w) < 29 ^ (20 * w) :=
    calc _ < 2 ^ w * 28 ^ (20 * w) := Nat.mul_lt_mul_of_pos_right ((Nat.div_le_self ..).trans_lt few) (by positivity)
      _ ≤ _ := by rw [pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) w
  refine (iterate stage enough).mono ?_ le_rfl ?_ le_rfl
  · calc W ≤ (W / t + 1) * t := by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add pos).le
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  · have floor := Nat.div_mul_le_self W t
    calc _ = C * (60 * (20 * w * t) + 29 * (W / t * t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left C (by omega)

end Shrinks

end RigidMatrices.SparseProgram
