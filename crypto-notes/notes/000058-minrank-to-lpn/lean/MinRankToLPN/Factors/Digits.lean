import PlainMinRank.Decomposition.Narrow

/-!
# Where a cut can fall

Proposition 7.5 is about a line of index bits, with one noise term of low rank for each place at which the line can be cut. We write six
indices along the line: most of the mode `X`, a column index, the slice index, the exponent `j` of a generator of the field, another
column index, and most of the mode `Y`. This file sorts the cuts by the index in which they fall, as Section 10.2 sorts them into types.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank

variable {X A S B Y H M : Type} {W r w : ℕ}

/-- The family is a product of two thin matrices, and they divide the line in one of five ways. -/
inductive IsCut (r : ℕ) (E : X × A × S × Fin W × B × Y → Matrix H H F2) : Prop
  | first (L : X → Matrix H (Fin r) F2) (R : _ → Matrix (Fin r) H F2) : (∀ m, E m = L m.1 * R m) → IsCut r E
  | column (L : X → A → Matrix H (Fin r) F2) (R : _ → Matrix (Fin r) H F2) : (∀ m, E m = L m.1 m.2.1 * R m.2) → IsCut r E
  | slice (L : X → A → S → Matrix H (Fin r) F2) (R : _ → Matrix (Fin r) H F2) :
    (∀ m, E m = L m.1 m.2.1 m.2.2.1 * R m.2.2) → IsCut r E
  | field (s s' : ℕ) (L : X → A → S → ℕ → B → Matrix H (Fin r) F2) (R : ℕ → B → Y → Matrix (Fin r) H F2) : W = s' * s →
    (∀ x a ℓ j b y, E (x, a, ℓ, j, b, y) = L x a ℓ (j % s) b * R (j / s) b y) → IsCut r E
  | last (L : _ → Matrix H (Fin r) F2) (R : Y → Matrix (Fin r) H F2) : (∀ m, E m = L m * R m.2.2.2.2.2) → IsCut r E

/-- A cut that falls after `k` of the `w` bits of a digit. -/
theorem factors_in_digit {index : M → ℕ} {E : M → Matrix H H F2} {c : ℕ} (h : FactorsAt index (2 ^ c) r E) (a : ℕ) (above : a ≤ c)
    (below : c ≤ a + w) {low : M → ℕ} (lt : ∀ m, low m < 2 ^ a) (digit high : M → ℕ)
    (digits : ∀ m, index m = low m + 2 ^ a * (digit m + 2 ^ w * high m)) :
    ∃ k ≤ w, ∃ (L : ℕ → ℕ → Matrix H (Fin r) F2) (R : ℕ → ℕ → Matrix (Fin r) H F2),
      ∀ m, E m = L (low m) (digit m % 2 ^ k) * R (digit m / 2 ^ k) (high m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le above
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ w by omega)
  obtain ⟨L, R, h⟩ := h.split (fun m => low m + 2 ^ a * (digit m % 2 ^ k)) (fun m => digit m / 2 ^ k + 2 ^ k' * high m)
    (fun m => by rw [digits]; nth_rw 1 [← Nat.mod_add_div (digit m) (2 ^ k)]; ring)
    fun m => by rw [pow_add]; nlinarith [lt m, Nat.mod_lt (digit m) (Nat.two_pow_pos k)]
  exact ⟨k, by omega, fun x y => L (x + 2 ^ a * y), fun x y => R (x + 2 ^ k' * y), h⟩

/-- A digit is written in front of a number. -/
def prepend {α : Type} (f : α ↪ Fin W) (g : M ↪ ℕ) : α × M ↪ ℕ :=
  ⟨fun m => f m.1 + W * g m.2, fun m m' (h : f m.1 + W * g m.2 = f m'.1 + W * g m'.2) => by
    have first : (f m.1 : ℕ) = f m'.1 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f _).2] using congrArg (· % W) h
    exact Prod.ext (f.injective (Fin.ext first)) (g.injective (Nat.eq_of_mul_eq_mul_left (f m.1).pos (by omega)))⟩

theorem prepend_apply {α : Type} (f : α ↪ Fin W) (g : M ↪ ℕ) (m : α × M) : prepend f g m = f m.1 + W * g m.2 := rfl

/-- Six indices of `w` bits can be written on a line so that every cut is of one of the five kinds. -/
theorem exists_line (x : X ↪ Fin (2 ^ w)) (a : A ↪ Fin (2 ^ w)) (ℓ : S ↪ Fin (2 ^ w)) (b : B ↪ Fin (2 ^ w)) (y : Y ↪ Fin (2 ^ w)) :
    ∃ θ : X × A × S × Fin (2 ^ w) × B × Y → Fin (2 ^ (6 * w)), θ.Injective ∧
      ∀ c ≤ 6 * w, ∀ E : _ → Matrix H H F2, FactorsAt Fin.val (2 ^ c) r E → IsCut r fun m => E (θ m) := by
  let t₅ : Y ↪ ℕ := y.trans Fin.valEmbedding
  let t₄ := prepend b t₅
  let t₃ := prepend (.refl (Fin (2 ^ w))) t₄
  let t₂ := prepend ℓ t₃
  let t₁ := prepend a t₂
  let θ := prepend x t₁
  let M := X × A × S × Fin (2 ^ w) × B × Y
  have next {low : M → ℕ} (i : ℕ) (lt : ∀ m, low m < 2 ^ (i * w)) (d : M → Fin (2 ^ w)) (m) :
      low m + 2 ^ (i * w) * d m < 2 ^ ((i + 1) * w) := by
    rw [Nat.succ_mul, pow_add]
    nlinarith [lt m, (d m).2]
  have lt₀ (_ : M) : 0 < 2 ^ (0 * w) := Nat.two_pow_pos _
  have lt₁ := next 0 lt₀ fun m => x m.1
  have lt₂ := next 1 lt₁ fun m => a m.2.1
  have lt₃ := next 2 lt₂ fun m => ℓ m.2.2.1
  have lt₄ := next 3 lt₃ fun m => m.2.2.2.1
  have lt₅ := next 4 lt₄ fun m => b m.2.2.2.2.1
  have value (m : M) : θ m = x m.1 + 2 ^ w * (a m.2.1 + 2 ^ w * (ℓ m.2.2.1 + 2 ^ w * (m.2.2.2.1 +
    2 ^ w * (b m.2.2.2.2.1 + 2 ^ w * (y m.2.2.2.2.2 : ℕ))))) := rfl
  refine ⟨fun m => ⟨θ m, lt_of_eq_of_lt (by rw [value]; ring) (next 5 lt₅ (fun m => y m.2.2.2.2.2) m)⟩,
    fun _ _ h => θ.injective (congrArg Fin.val h), fun c c₆ E ⟨κ, _, L, R, few, h⟩ => ?_⟩
  simp only [h]
  have cut : FactorsAt θ (2 ^ c) r fun m => L (θ m % 2 ^ c) * R (θ m / 2 ^ c) := ⟨κ, _, L, R, few, fun _ => rfl⟩
  by_cases c₁ : c ≤ 1 * w
  · obtain ⟨k, -, L, R, h⟩ := factors_in_digit (w := w) cut (0 * w) (by omega) (by omega) lt₀ (fun m => x m.1) (fun m => t₁ m.2)
      fun m => by simp only [θ, prepend_apply]; ring
    exact .first (fun i => L 0 (x i % 2 ^ k)) _ h
  by_cases c₂ : c ≤ 2 * w
  · obtain ⟨k, -, L, R, h⟩ := factors_in_digit (w := w) cut (1 * w) (by omega) (by omega) lt₁ (fun m => a m.2.1)
      (fun m => t₂ m.2.2) fun m => by simp only [θ, t₁, prepend_apply]; ring
    exact .column (fun i j => L (0 + 2 ^ (0 * w) * x i) (a j % 2 ^ k)) (fun m => R (a m.1 / 2 ^ k) (t₂ m.2)) h
  let low (i : X) (j : A) := 0 + 2 ^ (0 * w) * (x i : ℕ) + 2 ^ (1 * w) * a j
  by_cases c₃ : c ≤ 3 * w
  · obtain ⟨k, -, L, R, h⟩ := factors_in_digit (w := w) cut (2 * w) (by omega) (by omega) lt₂ (fun m => ℓ m.2.2.1)
      (fun m => t₃ m.2.2.2) fun m => by simp only [θ, t₁, t₂, prepend_apply]; ring
    exact .slice (fun i j s => L (low i j) (ℓ s % 2 ^ k)) (fun m => R (ℓ m.1 / 2 ^ k) (t₃ m.2)) h
  by_cases c₄ : c ≤ 4 * w
  · obtain ⟨k, hk, L, R, h⟩ := factors_in_digit (w := w) cut (3 * w) (by omega) (by omega) lt₃ (fun m => m.2.2.2.1)
      (fun m => b m.2.2.2.2.1 + 2 ^ w * y m.2.2.2.2.2) fun m => by rw [value]; ring
    exact .field (2 ^ k) (2 ^ (w - k)) (fun i j s e _ => L (low i j + 2 ^ (2 * w) * ℓ s) e) (fun e i j => R e (t₄ (i, j)))
      (by rw [← pow_add, Nat.sub_add_cancel hk]) fun _ _ _ _ _ _ => h _
  by_cases c₅ : c ≤ 5 * w
  · obtain ⟨k, -, L, R, h⟩ := factors_in_digit (w := w) cut (4 * w) (by omega) (by omega) lt₄ (fun m => b m.2.2.2.2.1)
      (fun m => y m.2.2.2.2.2) fun m => by rw [value]; ring
    exact .field (2 ^ w) 1 (fun i j s e i' => L (low i j + 2 ^ (2 * w) * ℓ s + 2 ^ (3 * w) * e) (b i' % 2 ^ k))
      (fun _ i j => R (b i / 2 ^ k) (y j)) (one_mul _).symm fun _ _ _ j _ _ => by rw [Nat.mod_eq_of_lt j.2]; exact h _
  · obtain ⟨k, -, L, R, h⟩ := factors_in_digit (w := w) cut (5 * w) (by omega) (by omega) lt₅ (fun m => y m.2.2.2.2.2)
      (fun _ => 0) fun m => by rw [value]; ring
    exact .last _ (fun j => R (y j / 2 ^ k) 0) h

end MinRankToLPN.Factors
