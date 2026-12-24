import Shared.Complexity.PolyTime.Bridge

/-! # The length in bits of lists, pairs and tables -/

namespace AnyHardCode.Length
open Complexity

variable {X Y : Type} [Coded X] [Coded Y]

theorem nil : codeLength ([] : List X) = 1 := rfl

theorem cons (x : X) (l : List X) : codeLength (x :: l) = codeLength x + codeLength l + 1 := by
  simp only [codeLength_eq, size_enc_cons]

theorem append (l l' : List X) : codeLength (l ++ l') + 1 = codeLength l + codeLength l' := by
  simp only [codeLength_eq, size_enc_append]

theorem concat (l : List X) (x : X) : codeLength (l ++ [x]) = codeLength l + codeLength x + 1 := by
  have := append l [x]
  rw [cons, nil] at this
  omega

theorem flatten_ofFn : ∀ {n : ℕ} {l : Fin n → List X} {k : Fin n → ℕ}, (∀ j, codeLength (l j) ≤ k j + 1) →
    codeLength (List.ofFn l).flatten ≤ ∑ j, k j + 1
  | 0, _, _, _ => by simp [nil]
  | n + 1, l, k, h => by
    have := flatten_ofFn fun j => h j.succ
    have := append (l 0) (List.ofFn fun j : Fin n => l j.succ).flatten
    have := h 0
    rw [List.ofFn_succ, List.flatten_cons, Fin.sum_univ_succ]
    omega

theorem list (l : List X) : codeLength l = (l.map fun x => codeLength x + 1).sum + 1 := by
  simp only [codeLength_eq, size_enc_list]

theorem ofFn {n : ℕ} (f : Fin n → X) : codeLength (List.ofFn f) = ∑ i, (codeLength (f i) + 1) + 1 := by
  rw [list, List.map_ofFn, List.sum_ofFn]
  rfl

theorem list_le {l : List X} {k : ℕ} (h : ∀ x ∈ l, codeLength x ≤ k) : codeLength l ≤ l.length * (k + 1) + 1 := by
  simp only [codeLength_eq] at h ⊢
  exact size_enc_list_le h

theorem pair (x : X) (y : Y) : codeLength (x, y) = codeLength x + codeLength y + 1 := by
  simp only [codeLength_eq]
  rfl

theorem sigma {Z : X → Type} [∀ x, Coded (Z x)] (z : Σ x, Z x) : codeLength z = codeLength z.1 + codeLength z.2 + 1 := by
  simp only [codeLength_eq]
  rfl

theorem inl (x : X) : codeLength (.inl x : X ⊕ Y) = 1 + codeLength x + 1 := pair () x

theorem inr (y : Y) : codeLength (.inr y : X ⊕ Y) = 3 + codeLength y + 1 := pair true y

theorem fin {n : ℕ} (i : Fin n) : codeLength i < 2 * n := by
  have : codeLength i = 2 * i.val + 1 := (codeLength_eq i).trans (size_enc_nat i.val)
  omega

theorem table [Finite X] {f : X → Y} {k : ℕ} (h : ∀ x, codeLength x + codeLength (f x) ≤ k) :
    codeLength f ≤ Nat.card X * (k + 2) + 1 := by
  have : codeLength f ≤ _ := list_le (l := (allOf X).map fun x => (⟨x, f x⟩ : Σ _ : X, Y)) (k := k + 1) fun z hz => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    exact (sigma _).trans_le (Nat.succ_le_succ (h x))
  rwa [List.length_map, length_allOf] at this

/-- Writing each message as a bit string, and then writing down the list of these strings, costs a constant factor. -/
theorem map_encode (l : List X) : codeLength (l.map encode) ≤ 4 * codeLength l := by
  induction l with
  | nil => rw [List.map_nil, nil, nil]; omega
  | cons x l ih =>
    have : codeLength (encode x) ≤ codeLength x * (3 + 1) + 1 := list_le fun b _ => by cases b <;> decide
    rw [List.map_cons, cons, cons]
    omega

end AnyHardCode.Length
