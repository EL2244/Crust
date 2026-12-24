import NoAdvice.Method.Coins
import ThreeXors.Background.Library

/-! # Codes of exponential size

A parameter whose tables have n coordinates has a code of size 2^O(n). Whatever is polynomial in the code is then at
most 2^(kn) for a constant k, so that sizes at different scales can be compared by their exponents. -/

open scoped Classical

namespace NoAdvice
open Pke Unif

variable {α : Type} {e e₁ : α → Unif.Tree} {n n₁ N : α → ℕ}

/-- The code has size 2^O(n). -/
def ExpSize (e : α → Unif.Tree) (n : α → ℕ) : Prop := ∃ k, ∀ a, (e a).size + 1 ≤ 2 ^ (k * n a)

theorem ExpSize.bound (h : ExpSize e n) (hN : PBound e N) : ∃ k, ∀ a, N a < 2 ^ (k * n a) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨i, hi⟩ := hN.add (.const 1)
  exact ⟨i * k, fun a => (hi a).trans ((Nat.pow_le_pow_left (hk a) i).trans_eq (by rw [← pow_mul', mul_assoc]))⟩

/-- A string of computed length may be added to the code. -/
theorem ExpSize.string {w : α → ℕ} (h : ExpSize e n) (hw : PTime e w) :
    ExpSize (ext e fun a => V (w a)) fun p => n p.1 :=
  let ⟨_, hb, le⟩ := (PBound.size (e := ext e fun a => V (w a))).exists_forall_le (PSpace.cube hw).bounded
  (h.bound hb).imp fun _ lt p => (le p).trans_lt (lt p.1)

theorem ExpSize.comp {α' : Type} (h : ExpSize e n) (φ : α' → α) : ExpSize (fun a => e (φ a)) fun a => n (φ a) :=
  Exists.imp (fun _ le _ => le _) h

theorem ExpSize.node (h : ExpSize e n) (h₁ : ExpSize e₁ n₁) :
    ExpSize (fun a => .node (e a) (e₁ a)) fun a => n a + n₁ a := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k₁, hk₁⟩ := h₁
  refine ⟨k + k₁, fun a => ?_⟩
  calc (e a).size + (e₁ a).size + 1 + 1
    _ ≤ ((e a).size + 1) * ((e₁ a).size + 1) := by linarith [Nat.mul_pos (e a).size_pos (e₁ a).size_pos]
    _ ≤ 2 ^ (k * n a + k₁ * n₁ a) := (Nat.mul_le_mul (hk a) (hk₁ a)).trans (pow_add ..).ge
    _ ≤ 2 ^ ((k + k₁) * (n a + n₁ a)) :=
      Nat.pow_le_pow_right two_pos (Nat.le.intro (k := k * n₁ a + k₁ * n a) (by ring))

end NoAdvice
