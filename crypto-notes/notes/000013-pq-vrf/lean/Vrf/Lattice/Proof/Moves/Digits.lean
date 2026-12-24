import Vrf.Lattice.Statement.Moves
/-! # One layer of Lemma 3 -/
namespace Vrf.Lattice.Moves
open Digest

/-- A relation between two folds over the indices, which may depend on the number of steps made. -/
theorem foldl_rel {α : Type} (I : ℕ → α → α → Prop) : ∀ (n : ℕ) (f f' : α → Fin n → α) (a a' : α), I 0 a a' →
    (∀ (d : Fin n) y y', I d y y' → I (d + 1) (f y d) (f' y' d)) →
    I n ((List.finRange n).foldl f a) ((List.finRange n).foldl f' a')
  | 0, _, _, _, _, h, _ => h
  | n + 1, f, f', a, a', h, s => by
    simp only [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
    exact s (Fin.last n) _ _ (foldl_rel I n _ _ a a' h fun d => s d.castSucc)

variable (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n)
/-- Step 2 of Stretch with masks, for one digit. -/
def digit (y : Vec n) (d : Fin M.ℓ) : Vec n := fun i => .of fun k => y i k + M.B ^ d.val *
  (((φ d i k - (M.q / M.B ^ (d.val + 1) : ℕ) * y i k) % M.q - m d.castSucc i k) / (M.q / M.B : ℕ) % M.B)
/-- Steps 2 and 3 with masks. -/
def result : Vec n := let y := (List.finRange M.ℓ).foldl (digit M m φ) 0
  fun i => .of fun k => y i k - M.B ^ M.ℓ * ((y i k - m (Fin.last _) i k) / M.B ^ M.ℓ)
theorem digits_masked {σ : Type} : M.digits (masked (σ := σ) m) φ = pure (result M m φ) := by
  simp only [Masked.digits, masked, pure_bind, List.foldlM_pure]; rfl

/-- A gain of W·ξ modulo W·B moves the digit by ξ modulo B. -/
theorem floor_gain {a a' ξ W B : ℤ} (hW : W ≠ 0) (h : a' ≡ a + W * ξ [ZMOD W * B]) : a' / W % B ≡ a / W % B + ξ [ZMOD B] := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  have : a' / W = a / W + ξ + B * t := by
    rw [show a' = a + W * (ξ + B * t) by linear_combination ht, Int.add_mul_ediv_left _ _ hW, add_assoc]
  rw [this]
  exact (Int.mod_modEq _ _).trans ((Int.modEq_add_fac_self ..).trans ((Int.mod_modEq _ _).symm.add_right _))

theorem digitsMove : DigitsMove := by
  intro M n φ φ' m m' η hM hφ hm
  simp only [digits_masked]
  change result M m' φ' = result M m φ + η
  have hB : (0 : ℤ) < M.B := by simp [Masked.B]
  have := foldl_rel (fun d (y y' : Vec n) => ∀ i k, y' i k ≡ y i k + η i k [ZMOD (M.B : ℤ) ^ d]) M.ℓ (digit M m φ) (digit M m' φ') 0 0
    (fun _ _ => by simp [Int.modEq_one]) fun d y y' h i k => by
      obtain ⟨ξ, hξ⟩ := (h i k).dvd
      obtain ⟨s, hs⟩ : ∃ s : ℕ, M.q = M.B ^ (d.val + 1) * s := by
        refine ⟨2 ^ (M.logq - M.logB * (d + 1)), ?_⟩
        have : M.logB * (d + 1) ≤ M.logB * M.ℓ := Nat.mul_le_mul_left _ d.2
        rw [Masked.q, Masked.B, ← pow_mul, ← pow_add]; congr 1; omega
      have hB' : 0 < M.B := by exact_mod_cast hB
      have e1 : M.q / M.B ^ (d.val + 1) = s := by rw [hs, Nat.mul_div_cancel_left _ (by positivity)]
      have e2 : M.q / M.B = M.B ^ d.val * s := by rw [hs, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hB']
      have e3 : (M.q : ℤ) = (M.B ^ d.val * s : ℕ) * M.B := by rw [hs]; push_cast; ring
      have hs0 : s ≠ 0 := by rintro rfl; simp [Masked.q] at hs
      have h1 := hφ d i k
      simp only [Masked.message, coef, Poly.of_apply, e1] at h1
      simp only [digit, Poly.of_apply, e1, e2]
      have h2 := floor_gain (ξ := ξ) (W := (M.B ^ d.val * s : ℕ)) (B := M.B) (a := (φ d i k - s * y i k) % M.q - m d.castSucc i k)
        (a' := (φ' d i k - s * y' i k) % M.q - m' d.castSucc i k) (by positivity) (by
          rw [← e3]
          refine ((Int.mod_modEq _ _).sub_right _).trans (.trans ?_ (((Int.mod_modEq _ _).symm.sub_right _).add_right _))
          convert h1.sub_right (s * y' i k) using 1
          · ring
          · push_cast; linear_combination (-s : ℤ) * hξ)
      obtain ⟨t, ht⟩ := h2.dvd
      refine Int.modEq_of_dvd ⟨t, ?_⟩
      linear_combination hξ + (M.B : ℤ) ^ d.val * ht
  funext i; ext k
  obtain ⟨ξ, hξ⟩ := (this i k).dvd
  unfold result
  generalize List.foldl (digit M m φ) 0 _ = Y at *
  generalize List.foldl (digit M m' φ') 0 _ = Y' at *
  rw [hm]
  change Y' i k - _ * ((Y' i k - (m (Fin.last _) i k + η i k)) / _) = Y i k - _ * ((Y i k - m (Fin.last _) i k) / _) + η i k
  generalize Y i k = y at *
  generalize Y' i k = y' at *
  rw [show y' - (m (Fin.last _) i k + η i k) = y - m (Fin.last _) i k + (M.B : ℤ) ^ M.ℓ * -ξ by linear_combination -hξ,
    Int.add_mul_ediv_left _ _ (by positivity)]
  linear_combination -hξ
end Vrf.Lattice.Moves
