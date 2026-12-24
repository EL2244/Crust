import Vrf.Symmetric.Sharp.Witness.FiguresSecond
/-! # The cost of the keyed calls for one owner, with numbers -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Qrom
set_option exponentiation.threshold 600
/-- With no quantum query the cost is linear. With 2^32 quantum queries in 2^32 layers, 2^64 classical calls, guesses and listed offsets,
and fewer than 2^32 requests, the listing game is won with chance at most 2^-28. With 2^32 queries in one layer and 2^64 - 1 requests,
the telling game is won with advantage at most 2^-14. The quantum queries go to the permutation alone. -/
def CostsAt : Prop := (∀ h n ε η, Ideal.split 0 0 h n ε η = max (2 * ε) η * h + 2 * (n + 1) * ε) ∧
  ∀ (In : Type) (P : Vole.Cipher.Params), let C := keyedOn expand In (shared P)
    let I := idealWorld expand In (Vole.Cipher.ideal P); let q := 2 ^ 32; let h := 2 ^ 64
    (∀ B, Budget B q q h 0 0 (h - 2) (q - 1) → (∀ pk, Law.Calls guesses (B pk) h) → (∀ pk, Leaves (·.length ≤ h) (B pk)) →
      C.listing I B ≤ 1 / 2 ^ 28) ∧
    ∀ B, Budget B q 1 h 0 0 (h - 2) (h - 1) → C.telling I (unif _) (unif _) B ≤ 1 / 2 ^ 14
theorem costsAt : CostsAt := ⟨fun h n ε η => by simp [Ideal.split], fun In P => by
  intro C I q h
  have f := (Ideal.Main.thin In).2 P
  have w : work (0 : ℕ) (0 : ℕ) (h - 2 + 2 : ℕ) = 2 ^ 64 := by
    rw [work, Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero, Real.sq_sqrt (by positivity)]; norm_num [h]
  have s {x y : ℝ} (y0 : 0 ≤ y) (a : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨y0, a⟩
  have m : max (2 * load) 0 = 516 / 2 ^ 136 := by norm_num [load]
  refine ⟨fun B b c d => (at_aes Ideal.Main.asconListing In P B _ _ _ _ _ _ _ _ _ b c d).trans ?_,
    fun B b => (at_aes Ideal.Main.asconTelling In P B _ _ _ _ _ _ _ b).trans ((add_le_add_left (add_le_add_left (min_le_left ..) _) _).trans ?_)⟩
  · have c := choose_le (n := q - 1) (by norm_num [q])
    have a₁ := s (x := 516 / 2 ^ 136 * q * q) (y := 1 / 2 ^ 31) (by positivity) (by norm_num [q])
    have a₂ := s (x := 8 * load * q * ((q - 1 : ℕ) + 1)) (y := 1 / 2 ^ 30) (by positivity) (by norm_num [q, load])
    have : (h : ℝ) = 2 ^ 64 := by norm_num [h]
    have : ((q - 1 : ℕ) : ℝ) ≤ 2 ^ 32 := by norm_num [q]
    rw [Ideal.split, rare, w, m]; rw [load] at *; linarith
  · have c := choose_le (n := h - 1) (by norm_num [h])
    have a₁ := s (x := 516 / 2 ^ 136 * q * (1 : ℕ)) (y := 1 / 2 ^ 31) (by positivity) (by norm_num [q])
    have a₂ := s (x := 8 * load * q * ((h - 1 : ℕ) + 1)) (y := 3 / 2 ^ 16) (by positivity) (by norm_num [q, h, load])
    have : (h : ℝ) = 2 ^ 64 := by norm_num [h]
    have : ((h - 1 : ℕ) : ℝ) ≤ 2 ^ 64 := by norm_num [h]
    rw [Ideal.split, rare, w, m]; rw [load] at *; linarith⟩
end Vrf.Symmetric.AsconVrf
