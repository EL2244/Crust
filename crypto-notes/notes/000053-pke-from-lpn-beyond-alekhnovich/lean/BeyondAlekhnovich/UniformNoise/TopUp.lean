import BeyondAlekhnovich.UniformFactor.HiddenNoise

/-!
# Adding a secret amount of noise

Publish samples of `1, 2, 4, …` copies of some noise, and let `n` secret bits choose among them. This pad has
`G(ψ) + E = 0`, so it reveals nothing about how many copies were chosen.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

theorem sum_binary_digits (t k : ℕ) : ∑ i : Fin k, 2 ^ i.val * (t / 2 ^ i.val % 2) = t % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ, ← ih]; rfl

/-- The binary digits of `t` select `t` copies. -/
theorem select_copies {V : Type} [AddCommGroup V] [Module F2 V] (ν : Law V) (t k : ℕ) :
    ((Law.pi fun i : Fin k => 2 ^ i.val • ν).map fun G => combine G fun i => ((t / 2 ^ i.val : ℕ) : F2)) = (t % 2 ^ k) • ν := by
  have one (b : F2) (μ : Law V) : b.val • μ = μ.map (b • ·) := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · exact (zero_nsmul μ).trans (Law.ext' fun φ => by simp [ex_zero_law])
    · exact (one_nsmul μ).trans (Law.ext' fun φ => by simp)
  have digit (i : Fin k) :
      (2 ^ i.val * (t / 2 ^ i.val % 2)) • ν = (2 ^ i.val • ν).map (((t / 2 ^ i.val : ℕ) : F2) • ·) := by
    rw [← one, ZMod.val_natCast, mul_comm, mul_smul]
  rw [← sum_binary_digits, Finset.sum_smul, Finset.sum_congr rfl fun i _ => digit i, sum_law, Law.pi_map]
  rfl

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)]

/-- Any secret number `t` of copies of `ν` can be added to a pad, at the price of `n` more secret bits. -/
theorem hiddenNoise_copies (ν : ∀ n, Law (V n)) : HiddenNoise (fun n => n) fun n (t : ℕ) => (t % 2 ^ n) • ν n :=
  ⟨fun n t => (Law.pi fun i : Fin n => 2 ^ i.val • ν n).map fun G =>
      (G, fun i => ((t / 2 ^ i.val : ℕ) : F2), combine G fun i => ((t / 2 ^ i.val : ℕ) : F2)),
    fun n t => (Law.map_map ..).trans (select_copies (ν n) t n),
    fun n => (Law.pi fun i : Fin n => 2 ^ i.val • ν n).map fun G => (G, 0),
    fun _ => .of_eq fun _ => by simp only [Law.map_map, PadData.view, F2.module_add_self]⟩

end BeyondAlekhnovich
