import Digest.Proof.Transform
/-! # A transform of constant shape, over any ring with a root of X^256 + 1

Stage s reads the places i and i + 128 and writes 2i and 2i + 1. After s stages, place j 2^s + k holds coefficient j of the
remainder modulo factor k of X^256 + 1. `val s w x` is the value of such a remainder at root x, which a stage keeps. -/
namespace VrfRefine.LatticeVrf.Ntt
open Finset Digest.Transform
open Fips204.Ntt (lens brv_root)
variable {S : Type} [CommRing S] (ψ : S)

def tw (s i : ℕ) : S := zeta ψ (2 ^ s + i % 2 ^ s)
def fst (s : ℕ) (w : ℕ → S) (x : ℕ) : S :=
  if x % 2 = 0 then w (x / 2) + w (x / 2 + 128) * tw ψ s (x / 2) else w (x / 2) - w (x / 2 + 128) * tw ψ s (x / 2)
/-- The first s stages. -/
def fwd (w : ℕ → S) : ℕ → ℕ → S
  | 0 => w
  | s + 1 => fst ψ s (fwd w s)
def val (s : ℕ) (w : ℕ → S) (x : ℕ) : S := ∑ j ∈ range (2 ^ (8 - s)), w (j * 2 ^ s + x / 2 ^ (8 - s)) * root ψ x ^ j
variable {ψ}
theorem tw_inv {ψ' : S} (h : ψ * ψ' = 1) (s i : ℕ) : tw ψ s i * tw ψ' s i = 1 := by
  rw [tw, tw, zeta, zeta, ← mul_pow, h, one_pow]

theorem idx (s : ℕ) (hs : s < 8) (x j : ℕ) (hx : x < 256) (hj : j < 2 ^ (7 - s)) :
    let y := j * 2 ^ (s + 1) + x / 2 ^ (7 - s)
    y % 2 = x / 2 ^ (7 - s) % 2 ∧ y / 2 = j * 2 ^ s + x / 2 ^ (8 - s) ∧
      y / 2 + 128 = (2 ^ (7 - s) + j) * 2 ^ s + x / 2 ^ (8 - s) ∧
      2 ^ s + y / 2 % 2 ^ s = 128 / 2 ^ (7 - s) + x / (2 * 2 ^ (7 - s)) := by
  interval_cases s <;> simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at * <;> omega

theorem val_fst (hψ : ψ ^ 256 = -1) {s : ℕ} (hs : s < 8) (w : ℕ → S) {x : ℕ} (hx : x < 256) :
    val ψ (s + 1) (fst ψ s w) x = val ψ s w x := by
  have h : 2 ^ (7 - s) ∈ lens := by interval_cases s <;> decide
  have h512 : ψ ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, hψ]; ring
  have hz : root ψ x ^ 2 ^ (7 - s) =
      (if x / 2 ^ (7 - s) % 2 = 0 then 1 else -1) * zeta ψ (128 / 2 ^ (7 - s) + x / (2 * 2 ^ (7 - s))) := by
    rw [root, ← pow_mul, pow_eq_pow_mod _ h512, brv_root _ h x hx, zeta, pow_add]
    split_ifs
    · ring
    · rw [hψ]; ring
  have e : 2 ^ (8 - s) = 2 ^ (7 - s) + 2 ^ (7 - s) := by rw [show 8 - s = 7 - s + 1 by omega, pow_succ, mul_two]
  rw [val, val, show 8 - (s + 1) = 7 - s by omega]
  conv_rhs => rw [show range (2 ^ (8 - s)) = range (2 ^ (7 - s) + 2 ^ (7 - s)) by rw [e], sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨a, b, c, d⟩ := idx s hs x j hx (mem_range.1 hj)
  rw [fst, tw, a, c, d, b, pow_add, hz]
  split_ifs <;> ring

/-- The eight stages evaluate at the roots. -/
theorem fwd_eight (hψ : ψ ^ 256 = -1) (w : ℕ → S) {x : ℕ} (hx : x < 256) :
    fwd ψ w 8 x = ∑ u : Fin 256, w u * root ψ x ^ u.val := by
  have h (s : ℕ) (hs : s ≤ 8) : val ψ s (fwd ψ w s) x = val ψ 0 w x := by
    induction s with
    | zero => rfl
    | succ s ih => rw [fwd, val_fst hψ (by omega) _ hx, ih (by omega)]
  have := h 8 le_rfl
  simp only [val, Nat.sub_self, pow_zero, range_one, sum_singleton, zero_mul, Nat.div_one, zero_add, mul_one] at this
  rw [this, Nat.div_eq_of_lt (by simpa using hx)]
  exact Finset.sum_range (n := 256) fun j => w (j + 0) * root ψ x ^ j
end VrfRefine.LatticeVrf.Ntt
