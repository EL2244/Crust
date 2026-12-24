import MerklePuzzles.Models.Circuits.Arithmetic
import Shared.Complexity.Circuit.Sorting

/-!
# Sorting values by their keys

Batcher's network, from the shared library, sorts `n` words with `n log² n` comparisons. A value travels through it in
one word with its key.
-/

noncomputable section
namespace MerklePuzzles.Circuits
open Complexity

variable {n b c r : ℕ}

/-- The first `n` entries, in increasing order. -/
def sort (n : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := if h : i < n then x (Tuple.sort (fun k : Fin n => x k) ⟨i, h⟩) else 0

theorem sort_eq (x : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) (sorted : Monotone fun i => x (σ i)) (i : Fin n) :
    sort n x i = x (σ i) :=
  (dite_eq_left i.2).trans (congrFun ((Tuple.comp_sort_eq_comp_iff_monotone (f := fun k : Fin n => x k)).2 sorted) i).symm

/-- A key and a value are packed into one number, which compares first by the key. -/
theorem pack_lt_pack {B x y u v : ℕ} (hu : u < B) (hv : v < B) : x * B + u < y * B + v ↔ x < y ∨ x = y ∧ u < v := by
  rcases lt_trichotomy x y with h | rfl | h
  · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  · omega
  · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

theorem pack_lt {x u : ℕ} (hx : x < 2 ^ c) (hu : u < 2 ^ b) : x * 2 ^ b + u < 2 ^ (c + b) :=
  pow_add 2 c b ▸ (pack_lt_pack hu b.two_pow_pos).2 (.inl hx)

/-- The values, which have `b` bits, in the order of their keys. -/
def sortBy (n b : ℕ) (key value : ℕ → ℕ) (i : ℕ) : ℕ := sort n (fun k => key k * 2 ^ b + value k) i % 2 ^ b

theorem sortBy_lt {key value : ℕ → ℕ} (i : ℕ) : sortBy n b key value i < 2 ^ b := Nat.mod_lt _ b.two_pow_pos

/-- Distinct keys take their values along. -/
theorem sortBy_eq {key value : ℕ → ℕ} (σ : Equiv.Perm (Fin n)) (sorted : StrictMono fun i => key (σ i))
    (lt : ∀ k < n, value k < 2 ^ b) (i : Fin n) : sortBy n b key value i = value (σ i) := by
  have packed : StrictMono fun i => key (σ i) * 2 ^ b + value (σ i) :=
    fun i j h => (pack_lt_pack (lt _ (σ i).2) (lt _ (σ j).2)).2 (.inl (sorted h))
  rw [sortBy, sort_eq (fun k => key k * 2 ^ b + value k) σ packed.monotone, Nat.mul_add_mod_of_lt (lt _ (σ i).2)]

/-! ## The size of the circuit -/

/-- The number of steps for packing and sorting `n ≤ 2 ^ r` values. -/
def sortSteps (n r : ℕ) : ℕ := n * 3 + n * r ^ 2

namespace Steps
variable {Γ : Type} {A : Set (Γ → ℕ)} {w s t : ℕ} {f g : Γ → ℕ} {x key value : Γ → ℕ → ℕ}

theorem sort (hx : Steps w A s (entries n x)) (few : n ≤ 2 ^ r) :
    Steps w A (s + n * r ^ 2) (entries n fun γ => sort n (x γ)) := by
  have depth := (Nat.clog_le_iff_le_pow one_lt_two).2 few
  have network := (Batcher.hasCirc_sort (hasCirc_num_lt w) n).mono <|
    calc _ = n * Nat.clog 2 n ^ 2 * (7 * w) := by simp only [len_fun, len_F2, Fintype.card_fin]; ring
      _ ≤ n * r ^ 2 * stepSize w := by unfold stepSize; gcongr; omega
  have applied := of_hasCirc (A := entries n x) network (fun i γ => x γ i) fun i => ⟨i, i.2, rfl⟩
  refine hx.trans fun fit => applied.subset ?_ fit
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨⟨i, hi⟩, funext fun γ => ?_⟩
  obtain ⟨σ, permutes⟩ := Batcher.sort_perm num fun k : Fin n => bin w (x γ k)
  have entry (k : Fin n) : num (Batcher.sort num (fun k : Fin n => bin w (x γ k)) k) = x γ (σ k) := by
    rw [permutes]
    exact num_bin (fit _ ⟨_, (σ k).2, rfl⟩ γ)
  exact (entry _).trans (sort_eq (x γ) σ (funext entry ▸ Batcher.sort_monotone num _) ⟨i, hi⟩).symm

/-- Keeping the low digits is free. -/
theorem low (hf : Steps w A s {f}) (b : ℕ) : Steps w A s {fun γ => f γ % 2 ^ b} := by
  refine hf.trans (t := 0) fun fit => ⟨by rintro _ rfl γ; exact (Nat.mod_le ..).trans_lt (fit f rfl γ),
    (Yields.rewire fun l => ?_).mono (Nat.zero_le _)⟩
  by_cases hl : l < b
  exacts [.inr ⟨f, rfl, l, by simp [hl]⟩, .inl (by simp [hl])]

theorem pack (hf : Steps w A s {f}) (hg : Steps w A t {g}) (f_lt : ∀ γ, f γ < 2 ^ c) (g_lt : ∀ γ, g γ < 2 ^ b)
    (room : c + b ≤ w) : Steps w A (s + t + 3) {fun γ => f γ * 2 ^ b + g γ} := by
  have lt (γ : Γ) := (pack_lt (f_lt γ) (g_lt γ)).trans_le (Nat.pow_le_pow_right two_pos room)
  refine add (hf.trans (t := 0) fun _ => ⟨by rintro _ rfl γ; exact (Nat.le_add_right ..).trans_lt (lt γ),
    (Yields.rewire fun l => ?_).mono (Nat.zero_le _)⟩) hg lt
  by_cases hl : b ≤ l
  exacts [.inr ⟨f, rfl, l - b, by simp [Nat.testBit_mul_two_pow, hl]⟩, .inl (by simp [Nat.testBit_mul_two_pow, hl])]

theorem sortBy (hk : Steps w A s (entries n key)) (hv : Steps w A t (entries n value)) (few : n ≤ 2 ^ r)
    (key_lt : ∀ k < n, ∀ γ, key γ k < 2 ^ c) (value_lt : ∀ k < n, ∀ γ, value γ k < 2 ^ b) (room : c + b ≤ w) :
    Steps w A (s + t + sortSteps n r) (entries n fun γ => sortBy n b (key γ) (value γ)) :=
  have packed := hk.zip (z := fun γ k => key γ k * 2 ^ b + value γ k) hv
    fun k lt _ hk hv => hk.pack hv (key_lt k lt) (value_lt k lt) room
  ((packed.sort few).trans (array fun _ hi => (entry subset_rfl hi).low b)).mono (by rw [sortSteps]; omega)

end Steps
end MerklePuzzles.Circuits
