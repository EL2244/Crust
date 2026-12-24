import CircuitMinimization.Identity.Parameters

/-! # Every small circuit is a short sum of products

We spread the gates over the cells of a grid, and give each wire a sent bit and a received bit. The value of the circuit is the number of
ways to choose these bits so that all gates are right, the output is 1, and every wire is consistent. The gates are checked inside
their cells. The wires are the difficulty, because every cut of the grid into slices cuts almost all of them.

* Shift: up to a part of low rank, a wire across a grid with Q directions is a sum of hops in only about √Q of them.
* Grouping: so each term in the expanded product of the checks has a direction in which few wires hop, and we cut it there.
* Wires: hence consistency is a short sum of products, with one factor for each slice (Theorem 10.3).
* FanOut, Placement, Layout: one grid with O(s) wires has room for every circuit with s gates (Lemma 10.4).
* Tables: summing over the bits in a slice turns its factor into a lookup.
* Parameters: the grid can have almost log s directions. -/

noncomputable section
namespace CircuitMinimization
open Pke Filter

/-- K, the number of lookups in a product. It is about log² s. -/
def lookups (s : ℕ) : ℕ := 4 ^ ⌈log₂ (log₂ s)⌉₊

/-- g, the length of a pointer and the logarithm of the number of products. It is about s (log log s)³ / √(log s). -/
def width (s : ℕ) : ℕ := ⌊s * log₂ (log₂ s) ^ 3 / √(log₂ s)⌋₊

/-- **Proposition 10.1**, in the working vocabulary. -/
theorem exists_universal_formula {c : ℕ} (one : 1 ≤ c) : ∀ᶠ s : ℕ in atTop, ∀ n ≤ s ^ c,
    ∃ (v ν : ℕ) (F : LookupFormula n v ν (lookups s) (width s)), (v : ℝ) ≤ 80 * c * s * log₂ s ∧ F.IsUniversal s := by
  have log : Tendsto (fun s : ℕ => log₂ s) atTop atTop := (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have loglog : Tendsto (fun s : ℕ => log₂ (log₂ s)) atTop atTop := (Real.tendsto_logb_atTop one_lt_two).comp log
  filter_upwards [eventually_ge_atTop 46, log.eventually (eventually_ge_atTop (14 ^ 7 : ℝ)),
    loglog.eventually (eventually_ge_atTop (14 ^ 7 + 80 * c : ℝ))] with s large largeLog largeLogLog n inputs
  obtain ⟨Q, J, n₀, w, B, fits, side, short⟩ := Identity.exists_fits one inputs large largeLog largeLogLog
  obtain ⟨ν, F, universal⟩ := fits.exists_universal
  rw [lookups, ← side]
  exact ⟨_, ν, F, short, universal⟩

end CircuitMinimization
