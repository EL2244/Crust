import LinearLength.Background.Field
import LinearLength.RankTest.Algorithm
import LinearLength.Scheme.Algorithms.Sampling
import LinearLength.Scheme.Feasible

/-!
# The scheme runs in polynomial time

Key generation and encryption do a fixed amount of work for each block, and decryption is one rank computation. The
field is fixed, so any function of the values in one block can be looked up in a table (`PTime.of_finite`). The tactics
`ptime` and `polytime` follow the text of Construction 4.2, and call on the facts that are stated before them.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Finset

variable {α : Type} {e : α → Tree} {F K : Type} [Field F] [Coded F] [Field K] [Finite K] [Coded K]

/-! ## One block -/

@[local ptime] theorem papprox_drawEntry {η : ℝ} {A : α → Fin 15 → K} {i : α → Fin 6}
    (toss : PApprox e fun _ => coin η) (secret : PTime e A) (index : PTime e i) :
    PApprox e fun a => drawEntry η (A a) (i a) := by
  have uniform := puniform_field K (e := e)
  have corners := PTime.of_finite (e := e) corner
  have sides := PTime.of_finite (e := e) side
  simp only [drawEntry, bind, pure]
  polytime

@[local ptime] theorem pdec_usable {key : α → Fin 6 → KeyEntry K} (entries : PTime e key) :
    PDec e fun a => Usable (key a) := .of_finite Usable entries

@[local ptime] theorem papprox_encryptBlock {η : ℝ} {message : α → F2} {x : α → Fin 15 → K}
    {key : α → Fin 6 → KeyEntry K} (toss : PApprox e fun _ => coin η) (plaintext : PTime e message) (secret : PTime e x)
    (entries : PTime e key) : PApprox e fun a => encryptBlock η (message a) (x a) (key a) := by
  have uniform := puniform_field K (e := e)
  have values := PTime.of_finite (e := e) fun p : _ × (Fin 15 → K) × Line => lineValue p.1 p.2.1 p.2.2
  simp only [encryptBlock]
  ptime

/-! ## The three algorithms -/

namespace Computed
variable [Bits K] {H : α → Hypergraph 15} [∀ a, Coded (H a).Edge] [∀ a, Coded (H a).Unknown]
  {T : ∀ a, LinearCode F (H a).Edge}

theorem papprox_gen (computed : Computed e H T) {η : ℝ} (toss : PApprox e fun _ => coin η) :
    PApprox e fun a => (scheme K η (H a) (T a)).gen := by
  have edges := computed.edges
  obtain ⟨unknowns, table, -⟩ := computed
  have uniform := puniform_field K (e := e)
  simp only [scheme, bind, pure]
  ptime

theorem papprox_enc (computed : Computed e H T) {η : ℝ} (toss : PApprox e fun _ => coin η) :
    PApprox (ext e fun a => ((H a).Edge → Fin 6 → KeyEntry K) × F2) fun p =>
      (scheme K η (H p.1) (T p.1)).enc p.2.1 p.2.2 := by
  have edges := computed.edges
  obtain ⟨unknowns, table, -⟩ := computed
  have uniform := puniform_field K (e := e)
  simp only [scheme, bind]
  ptime

variable [Finite F]

theorem ptime_dec [Faithful K] [Coded (Idx K)] (computed : Computed e H T) (η : ℚ) :
    PTime (ext e fun a => (((H a).Unknown → K) × Finset (H a).Edge) × ((H a).Edge → Line → K)) fun p =>
      (scheme K η (H p.1) (T p.1)).dec p.2.1 p.2.2 := by
  have edges := computed.edges
  have table := computed.table
  have sums := PTime.of_finite (e := e) fun p : (Fin 15 → K) × (Line → K) => weightedSum p.1 p.2
  have elimination := computed.ptime_corank K
  have rational (M r : ℕ) : ψ η * M / 4 ≤ r ↔ (1 - η) ^ 15 * M / 4 ≤ r := by rw [ψ]; norm_cast
  simp only [scheme, rational, Hypergraph.M]
  polytime

/-- **Construction 4.2 runs in polynomial time** at a rational noise rate, given the blocks and the multipliers. -/
theorem feasible (computed : Computed e H T) (n : ℕ) {η : ℚ} (nonneg : 0 ≤ η) (le_one : η ≤ 1) :
    Feasible e fun a => scheme (GF n) η (H a) (T a) where
  gen := computed.papprox_gen (papprox_coin nonneg le_one)
  enc := computed.papprox_enc (papprox_coin nonneg le_one)
  dec := computed.ptime_dec η
  keys := .arrow computed.edges (.const _)
  ciphertexts := .arrow computed.edges (.const _)

end Computed
end LinearLength
