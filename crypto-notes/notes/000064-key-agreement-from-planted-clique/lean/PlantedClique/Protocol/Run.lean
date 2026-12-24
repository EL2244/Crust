import PlantedClique.Protocol.Edge
import PlantedClique.Parameters.Overlap
import PlantedClique.Filter

/-!
# One run (Construction 9.3)

The parties hold the conversation on all edges of a pattern in parallel. Alice ends with a sign `a` and Bob with a
sign `b`. In a *real* run these are correlated. In a *null* run Alice sends no signal, and such runs serve as decoys.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset

variable (L : Params) (H : Pattern L.v)

/-- Alice draws a signal in a real run, and uses 0 in a null run. -/
def aliceSignal (real : Bool) : Law (H.edges → L.Cell → ℝ) := if real then H.signal L.m L.s else .pure 0

/-- **Construction 9.3.** Bob draws a signal, a sign for each edge and a pair (r, τ) from the filter. The result is the
transcript, Alice's sign, which is the product of her signs for the edges, and Bob's sign τ ∏ b_e. Here `f` is the pair
(r, τ), and `==` multiplies two signs. -/
def run (real : Bool) : Law ((H.edges → L.View) × Bool × Bool) :=
  (L.aliceSignal H real).bind fun φ => (H.signal L.m L.s).bind fun ψ =>
    (unif (H.edges → Bool)).bind fun b => (filterLaw #H.edges L.ℓ (1 / L.n)).bind fun f =>
      (Law.pi fun e => L.edge (φ e) (ψ e) (f.1 * sgn (b e))).map fun o =>
        (fun e => (o e).1, signProduct fun e => (o e).2, f.2 == signProduct b)

variable {H} {φ ψ : H.edges → L.Cell → ℝ}

/-- Unless the signals overlap too much, an edge of a run has typical inputs. -/
theorem typical_of_overlap {real : Bool} {f : ℝ × Bool} (hφ : φ ∈ (L.aliceSignal H real).support)
    (hψ : ψ ∈ (H.signal L.m L.s).support) (hf : f ∈ (filterLaw #H.edges L.ℓ (1 / L.n)).support) (b : Bool)
    {e : H.edges} (overlap : |φ e ⬝ᵥ ψ e| ≤ L.ν) : L.Typical (φ e) (ψ e) (f.1 * sgn b) where
  alice q := by
    cases real
    · obtain rfl : φ = 0 := by simpa [aliceSignal, Law.support_pure] using hφ
      simp
    · exact Pattern.abs_signal_le hφ e q
  bob := Pattern.abs_signal_le hψ e
  length := Pattern.signal_dotProduct_self L.s_le_m hψ e
  strength := by
    obtain ⟨low, high⟩ := filter_strength (by positivity) hf
    rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg low]
    exact high.trans L.one_div_n_le_one
  overlap := overlap

end PlantedClique.Params
