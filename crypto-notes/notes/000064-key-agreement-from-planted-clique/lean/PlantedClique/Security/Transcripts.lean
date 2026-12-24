import PlantedClique.Security.Definitions
import PlantedClique.Security.Sizes

/-!
# A run without Alice's sign

Security concerns only the transcript of a run and Bob's sign. That sign is fixed by choices that he makes at the start.
Given these choices and Alice's signal, the transcripts of the edges are independent. Both proofs begin by writing a run
in this way.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Complexity Finset

variable (L : Params) (H : Pattern L.v)

/-- What Eve sees of an edge consists of bits, so a circuit can read it. -/
instance : Bits L.View := inferInstance

/-- The transcript of one edge. -/
def transcript (φ ψ : L.Cell → ℝ) (θ : ℝ) : Law L.View := (L.edge φ ψ θ).map Prod.fst

/-- What Bob chooses at the start of a run. -/
structure Choices : Type where
  /-- His signal ψ. -/
  signal : H.edges → L.Cell → ℝ
  /-- The signed strength r b_e at which he sends it on the edge `e`. -/
  strength : H.edges → ℝ
  /-- His output τ ∏ b_e. -/
  sign : Bool

/-- Bob draws a signal, a pair (r, τ) from the filter, and a uniform sign b_e for each edge. -/
def bobsChoices : Law (L.Choices H) :=
  (H.signal L.m L.s).bind fun ψ => (filterLaw #H.edges L.ℓ (1 / L.n)).bind fun (r, τ) =>
    (unif (H.edges → Bool)).map fun b => ⟨ψ, fun e => r * sgn (b e), τ == signProduct b⟩

variable {L H} {bob : L.Choices H} {φ : H.edges → L.Cell → ℝ}

/-- The transcripts of all edges, if Bob has made these choices and Alice has the signal `φ`. -/
def Choices.transcripts (bob : L.Choices H) (φ : H.edges → L.Cell → ℝ) : Law (H.edges → L.View) :=
  Law.pi fun e => L.transcript (φ e) (bob.signal e) (bob.strength e)

/-- For security, a run consists of Bob's choices, Alice's signal, and the transcripts of the edges. -/
theorem withBobsSign_run (real : Bool) : withBobsSign (L.run H real) =
    (L.bobsChoices H).bind fun bob => ((L.aliceSignal H real).bind bob.transcripts).map (·, bob.sign) := by
  unfold Choices.transcripts
  simp only [withBobsSign, run, bobsChoices, transcript, Law.pi_map, Law.bind_bind, Law.map_bind, Law.bind_map,
    Law.map_map, (L.aliceSignal H real).bind_comm, (unif (H.edges → Bool)).bind_comm (filterLaw _ _ _)]

theorem signal_of_chosen (chosen : bob ∈ (L.bobsChoices H).support) : bob.signal ∈ (H.signal L.m L.s).support := by
  simp only [bobsChoices, Law.mem_support_bind, Law.mem_support_map] at chosen
  obtain ⟨ψ, hψ, -, -, -, -, rfl⟩ := chosen
  exact hψ

/-- An edge has typical inputs unless the two signals overlap too much on it. -/
theorem typical_of_chosen (chosen : bob ∈ (L.bobsChoices H).support) {real : Bool}
    (hφ : φ ∈ (L.aliceSignal H real).support) {e : H.edges} (overlap : |φ e ⬝ᵥ bob.signal e| ≤ L.ν) :
    L.Typical (φ e) (bob.signal e) (bob.strength e) := by
  simp only [bobsChoices, Law.mem_support_bind, Law.mem_support_map] at chosen
  obtain ⟨ψ, hψ, f, hf, b, -, rfl⟩ := chosen
  exact L.typical_of_overlap hφ hψ hf (b e) overlap

/-- In a null run it always has. -/
theorem typical_null (chosen : bob ∈ (L.bobsChoices H).support) (e : H.edges) :
    L.Typical 0 (bob.signal e) (bob.strength e) :=
  typical_of_chosen (real := false) (φ := 0) chosen (by simp [aliceSignal]) (by simp)

/-- A small change on each edge is a small change on all of them together. -/
theorem close_on_all_edges {X : Type} {μ ν : H.edges → Law X} (h : ∀ e, Close (1 / (L.m : ℝ) ^ 55) (μ e) (ν e)) :
    Close (1 / (L.m : ℝ) ^ 50) (Law.pi μ) (Law.pi ν) :=
  (Close.pi h).mono (by crude [L.abs_card_edges_le H])

end PlantedClique.Params
