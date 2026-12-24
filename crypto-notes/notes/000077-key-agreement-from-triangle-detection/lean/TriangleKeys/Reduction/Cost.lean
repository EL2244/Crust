import TriangleKeys.Cost.Tuples
import TriangleKeys.Layouts.Sizes
import TriangleKeys.Protocol.Parties
import TriangleKeys.Reduction.Algorithm

/-!
# The cost of the algorithm of Theorem 8.9

A pass computes the cross terms *once,* at cost `C = Õ(n ^ γ)`, and runs Eve on each of the `Q = Õ(n ^ q)` tuples of blocks.
There are `Õ(D ^ 2)` passes, and `O(D ^ 2)` tests of cost `P = Õ(n ^ ν)` for each tuple. All other steps just fill tables by
formulas.
-/

namespace TriangleKeys
open Decoding Finset
set_option synthInstance.maxSize 4096

variable {m : Model} {P : Pattern} {Λ : ℕ → Layout P} {q ν γ σ ξ a : ℝ} {D ℓ : ℕ → ℕ}
  {eve : ∀ n, Transcript (∀ f, (Λ n).Table f) (Λ n).indexBits → Law F2}

/-! ## The numbers of attempts, of passes and of buckets -/

instance Param.isolationLoss [Dimensions Λ q ν] : Param (fun n => (Λ n).isolationLoss) 0 := by
  unfold Layout.isolationLoss
  induction (univ : Finset (Fin P.k)) using Finset.induction_on with
  | empty => exact .const 1
  | insert p s new ih =>
    simp only [prod_insert new]
    exact Param.mul.mono (by exponents)

instance Param.passes [Width ℓ ν] [Param D ξ] : Param (fun n => passes (ℓ n) (D n)) (2 * ξ) := Param.mul.mono (by exponents)

instance Param.buckets [Param D ξ] : Param (fun n => buckets (D n)) (2 * ξ) := Param.add.mono (by exponents)

/-! ## The steps -/

@[locality] theorem Local.positionsOf [Dimensions Λ q ν] {f : Fin (P.h + 1)} :
    Local 0 fun n (v : ∀ p : P.A f, (Λ n).Vertex p) => (Λ n).positionsOf v := .tuple fun p => by
  by_cases mem : p ∈ P.A f <;> simp only [Layout.positionsOf, mem, dite_true, dite_false] <;> locality

namespace HasExponents
variable (h : HasExponents m Λ q ν γ)
include h

theorem nonneg : 0 ≤ q ∧ 0 ≤ ν := ⟨h.dimensions.tuples.nonneg, h.dimensions.indexBits.nonneg⟩

theorem evaluates : Evaluates m (fun n => (Λ n).sum) ν :=
  have := h.dimensions
  have := h.nonneg
  ⟨inferInstance, h.large, Sized.tuple.mono (by exponents), ⟨h.evaluation.samples⟩⟩

/-- Deleting vertices costs `Õ(QB)`. -/
theorem samples_isolate : Samples m (q + ν) fun n => (Λ n).isolate := by
  have := h.dimensions
  have := h.nonneg
  have each (p) : Samples m (q + ν) fun n (_ : (Λ n).Input F2) =>
      survivors ((Λ n).Vertex p) ((Λ n).blockBits p + (Λ n).positionBits p) :=
    .bind .unif_fin (.step .unif _)
  exact (Samples.tuple each).step fun n => (Λ n).delete

/-- Masking costs `Õ(C + QB)` (**Lemma 8.8**). -/
theorem computes_hide (masking : γ ≤ a) (instances : q + ν ≤ a) :
    Computes m a fun n (p : (Λ n).Input F2 × (Λ n).Disguise) => (Λ n).hide p.1 p.2 := by
  have := h.dimensions
  have := h.nonneg
  have crossTerms (f) := Computes.call (m := m) (a := a) (b := a) ⟨(h.masking f).samples⟩
    fun n (p : (Λ n).Input F2 × (Λ n).Disguise) => (p.2.1 f, (Λ n).maskedBefore p.2.1 ((Λ n).scaled p.1 p.2.2.2) f)
  exact (Computes.tuple crossTerms).step fun n (e, U, θ, scalar) χ b =>
    ((Λ n).part ((Λ n).scaled e scalar) b + U, fun i => θ + scalar i + ∑ f, χ f b i)

/-- A pass costs `Õ(C + Q (S + B))`. -/
theorem samples_pass (cost : HasExponent m σ eve) (masking : γ ≤ a) (instances : q + ν ≤ a) (runs : q + σ ≤ a) :
    Samples m a fun n (p : (Λ n).Input F2 × Str (Λ n).indexBits) => (Λ n).pass (eve n) p.1 p.2 := by
  have := h.dimensions
  have := h.nonneg
  have choices : Samples m a fun n (_ : (Λ n).Input F2 × Str (Λ n).indexBits) => (Λ n).choices :=
    .prod .unif_fin (.prod (.distinctIndices h.large) (.prod .unif .unif))
  have hidden := (h.computes_hide masking instances).call (a := a)
    fun n (((e, _), _, _, y, disguise) : ((Λ n).Input F2 × Str (Λ n).indexBits) × (Λ n).Choices) =>
      ((Λ n).rename e y, disguise)
  have once : Samples m (a - q) eve := cost.implemented.samples
  have answers := once.each (a := a) fun n (transcripts : (∀ p, (Λ n).Block p) → _) => transcripts
  simp only [Layout.pass, Law.bind_eq, Law.pure_eq, Law.bind_pure_comp]
  refine choices.bind (.step (answers.comp ?_) _)
  exact hidden.step fun _ ((_, r), π, indices, _, _, θ, scalar) I b =>
    ((I b, fun j => if j = π then θ else θ + scalar (indices j)), some (π, r))

/-! The rest costs `Õ(D ^ 2)` times as much as a pass. -/

variable [Param D ξ] (pos : ∀ n, 0 < D n)
  (cost : HasExponent m σ eve) (masking : γ ≤ a) (instances : q + ν ≤ a) (runs : q + σ ≤ a)
include pos cost masking instances runs

/-- Each score is a sum over the passes, and each candidate is a sum over the indices. -/
theorem samples_candidates : Samples m (a + 2 * ξ) fun n e => (Λ n).candidates (eve n) (D n) e := by
  have := h.dimensions
  have := h.nonneg
  have pass : Samples m a fun n e => (unif _).bind fun r => ((Λ n).pass (eve n) e r).map fun guesses => (r, guesses) :=
    .bind .unif (.step (h.samples_pass cost masking instances runs) _)
  let Results n := Fin (passes (Λ n).indexBits (D n)) → Str (Λ n).indexBits × ((∀ p, (Λ n).Block p) → F2)
  have high : Computes m (a + 2 * ξ) fun n (results : Results n) b i =>
      High (D n) (fun t => ((results t).1, (results t).2 b)) i := by
    simp only [high_iff (pos _)]
    exact .of_local
  have bucket : Samples m 0 fun n (_ : Unit) => unif (Fin (buckets (D n))) := .unif_fin
  simp only [Layout.candidates, Law.bind_eq, Law.pure_eq, Law.bind_pure_comp]
  refine .bind (pass.each fun _ e _ => e) (.map (bucket.each fun _ _ _ => ()) ?_)
  exact (high.call fun n (p : ((Λ n).Input F2 × _) × _) => p.1.2).step fun _ p high b => candidate (high b) p.2

/-- A candidate is tested by computing one sum, as the parties do, with the input's own tables. -/
theorem samples_search : Samples m (a + 2 * ξ) fun n => (Λ n).search (eve n) (D n) := by
  have := h.dimensions
  have := h.nonneg
  have tests := h.evaluates.computes.each (a := a + 2 * ξ)
    fun n (p : (Λ n).Input F2 × ((∀ p, (Λ n).Block p) → Fin (buckets (D n)) → Str (Λ n).indexBits)) (k : _ × _) =>
      ((Λ n).part ((Λ n).scaled p.1 fun _ => 1) k.1, fun _ => p.2 k.1 k.2)
  refine (h.samples_candidates pos cost masking instances runs).map ?_
  exact (tests.step fun n _ values => ∃ k, values k (.ofNat _ 0) = 1).congr fun n p => by simp [Layout.sum_scaled]

/-- The cost (8.4). -/
theorem samples_algorithm : Samples m (a + 2 * ξ) fun n => (Λ n).algorithm (eve n) (D n) := by
  have := h.dimensions
  have := h.nonneg
  have attempt := h.samples_isolate.mono.andThen (h.samples_search pos cost masking instances runs)
  have attempts := attempt.each (a := a + 2 * ξ) (I := fun n => Fin (4 * (Λ n).isolationLoss)) fun _ e _ => e
  exact attempts.step fun _ _ accepted => ∃ t, accepted t

end HasExponents
end TriangleKeys
