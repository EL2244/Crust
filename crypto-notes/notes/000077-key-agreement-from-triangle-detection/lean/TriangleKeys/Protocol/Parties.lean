import TriangleKeys.Protocol.Drawing

/-!
# The cost of the parties (Lemma 8.5)

Apart from computing their `m` values, the parties only draw an instance and indices, and compare two short lists.
-/

noncomputable section
namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 1024

variable {m : Model} {ℓ : ℕ → ℕ} {Tables : ℕ → Type} [∀ n, Written (Tables n)] {sum : ∀ n, Tables n → Str (ℓ n) → 𝕂 (ℓ n)}
  {ν : ℝ}

/-- The *evaluation cost,* that of the sums for one party's indices, is `Õ(n ^ ν)`, and it covers the size of an instance. -/
structure Evaluates (m : Model) (sum : ∀ n, Tables n → Str (ℓ n) → 𝕂 (ℓ n)) (ν : ℝ) : Prop where
  indices : Width ℓ ν
  large : Large fun n => 2 ^ ℓ n
  tables : Sized Tables ν
  computes : Computes m ν fun n (p : Tables n × (Place (ℓ n) → Str (ℓ n))) π => sum n p.1 (p.2 π)

namespace Evaluates

theorem values (h : Evaluates m sum ν) :
    Computes m ν fun n (p : Instance (Tables n) (ℓ n) × (Place (ℓ n) → Str (ℓ n))) π => value (sum n) p.1 (p.2 π) := by
  have ⟨_, _, _, sums⟩ := h
  have sums := sums.call (a := ν) fun n (p : Instance (Tables n) (ℓ n) × (Place (ℓ n) → Str (ℓ n))) => (p.1.1, p.2)
  exact sums.step fun _ p sums π => p.1.2 (p.2 π) + sums π

variable [∀ n, Finite (Tables n)] [∀ n, Nonempty (Tables n)]

theorem alice [∀ n, Full (Tables n)] (h : Evaluates m sum ν) : Samples m ν fun n (_ : Unit) => (merkle (sum n)).alice := by
  have ⟨_, large, _, _⟩ := h
  have drawn : Samples m ν fun n (_ : Unit) => (unif (Instance (Tables n) (ℓ n))).prod (distinctIndices (ℓ n)) :=
    .prod .unif (.distinctIndices large)
  exact drawn.andThen (h.values.step fun _ p list => ((p.1, list), p.2)).samples

theorem bob (h : Evaluates m sum ν) : Samples m ν fun n => (merkle (sum n)).bob := by
  have ⟨_, large, _, _⟩ := h
  let Message (n) := Instance (Tables n) (ℓ n) × (Place (ℓ n) → 𝕂 (ℓ n))
  have drawn : Samples m ν fun n (_ : Message n) => (distinctIndices (ℓ n)).prod (unif (Str (ℓ n))) :=
    .prod (.distinctIndices large) .unif
  have mine := h.values.call (a := ν) fun n (p : Message n × (Place (ℓ n) → Str (ℓ n)) × Str (ℓ n)) => (p.1.1, p.2.1)
  have matching := (Computes.firstMatch (m := m) (N := fun n => listLength (ℓ n)) (V := fun n => 𝕂 (ℓ n))).mono (a := ν)
  have matched := matching.comp (mine.step fun _ p mine => (mine, p.1.2))
  have answer := matched.step fun _ p found => found.elim (none, 0) fun q => (some (q.2, p.2.2), p.2.2 ⬝ᵥ p.2.1 q.1)
  refine (drawn.keep.andThen answer.samples).congr fun n (I, list) => ?_
  rw [Law.bind_pure_comp, Law.map_map]
  refine Law.map_congr ((distinctIndices (ℓ n)).prod _) fun (indices, r) => ?_
  dsimp only
  cases firstMatch (fun j => value (sum n) I (indices j)) list <;> rfl

/-- **Lemma 8.5:** the parties cost no more than their values, and they agree. -/
theorem works [∀ n, Full (Tables n)] (h : Evaluates m sum ν) : Works m (fun n => merkle (sum n)) ν where
  alice := h.alice.implemented
  bob := h.bob.implemented
  aliceBit := by
    have := h.indices
    refine .of_local (.congr (f := fun _ p => p.2.elim 0 fun q => q.2 ⬝ᵥ p.1 q.1) (by locality) ?_)
    rintro n ⟨_, _ | _⟩ <;> rfl
  error := (negligible_slack h.large).of_le <| (h.large.tendsto_bits.eventually (eventually_ge_atTop 4)).mono fun n large =>
    (abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)).trans_le (error_le_slack (sum n) large)

end Evaluates
end TriangleKeys
