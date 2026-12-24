import QuantumLubyRackoff.Statements
import QuantumLubyRackoff.Method
import QuantumLubyRackoff.FourRounds.ShiftsSmall
import QuantumLubyRackoff.FourRounds.OneQuery
import QuantumLubyRackoff.Method.Controlled
import Shared.Quantum.Switching

/-! # Four rounds against forward queries (Theorem 1.3, Section 12)

The key is the first round function `f`. The attacker can keep one half of an answer and erase the other. So we compare the
network with a random *function*, whose databases may hold half an answer, and pass to a permutation only at the end.

Once halves are erased, the real database no longer shows which entries belong together. It has several readings, and so the
map Ψ (`toTriples`) from ideal databases to real ones can increase norms. But the hidden words b are out of the attacker's
control. As a result, a rival reading almost always has a right half v that the first reading does not use, and that occurs
only once or twice. We say that its *row* v is *short*. For a fixed real database, changing `f v` shifts the left halves in
that row by a common word. So the interference survives the average over the key only in the component of the state that is
invariant under the shifts of a short row. A projector Y (`deshift`) removes it, and then three lemmas give the theorem.

* `shiftInvariant_small` (Lemma 12.2): the component that Y removes is small.
* `ShiftFree.orthogonal_in_expectation` (Lemma 12.4): in what remains, the interference averages to zero over the key.
* `one_query` (Lemma 12.5): on what remains, Ψ nearly commutes with a query. -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum
set_option synthInstance.maxSize 512

namespace Four
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## The real world -/

/-- The first round turns the plaintext (ℓ, r) into the forward query (a, r) to the inner rounds. -/
abbrev firstRound (f : G → G) (x : G × G) : Bool × G × G := (false, x.1 + f x.2, x.2)

omit [DecidableEq G] in
theorem network_eq : ((network fun _ : Fin 4 => random).map fun π => ⇑π) =
    random.bind fun f : G → G => law fun inner x => innerRounds inner (firstRound f x) := by
  let assemble : (G → G) × (InnerRound × G → G) ≃ (Fin 4 → G → G) :=
    { toFun p := ![p.1, fun w => p.2 (side false, w), fun w => p.2 (middle, w), fun w => p.2 (side true, w)]
      invFun f := (f 0, fun | (side false, w) => f 1 w | (middle, w) => f 2 w | (side true, w) => f 3 w)
      left_inv p := Prod.ext rfl (funext (by rintro ⟨(_ | _) | _, w⟩ <;> rfl))
      right_inv f := funext fun i => by fin_cases i <;> rfl }
  rw [network, ← unif_pi, unif_map, law_map, ← law_equiv assemble, law_prod]
  rfl

/-! ## The translation of the ideal world -/

variable [Module (ZMod 2) G]

/-- The map Ψ Y W, where W (`embedTable`) writes the random function in terms of databases. For a query at x = (ℓ, r) it is
compared with Ψ F_x Y^(r) W. Here F_x decompresses the cell x, and Y^(r) is Y for all rows but r, which leaves that cell alone. -/
def translation (f : G → G) : Translation id ((innerOracle G).wrap (firstRound f) fun _ y => y) where
  map := toTriples f * (deshift (univ : Finset G) * embedTable (G := G))
  mapAt x := toTriples f * (onCell x (decompressCell (G := G)) * (deshift (univ.erase x.2) * embedTable (G := G)))
  map_start := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, embedTable_uniform, deshift_mulVec_empty]
    exact toTriples_mulVec_empty f
  lookup_mapAt x D ω ne := by
    rw [Matrix.mul_apply] at ne
    obtain ⟨I, -, hI⟩ := exists_ne_zero_of_sum_ne_zero ne
    refine congrArg (Option.map _)
      (lookupInner_toTriples (left_ne_zero_of_mul hI) ((ignores_deshift x).holds_answer (ω := ω) ?_))
    rw [mulVec_mulVec (ket ω), mulVec_mulVec, mulVec_ket]
    exact right_ne_zero_of_mul hI

theorem rms_toTriples_deshift_le (r : G) (ψ : Ket (Table G)) :
    (rms random fun f => toTriples f *ᵥ deshift (univ.erase r) *ᵥ ψ) ≤ ‖ψ‖₂ :=
  (shiftFree_deshift r ψ).rms_toTriples_le.trans (norm₂_deshift_le _ ψ)

/-- The translation does not increase norms on average. -/
theorem mean_contraction (φ : Ket (G × G → G × G)) : (rms random fun f => (translation f).map *ᵥ φ) ≤ ‖φ‖₂ := by
  have free : ShiftFree 0 (deshift univ *ᵥ embedTable *ᵥ φ) := deshift_univ (0 : G) _ ▸ shiftFree_deshift 0 _
  simp only [translation, ← mulVec_mulVec]
  exact free.rms_toTriples_le.trans ((norm₂_deshift_le _ _).trans_eq (isIsometry_embedTable.norm₂_mulVec φ))

/-- At one query point, the error is that of Lemma 12.5 plus the shift-invariant component of the queried row. -/
theorem error_le {t : ℕ} {φ : Ket (G × G → G × G)} (degree : DegreeLE id t φ) (ℓ r : G) :
    (rms random fun f => (translation f).error (ℓ, r) *ᵥ φ) ≤
      queryError (Fintype.card G) t * ‖φ‖₂ + ‖shiftAverage r *ᵥ embedTable *ᵥ φ‖₂ := by
  have shorter : ‖deshift (univ.erase r) *ᵥ embedTable *ᵥ φ‖₂ ≤ ‖φ‖₂ :=
    (norm₂_deshift_le _ _).trans_eq (isIsometry_embedTable.norm₂_mulVec φ)
  have query := one_query ((ignores_deshift (ℓ, r)).valid φ) ((sizeLE_embedTable degree).deshift _) (shiftFree_deshift r _)
  replace query := query.trans (mul_le_mul_of_nonneg_left shorter (Real.sqrt_nonneg _))
  refine (rms_le_add fun f => ?_).trans (add_le_add query (rms_toTriples_deshift_le r _))
  rw [← ((innerOracle G).isUnitary (firstRound f (ℓ, r))).norm₂_mulVec (toTriples f *ᵥ _)]
  refine le_of_eq_of_le (congrArg _ ?_) (norm₂_sub_le _ _)
  simp only [Translation.error, translation, sub_mulVec, ← mulVec_mulVec, deshift_univ r, mulVec_sub]
  exact sub_right_comm _ _ _

/-- On the states of the ideal world, the second term is small by Lemma 12.2. -/
theorem errorAtMost (q : ℕ) :
    ErrorAtMost random (translation (G := G)) q fun t => queryError (Fintype.card G) t + shiftError (Fintype.card G) t := by
  intro W _ _ t _ ζ reachable
  refine (rms_controlled_le_add (Real.sqrt_nonneg _) fun w => error_le (reachable.degreeLE w) w.1.1.1 w.1.1.2).trans ?_
  rw [reachable.isState.norm₂_eq, mul_one]
  refine add_le_add le_rfl (Real.sqrt_le_sqrt ((sum_le_sum fun w _ => ?_).trans (shiftInvariant_small reachable)))
  rw [norm₂_sq]
  exact single_le_sum (f := fun v => normSq (shiftAverage v *ᵥ _)) (fun _ _ => normSq_nonneg _) (mem_univ _)

theorem against_function (A : Attacker (G × G) (G × G)) :
    advantage A ((network fun _ : Fin 4 => random).map fun π => ⇑π) (unif (G × G → G × G)) ≤
      (5.3 * √(A.queries ^ 5) + 19.4 * √(A.queries ^ 3)) / √(Fintype.card G) := by
  have hybrid := advantage_le_of_mean_contraction (A := A)
    (fun f => (innerEmbedding_exact G _).wrap (firstRound f) fun _ y => y) (errorAtMost _) mean_contraction
  rw [mul_zero, zero_add, ← network_eq] at hybrid
  exact hybrid.trans (totalError_le _ _)

end Four

/-- **Theorem 1.3**, against a random function. -/
theorem four_rounds_against_function : FourRoundsAgainstFunction := fun n A =>
  (Four.against_function A).trans_eq (by rw [card_word, fourRoundFunctionBound])

/-- **Theorem 1.3.** We pass to a random permutation by Zhandry's switching lemma, which is proved in the shared library
with an explicit constant. It takes the place of the paper's Lemma 12.6. -/
theorem four_rounds : FourRounds := fun n A => by
  rcases le_total 1 (fourRoundBound n A.queries) with trivial | small
  · exact (advantage_le_one _ _ _).trans trivial
  have switching := A.switching (· = true)
  rw [Fintype.card_prod, Nat.cast_mul, card_word] at switching
  exact (advantage_triangle A _ (unif _) _).trans
    ((add_le_add (four_rounds_against_function n A) switching).trans (Four.add_switching_le (by positivity) _ small))

end QuantumLubyRackoff
