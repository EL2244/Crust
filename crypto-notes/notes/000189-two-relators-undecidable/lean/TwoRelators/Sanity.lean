import TwoRelators.Main
import TwoRelators.Moves
import TwoRelators.Topology.Examples

/-!
# The statements say what they should

An undecidability statement would be empty if algorithms could not read their input, or if a definition held always or never.
Here the definitions are tried on examples, and Mathlib's codes for the inputs are shown to be readable. Solid and hollow
simplices are in `Topology/Examples`.
-/

noncomputable section

namespace TwoRelators

open Complexity FreeGroup

/-! ## Presentations -/

/-- The presentation whose relators are the generators defines the trivial group. -/
theorem presented_generators : Subsingleton (Presented ([[(0, true)], [(1, true)]] : List (Word 2))) :=
  TrivializedIn.trivial (n := 0) rfl

/-- A presentation with fewer relators than generators defines an infinite group. -/
theorem infinite_of_few_relators {k : ℕ} (R : List (Word k)) (few : R.length < k) : Infinite (Presented R) := by
  let exponents (r : Word k) : (Fin k → ℚ) →ₗ[ℚ] ℚ := (r.map fun l => cond l.2 (.proj l.1) (-.proj l.1)).sum
  have value (x : Fin k → ℚ) (r : Word k) : evalWord (fun i => Multiplicative.ofAdd (x i)) r = .ofAdd (exponents r x) := by
    induction r with
    | nil => simp [exponents]
    | cons l r ih => obtain ⟨i, _ | _⟩ := l <;> simp_all [exponents]
  obtain ⟨x, hx, ne⟩ := (Submodule.ne_bot_iff _).1 <| LinearMap.ker_ne_bot_of_finrank_lt
    (f := LinearMap.pi fun j : Fin R.length => exponents R[j]) (by simpa using few)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have holds : ∀ r ∈ R, evalWord (fun i => Multiplicative.ofAdd (x i)) r = 1 := fun r hr => by
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact (value x _).trans (congrArg Multiplicative.ofAdd (congrFun hx j))
  refine ⟨fun _ => ?_⟩
  have := (Presented.toGroup holds).isOfFinOrder (isOfFinOrder_of_finite (.of i))
  rw [Presented.toGroup_of] at this
  exact not_isOfFinOrder_of_isMulTorsionFree hi this

/-- With one relator in place of two, Theorem 1.1 fails. -/
theorem not_embeds_one_relator : ¬∀ (G : Type) [Group G] [Group.IsFinitelyPresented G],
    ∃ (k : ℕ) (r : Word k), Embeds G (Presented [r]) := fun all => by
  obtain ⟨n, R, unsolvable⟩ := novikov_boone
  obtain ⟨k, r, f, hf⟩ := all (Presented R)
  have onto (g : Presented [r]) : ∃ w, evalWord .of w = g := by
    obtain ⟨w, rfl⟩ := ((PresentedGroup.mk_surjective _).comp mk_surjective) g
    exact ⟨w, by simp [PresentedGroup.mk_eq_lift, evalWord]⟩
  choose spell hspell using fun i ε => onto (f (evalWord .of [(i, ε)]))
  have value (w : Word n) : evalWord .of (w.flatMap fun l => spell l.1 l.2) = f (evalWord .of w) := by
    induction w with
    | nil => simp
    | cons l w ih => obtain ⟨i, _ | _⟩ := l <;> simp [ih, hspell]
  refine not_isDecidable_of_reduction unsolvable (·.flatMap fun l => spell l.1 l.2)
    (by computable) (fun w => ?_) (computablePred_iff_isDecidable.1 (magnus [r] le_rfl))
  rw [Set.mem_ofPred_eq, mem_wordProblem, mem_wordProblem, value, map_eq_one_iff f hf]

/-- For one generator and one relator, an algorithm does decide triviality: the exponent sum has to be `±1`. -/
theorem triviality_decidable_one : ComputablePred fun R : Fin 1 → Word 1 => Subsingleton (Presented (List.ofFn R)) := by
  have value {G : Type} [Group G] (x : Fin 1 → G) (r : Word 1) :
      evalWord x r = x 0 ^ r.countP (·.2) / x 0 ^ r.countP (!·.2) := by
    induction r with
    | nil => simp
    | cons l r ih =>
      obtain ⟨i, _ | _⟩ := l <;> obtain rfl := Subsingleton.elim i 0 <;> simp [ih, div_eq_mul_inv] <;> group
  rw [computablePred_iff_isDecidable]
  refine .congr (A := {R | (R 0).countP (·.2) = (R 0).countP (!·.2) + 1 ∨ (R 0).countP (!·.2) = (R 0).countP (·.2) + 1})
    (by computable) fun R => ?_
  obtain ⟨r, rfl⟩ : ∃ r, R = ![r] := ⟨R 0, funext fun i => by simp [Subsingleton.elim i 0]⟩
  simp only [Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, subsingleton_iff_generators,
    Fin.forall_fin_one]
  constructor
  · intro trivial
    let d : ℤ := r.countP (·.2) - r.countP (!·.2)
    have holds : ∀ s ∈ [r], evalWord (fun _ => Multiplicative.ofAdd (1 : ZMod d.natAbs)) s = 1 := by
      simpa [value, ← ofAdd_nsmul, ← ofAdd_sub, d] using (ZMod.intCast_zmod_eq_zero_iff_dvd d d.natAbs).2 (by simp)
    have : d.natAbs = 1 := ZMod.subsingleton_iff.1 <| subsingleton_of_zero_eq_one <| Eq.symm <| by
      simpa using (congrArg (Presented.toGroup holds) trivial).trans (map_one _)
    omega
  · have := (value _ r).symm.trans (Presented.relator (R := [r]) (.head _))
    show _ → (PresentedGroup.of 0 : Presented [r]) = 1
    rintro (h | h) <;> simpa [h, pow_succ', div_eq_mul_inv, ← mul_assoc] using this

universe u in
/-- The universal group contains the finitely presented groups of every universe. -/
theorem universal_group_of_universe : ∃ r s : Word 2, ∀ (G : Type u) [Group G] [Group.IsFinitelyPresented G],
    ∃ f : G →* Presented [r, s], Function.Injective f := by
  obtain ⟨r, s, universal⟩ := universal_group
  refine ⟨r, s, fun G _ h => ?_⟩
  obtain ⟨k, S, hS, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have := hS.to_subtype
  obtain ⟨f, hf⟩ := universal (PresentedGroup S)
  exact ⟨f.comp e, hf.comp e.injective⟩

/-! ## The groups of equation (1.1) -/

/-- For `n = 1` and `W = t ℓ⁻¹` the relators are `p⁻² t p² t⁻²` and `p t p⁻¹ t p⁻¹ t p⁻⁴`. -/
theorem balancedRelators_spelled : balancedRelators 1 [(0, true), (1, false)] =
    ![.mk [(0, false), (0, false), (1, true), (0, true), (0, true), (1, false), (1, false)],
      .mk [(0, true), (1, true), (0, false), (1, true), (0, false), (1, true), (0, false), (0, false), (0, false),
        (0, false)]] := by
  decide

/-- For the empty word the group is trivial. -/
theorem balancedGroup_empty (n : ℕ) : Subsingleton (BalancedGroup n []) := by
  obtain ⟨first, second⟩ := balancedRelations_image (.id (BalancedGroup n []))
  have hp : (.of 0 : BalancedGroup n []) = 1 := by simpa [pow_succ] using second
  exact subsingleton_iff_generators.2 (Fin.forall_fin_two.2 ⟨hp, first.eq_one_of_commute (by simp [hp])⟩)

/-- For `W = ℓ⁻¹` the group maps onto `ℤ/5`, so it meets neither conclusion of Theorem 1.2. -/
theorem balancedGroup_not_perfect (n : ℕ) : ¬Group.IsPerfect (BalancedGroup n [(1, false)]) := fun _ => by
  have holds := (lift_balancedRelators (n := n) (W := [(1, false)]) ![Multiplicative.ofAdd (1 : ZMod 5), 1]).2
    ⟨by simp [BaumslagSolitar], by decide⟩
  have := Abelianization.commutator_subset_ker (PresentedGroup.toGroup holds)
    (Group.IsPerfect.mem_commutator (g := PresentedGroup.of 0))
  simp at this
  exact absurd this (by decide)

/-! ## Algorithms can read their input -/

/-- A tuple of relators can be turned into the list of them. -/
theorem computable_relators (k : ℕ) : Computable fun R : Fin k → Word k => List.ofFn R :=
  TuringComputable.computable (by computable)

/-- A finite set of faces can be turned into a list of lists of vertices. -/
theorem computable_faces : ∃ list : Finset (Finset ℕ) → List (List ℕ), Computable list ∧
    ∀ s, ((list s).map List.toFinset).toFinset = s :=
  ⟨fun s => (sorted s).map sorted, TuringComputable.computable (by computable), fun s => by ext; simp [sorted]⟩

/-- So contractibility is also undecidable when the faces are given as lists. -/
theorem contractibility_undecidable_of_lists : ¬∃ algorithm : List (List ℕ) →. Bool, Partrec algorithm ∧
    ∀ (K : FiniteComplex) (L : List (List ℕ)), (L.map List.toFinset).toFinset = K.finite.toFinset →
      K.HasDimension 2 → K.IsAcyclic → ∃ answer ∈ algorithm L, (answer = true ↔ ContractibleSpace K.realization) :=
  fun ⟨_, partrec, correct⟩ =>
    have ⟨_, computable, faces⟩ := computable_faces
    contractibility_is_undecidable ⟨_, partrec.comp computable, fun K => correct K _ (faces _)⟩

/-! ## Acyclic complexes -/

/-- The solid triangle is an acyclic 2-complex that is contractible. Some other acyclic 2-complex is not. -/
theorem exists_acyclic_not_contractible :
    ∃ K : FiniteComplex, K.HasDimension 2 ∧ K.IsAcyclic ∧ ¬ContractibleSpace K.realization := by
  by_contra! all
  exact contractibility_is_undecidable ⟨_, (Computable.const true).partrec,
    fun K dimension acyclic => ⟨true, Part.mem_some _, by simp [all K dimension acyclic]⟩⟩

/-- A disc whose rim is wrapped `n` times around a circle is acyclic only for `n = 1`. So acyclicity sees torsion of every
order, as in the projective plane, where `n = 2`. -/
theorem isAcyclic_power_iff (n : ℕ) :
    (presentationComplex ([.replicate n (0, true)] : List (Word 1))).IsAcyclic ↔ n = 1 := by
  rw [presentationComplex_isAcyclic_iff Nat.one_pos rfl]
  refine ⟨fun _ => ?_, ?_⟩
  · have holds : ∀ r ∈ ([.replicate n (0, true)] : List (Word 1)),
        evalWord (fun _ => Multiplicative.ofAdd (1 : ZMod n)) r = 1 := by
      simp [evalWord, ← ofAdd_nsmul]
    have := Abelianization.commutator_subset_ker (Presented.toGroup holds)
      (Group.IsPerfect.mem_commutator (g := PresentedGroup.of 0))
    exact ZMod.subsingleton_iff.1 (subsingleton_of_zero_eq_one (Eq.symm (by simpa using this)))
  · rintro rfl
    have : Subsingleton (Presented ([.replicate 1 (0, true)] : List (Word 1))) :=
      subsingleton_iff_generators.2 fun i => by
        simpa [evalWord, Subsingleton.elim i 0] using Presented.relator (R := [.replicate 1 (0, true)]) (.head _)
    infer_instance

/-! ## Andrews–Curtis moves -/

/-- No moves trivialize a presentation of `ℤ`. -/
theorem not_trivializedIn (n : ℕ) : ¬TrivializedIn n (of 0, 1) := fun h => by
  have := TrivializedIn.trivial (r := [(0, true)]) (s := []) h
  have holds : ∀ r ∈ ([[(0, true)], []] : List (Word 2)), evalWord ![1, Multiplicative.ofAdd (1 : ℤ)] r = 1 := by decide
  simpa using congrArg (Presented.toGroup holds) (Subsingleton.elim (.of 1) 1)

end TwoRelators
