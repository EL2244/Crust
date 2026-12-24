import WorstCaseEquivalence.Solver.Stabilizer
import WorstCaseEquivalence.Background.FieldArithmetic
import WorstCaseEquivalence.Background.Subspaces
import Shared.Complexity.PermGroups.Rules

/-!
# From two codes to two features, or to two subspaces over the prime field

This is the algorithm that stands for Lemma 9.2. Given elements that span the group ring, each object of `Stabilizer.lean` is the
solution space of a linear system. The field `K` of the codes appears in the first of these systems, and nowhere after it.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Matrix PermGroups

/-! ## The two features -/

section Features
variable {n : ℕ} {F : Type} [Field F] {L : Submodule F (Square F n)} {g : Perm (Fin n)}

/-- One of the two matrices of which the vector `p` consists. -/
private def side (p : Bool × Fin n × Fin n → F) (b : Bool) : Square F n := of fun i j => p (b, i, j)

private theorem side_add (p p' : Bool × Fin n × Fin n → F) (b) : side (p + p') b = side p b + side p' b := rfl
private theorem side_smul (c : F) (p : Bool × Fin n × Fin n → F) (b) : side (c • p) b = c • side p b := rfl

/-- The pairs of matrices `(P, P')` such that `X P = P' X` for all `X` in `L`. -/
private def intertwined (L : Submodule F (Square F n)) : Submodule F (Bool × Fin n × Fin n → F) where
  carrier := {p | ∀ X ∈ L, X * side p false = side p true * X}
  zero_mem' X _ := (mul_zero X).trans (zero_mul X).symm
  add_mem' h h' X hX := by rw [side_add, side_add, mul_add, add_mul, h X hX, h' X hX]
  smul_mem' c _ h X hX := by rw [side_smul, side_smul, Matrix.mul_smul, Matrix.smul_mul, h X hX]

/-- The feature that lays the matrices on one side of all generating pairs on top of each other. -/
private def pairFeature [Coded F] (V : Submodule F (Bool × Fin n × Fin n → F)) (b : Bool) : Feature n :=
  .of fun i j k => generatorMatrix V k (b, i, j)

private theorem intertwines_iff {P P' : Square F n} :
    permMatrix F g * P = P' * permMatrix F g ↔ ∀ i j, P' (g i) (g j) = P i j := by
  rw [← Matrix.ext_iff, ← g.forall_congr_right]
  simp [permMatrix_mul_apply, mul_permMatrix_apply, eq_comm]

/-- A permutation in `L` maps the first feature to the second. -/
private theorem smul_pairFeature [Coded F] (h : permMatrix F g ∈ L) :
    g • pairFeature (intertwined L) false = pairFeature (intertwined L) true :=
  Feature.smul_of_eq_iff.2 fun i j => funext fun k => intertwines_iff.1 (generatorMatrix_mem (intertwined L) k _ h) i j

/-- A permutation that fixes the first feature commutes with the first matrix of every pair. -/
private theorem commutes_of_smul_eq [Coded F] {P P' : Square F n} (pair : ∀ X ∈ L, X * P = P' * X)
    (fixes : g • pairFeature (intertwined L) false = pairFeature (intertwined L) false) :
    permMatrix F g * P = P * permMatrix F g := by
  have mem : (fun x => cond x.1 P' P x.2.1 x.2.2) ∈ intertwined L := pair
  rw [← span_generatorMatrix (intertwined L), Submodule.mem_span_range_iff_exists_fun] at mem
  obtain ⟨c, hc⟩ := mem
  have entry (i j) : P i j = ∑ k, c k * generatorMatrix (intertwined L) k (false, i, j) :=
    (congrFun hc (false, i, j)).symm.trans (Finset.sum_apply ..)
  refine intertwines_iff.2 fun i j => ?_
  rw [entry, entry]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun (Feature.smul_of_eq_iff.1 fixes i j) k)

end Features

variable {α : Type} {e : α → Tree} {n : α → ℕ}

/-! ## Spaces of matrices, given by generators -/

section Spaces
variable {F κ μ : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] [∀ a, Fintype (μ a)]
  [∀ a, Coded (μ a)] {X : ∀ a, κ a → Square (F a) (n a)}

private theorem forall_mem_span {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] {v : ι → V} {f : V → F}
    (linear : IsLinearMap F f) : (∀ x ∈ Submodule.span F (Set.range v), f x = 0) ↔ ∀ i, f (v i) = 0 :=
  (Submodule.span_le (p := LinearMap.ker linear.mk')).trans Set.range_subset_iff

/-- Generators of the part of a space that satisfies some linear equations. -/
private theorem exists_generators (equation : ∀ a, μ a → Square (F a) (n a) → F a)
    (linear : ∀ a j, IsLinearMap (F a) (equation a j)) (hF : PField e F) (hn : PTime e n) (hμ : Listed e μ) (hX : PTime e X)
    (h : PTime e fun a j k => equation a j (X a k)) : ∃ Y : ∀ a, κ a → Square (F a) (n a), PTime e Y ∧ ∀ a Z,
      Z ∈ Submodule.span (F a) (Set.range (Y a)) ↔ Z ∈ Submodule.span (F a) (Set.range (X a)) ∧ ∀ j, equation a j Z = 0 := by
  have ⟨_, _, _, _⟩ := hF
  have hκ := hX.listed
  obtain ⟨V, hV, mem⟩ : ∃ V : ∀ a, Submodule (F a) (κ a → F a), PTime e V ∧
      ∀ a c, c ∈ V a ↔ ∀ j, (linear a j).mk' _ (∑ k, c k • X a k) = 0 :=
    ⟨_, ptime_ker_mulVecLin hF hκ h.matrixOf, fun a c => by
      simp only [map_sum, map_smul]
      simp [funext_iff, mulVec, dotProduct, mul_comm]⟩
  refine ⟨fun a i => ∑ k, generatorMatrix (V a) i k • X a k, by polytime, fun a Z => ?_⟩
  have span : Submodule.span (F a) (Set.range fun i => ∑ k, generatorMatrix (V a) i k • X a k) =
      (V a).map (Fintype.linearCombination (F a) (X a)) := by
    conv_rhs => rw [← span_generatorMatrix (V a), Submodule.map_span, ← Set.range_comp]
    rfl
  rw [span, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc, eq⟩ => ⟨⟨c, eq⟩, eq ▸ (mem a c).1 hc⟩, fun ⟨⟨c, eq⟩, h⟩ => ⟨c, (mem a c).2 (eq ▸ h), eq⟩⟩

private theorem exists_traceRadical (hF : PField e F) (hn : PTime e n) (hX : PTime e X) :
    ∃ Y : ∀ a, κ a → Square (F a) (n a), PTime e Y ∧
      ∀ a, Submodule.span (F a) (Set.range (Y a)) = traceRadical (.span (F a) (Set.range (X a))) := by
  have ⟨_, _, _, _⟩ := hF
  have hκ := hX.listed
  obtain ⟨Y, hY, mem⟩ := exists_generators (fun a k Z => (Z * X a k).trace) (fun _ _ => ⟨by simp [add_mul], by simp⟩) hF hn hκ hX
    (by polytime)
  exact ⟨Y, hY, fun a => Submodule.ext fun Z => (mem a Z).trans
    (and_congr_right' (forall_mem_span (f := fun Y => (Z * Y).trace) ⟨by simp [mul_add], by simp⟩).symm)⟩

private theorem ptime_killedBy (hF : PField e F) (hn : PTime e n) (hX : PTime e X) :
    PTime e fun a => killedBy (.span (F a) (Set.range (X a))) := by
  refine (ptime_iInf (V := fun a k => LinearMap.ker (X a k).mulVecLin) hF (.fin hn) hX.listed (by polytime)).congr fun a => ?_
  ext v
  rw [Submodule.mem_iInf]
  exact (Submodule.span_le (p := LinearMap.ker ((mulVecBilin (F a) (F a)).flip v))).trans Set.range_subset_iff

private theorem ptime_pairFeature (hF : PField e F) (hn : PTime e n) (hX : PTime e X) (b : Bool) :
    PTime e fun a => pairFeature (intertwined (.span (F a) (Set.range (X a)))) b := by
  have ⟨_, _, _, _⟩ := hF
  have hκ := hX.listed
  have pairs : PTime e fun a => intertwined (.span (F a) (Set.range (X a))) := by
    refine ptime_solutions (κ := fun a => Fin (n a) × Fin (n a) × κ a)
      (fun a x => IsLinearMap.mk' (fun p => (X a x.2.2 * side p false - side p true * X a x.2.2) x.1 x.2.1)
        ⟨fun _ _ => by simp [side_add, mul_add, add_mul]; ring, by simp [side_smul, mul_sub]⟩)
      hF (by polytime) (by polytime) ?_ fun a p => ?_
    · simp only [IsLinearMap.mk'_apply, Matrix.sub_apply, Matrix.mul_apply, side, of_apply]
      polytime
    · have linear (i j) := forall_mem_span (F := F a) (v := X a) (f := fun Y => (Y * side p false - side p true * Y) i j)
        ⟨fun _ _ => by simp [mul_add, add_mul]; ring, by simp [mul_sub]⟩
      simp only [Prod.forall, IsLinearMap.mk'_apply, ← linear]
      exact ⟨fun h i j Y hY => by simp [h Y hY], fun h Y hY => sub_eq_zero.1 (Matrix.ext fun i j => h i j Y hY)⟩
  polytime
  exact show PTime (Complexity.ext (Complexity.ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p k =>
    generatorMatrix (intertwined (.span (F p.1.1) (Set.range (X p.1.1)))) k (b, p.1.2, p.2) by polytime

/-- A matrix maps `C` into `C'` if the image of each generator passes each parity check. Each check is one equation over the
prime field for each coefficient of an element of `K`. -/
private theorem exists_mapsInto {K : α → GivenField} {X : ∀ a, κ a → Square (𝔽 (K a).q) (n a)}
    {C C' : ∀ a, LinearCode (K a) (Fin (n a))} (hn : PTime e n) (hK : PTime e K) (hX : PTime e X) (hC : PTime e C)
    (hC' : PTime e C') : ∃ Y : ∀ a, κ a → Square (𝔽 (K a).q) (n a), PTime e Y ∧
      ∀ a, Submodule.span _ (Set.range (Y a)) = mapsInto (.span (𝔽 (K a).q) (Set.range (X a))) (C a) (C' a) := by
  have hK' := pfield_givenField hK
  have ⟨_, _, _, _⟩ := hK'
  have := ptime_fieldDegree hK
  have hκ := hX.listed
  obtain ⟨Y, hY, mem⟩ := exists_generators (μ := fun a => Fin (n a) × Fin (n a) × Fin (K a).modulus.natDegree)
    (fun a x Z => (K a).ofVector.symm (generatorMatrix (C' a).perp x.2.1 ⬝ᵥ imageOfWord (generatorMatrix (C a) x.1) Z) x.2.2)
    (fun _ _ => ⟨by simp, by simp⟩) (pfield_primeField (btime_characteristic hK)) hn (by polytime) hX (by
      simp only [imageOfWord_apply, mulVec, dotProduct, map_apply]
      polytime [ptime_toVector, ptime_algebraMap])
  refine ⟨Y, hY, fun a => Submodule.ext fun Z => (mem a Z).trans (and_congr_right' ?_)⟩
  refine Iff.trans ?_ (le_iff_generatorMatrix (D := C a) (V := (C' a).comap (Z.map (algebraMap _ (K a))).mulVecLin)).symm
  simp only [Prod.forall, Submodule.mem_comap, mem_iff_parityChecks (D := C' a)]
  exact forall₂_congr fun i j => funext_iff.symm.trans (K a).ofVector.symm.map_eq_zero_iff

end Spaces

variable {K : α → GivenField} {G : ∀ a, Subgroup (Perm (Fin (n a)))} {Γ : ∀ a, Finset (Perm (Fin (n a)))}
  {C C' : ∀ a, LinearCode (K a) (Fin (n a))}

/-- **In place of Lemma 9.2.** From two equivalent codes, linear algebra gives two features and two subspaces over the prime
field, both matched by every equivalence. If `G` does not fix the first code, then one of the pairs is informative. -/
theorem exists_split (hn : PTime e n) (hK : PTime e K) (hΓ : PTime e Γ) (hC : PTime e C) (hC' : PTime e C') :
    ∃ (x x' : ∀ a, Feature (n a)) (D D' : ∀ a, LinearCode (𝔽 (K a).q) (Fin (n a))),
      PTime e x ∧ PTime e x' ∧ PTime e D ∧ PTime e D' ∧ ∀ a, n a < (K a).q → Spans (Γ a) (G a) → ∀ g ∈ G a, g • C a = C' a →
        g • x a = x' a ∧ g • D a = D' a ∧ IsSummand (G a) (D a) ∧
          (¬Fixes (G a) (C a) → ¬Fixes (G a) (x a) ∨ ¬Fixes (G a) (D a)) := by
  have hF := pfield_primeField (btime_characteristic hK)
  have ⟨_, _, _, _⟩ := hF
  have := Listed.coeFinset hΓ
  have hA : PTime e fun a (g : Γ a) => permMatrix (𝔽 (K a).q) g.1 := by polytime
  have summand {C : ∀ a, LinearCode (K a) (Fin (n a))} (hC : PTime e C) :
      PTime e fun a => summandOf (.span (𝔽 (K a).q) (Set.range fun g : Γ a => permMatrix _ g.1)) (C a) := by
    obtain ⟨B, hB, spanB⟩ := exists_mapsInto hn hK hA hC hC
    obtain ⟨J, hJ, spanJ⟩ := exists_traceRadical hF hn hB
    exact (ptime_killedBy hF hn hJ).congr fun a => by rw [spanJ, spanB, summandOf]
  obtain ⟨L, hL, spanL⟩ := exists_mapsInto hn hK hA hC hC'
  refine ⟨_, _, _, _, ptime_pairFeature hF hn hL false, ptime_pairFeature hF hn hL true, summand hC, summand hC', ?_⟩
  intro a lt spans g hg solves
  have char : CharAbove (𝔽 (K a).q) (n a) := charAbove_of_lt lt
  simp only [spanL, spans.span_eq]
  refine ⟨smul_pairFeature (perm_mem_mapsInto hg solves), smul_summandOf hg solves, isSummand_killedBy char fun _ h => h.1.1,
    fun moved => (exists_matrix_or_summand char moved).imp_left ?_⟩
  -- A matrix `P` that commutes with all that preserves `C` is paired with `g P g⁻¹`.
  rintro ⟨P, commutes, h, hh, ne⟩ fixes
  refine ne (commutes_of_smul_eq (P' := permMatrix _ g * P * permMatrix _ g⁻¹) (fun X hX => ?_) (fixes h hh))
  rw [mul_assoc, mul_assoc, ← commutes _ (mul_mem_mapsInto (perm_mem_mapsInto (inv_mem hg) (inv_smul_eq_iff.2 solves.symm)) hX)]
  simp [← mul_assoc]

end WorstCaseEquivalence
