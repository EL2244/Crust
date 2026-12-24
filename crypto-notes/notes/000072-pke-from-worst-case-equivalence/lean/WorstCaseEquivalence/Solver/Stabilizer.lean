import WorstCaseEquivalence.Lattice.GroupAlgebra
import WorstCaseEquivalence.Lattice.Notions

/-!
# The algebra of the matrices that preserve a code

This is the mathematics of Lemma 9.2, by another route. The paper splits `Kⁿ` into absolutely irreducible modules, which takes
Rónyai's algorithm and a larger field. Here everything is read off the algebra `B` of the combinations of elements of `G`, over
the prime field, that map the code into itself. There are two cases.

* The form `tr (X Y)` on `B` is nondegenerate. Then some matrix commutes with `B` but not with `G`. It is a feature, like the
  paper's projection onto the code.
* The form has a radical. Then the vectors that the radical kills form a subspace that `G` does not fix. It is a *summand*,
  which here means the image of a projection in the group ring.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix

variable {n : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] {G : Subgroup (Perm (Fin n))} {g : Perm (Fin n)}
  {B J : Submodule F (Square F n)} {X Y : Square F n}

/-- The form `tr (X Y)`. -/
def traceForm : LinearMap.BilinForm F (Square F n) := (LinearMap.mul F (Square F n)).flip.compr₂ (traceLinearMap (Fin n) F F)

@[simp] theorem traceForm_apply : traceForm Y X = (X * Y).trace := rfl

/-- The radical of that form on `B`. -/
def traceRadical (B : Submodule F (Square F n)) : Submodule F (Square F n) := B ⊓ traceForm.orthogonal B

/-- The vectors that every matrix of `J` sends to zero. -/
def killedBy (J : Submodule F (Square F n)) : LinearCode F (Fin n) := J.orthogonalBilin (mulVecBilin F F)

theorem mem_killedBy {v : Fin n → F} : v ∈ killedBy J ↔ ∀ X ∈ J, X *ᵥ v = 0 := Iff.rfl

/-! ## An algebra without a radical -/

/-- An algebra without a radical is semisimple, since the elements of its Jacobson radical are nilpotent, and so have trace zero. -/
private theorem isSemisimpleRing_of_traceRadical (A : Subalgebra F (Square F n)) (h : traceRadical A.toSubmodule = ⊥) :
    IsSemisimpleRing A := by
  have := IsArtinianRing.of_finite F A
  obtain ⟨k, nil⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun X hX => Subtype.ext (h.le ⟨X.2, fun Y hY => ?_⟩))
  have : (⟨Y, hY⟩ * X) ^ k = 0 := nil.le (Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hX) k)
  exact (trace_mul_comm ..).trans (isNilpotent_trace_of_isNilpotent ⟨k, congrArg Subtype.val this⟩).eq_zero

/-- By Jacobson's density theorem, an algebra without a radical contains every matrix that commutes with all that commutes
with the algebra. -/
theorem mem_of_commutes (one : 1 ∈ B) (mul : ∀ X ∈ B, ∀ Y ∈ B, X * Y ∈ B) (h : traceRadical B = ⊥)
    (commutes : ∀ P, (∀ Y ∈ B, Y * P = P * Y) → X * P = P * X) : X ∈ B := by
  classical
  obtain ⟨A, rfl⟩ : ∃ A : Subalgebra F (Square F n), A.toSubmodule = B := ⟨B.toSubalgebra one fun X Y hX => mul X hX Y, rfl⟩
  have := isSemisimpleRing_of_traceRadical A h
  have comm (φ : Module.End A (Fin n → F)) (v) : X *ᵥ φ v = φ (X *ᵥ v) := by
    obtain ⟨P, hP⟩ : ∃ P : Square F n, ∀ v, P *ᵥ v = φ v := ⟨_, LinearMap.toMatrix'_mulVec (φ.restrictScalars F)⟩
    simp only [← hP, mulVec_mulVec]
    rw [commutes P fun Y hY => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, hP]; exact (φ.map_smul ⟨Y, hY⟩ v).symm]
  obtain ⟨Y, hY⟩ := jacobson_density (R := A) ⟨⟨(X *ᵥ ·), mulVec_add X⟩, comm⟩ (Finset.univ.image (Pi.single · 1))
  exact (ext_of_mulVec_single fun i => hY _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) : X = Y.1) ▸ Y.2

/-! ## An algebra with a radical -/

theorem mul_mem_traceRadical (mul : ∀ X ∈ B, ∀ Y ∈ B, X * Y ∈ B) (hX : X ∈ traceRadical B) (hY : Y ∈ B) :
    X * Y ∈ traceRadical B := ⟨mul X hX.1 Y hY, fun Z hZ => (congrArg trace (mul_assoc X Y Z)).trans (hX.2 _ (mul Y hY Z hZ))⟩

/-- An element of the radical fixes no vector `v ≠ 0`. Those that did would form a finite semigroup, so one of them would be a
projection, and it would have trace zero. -/
private theorem eq_zero_of_radical_fixes [Finite F] (hF : CharAbove F n) (mul : ∀ X ∈ B, ∀ Y ∈ B, X * Y ∈ B)
    (hX : X ∈ traceRadical B) {v : Fin n → F} (fixed : X *ᵥ v = v) : v = 0 := by
  let _ : TopologicalSpace (Square F n) := ⊥
  have : DiscreteTopology (Square F n) := ⟨rfl⟩
  obtain ⟨P, ⟨mem, eq⟩, idem⟩ := exists_idempotent_in_compact_subsemigroup (fun _ => continuous_of_discreteTopology)
    {P | P ∈ traceRadical B ∧ P *ᵥ v = v} ⟨X, hX, fixed⟩ (Set.toFinite _).isCompact
    fun P hP P' hP' => ⟨mul_mem_traceRadical mul hP.1 hP'.1.1, by rw [← mulVec_mulVec, hP'.2, hP.2]⟩
  rw [← eq, hF.eq_zero_of_trace_eq_zero idem (by rw [← idem]; exact mem.2 _ mem.1), zero_mulVec]

/-- The radical is nilpotent. In particular, if it kills all that its square kills, then it is zero. -/
private theorem traceRadical_eq_bot [Finite F] (hF : CharAbove F n) (mul : ∀ X ∈ B, ∀ Y ∈ B, X * Y ∈ B)
    (h : ∀ X ∈ traceRadical B, ∀ v, X *ᵥ v ∈ killedBy (traceRadical B) → X *ᵥ v = 0) : traceRadical B = ⊥ := by
  suffices ∀ v, ∀ X ∈ traceRadical B, X *ᵥ v = 0 from
    (Submodule.eq_bot_iff _).2 fun X hX => ext_iff_mulVec.2 fun v => by rw [this v X hX, zero_mulVec]
  intro v
  induction hk : ((· *ᵥ v) '' (traceRadical B : Set (Square F n))).ncard using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    intro X hX
    by_cases fixed : ∃ Y ∈ traceRadical B, Y *ᵥ (X *ᵥ v) = X *ᵥ v
    · obtain ⟨Y, hY, eq⟩ := fixed
      exact eq_zero_of_radical_fixes hF mul hY eq
    refine h X hX v (ih _ (hk ▸ Set.ncard_lt_ncard ⟨?_, fun sub => fixed (sub ⟨X, hX, rfl⟩)⟩) _ rfl)
    rintro _ ⟨Y, hY, rfl⟩
    exact ⟨Y * X, mul_mem_traceRadical mul hY hX.1, (mulVec_mulVec ..).symm⟩

/-- By Maschke's theorem, the elements of the group algebra that vanish on `D` have a right identity. -/
private theorem exists_right_identity (hF : CharAbove F n) (G : Subgroup (Perm (Fin n))) (D : LinearCode F (Fin n)) :
    ∃ P ∈ groupAlgebra F G, (∀ v ∈ D, P *ᵥ v = 0) ∧ ∀ X ∈ groupAlgebra F G, (∀ v ∈ D, X *ᵥ v = 0) → X * P = X := by
  obtain ⟨P, ⟨mem, -, kills⟩, identity⟩ := hF.exists_left_identity (G := G)
    (I := (equations G ⊤ D).comap (transposeLinearEquiv (Fin n) (Fin n) F F).toLinearMap)
    (fun X hX => groupAlgebra.transpose_mem hX.1) fun X hX g hg => by
      show (X * permMatrix F g)ᵀ ∈ equations G ⊤ D
      rw [transpose_mul]
      exact ⟨mul_mem (groupAlgebra.transpose_mem (groupAlgebra.perm_mem hg)) hX.1, fun _ => trivial,
        fun v hv => by rw [← mulVec_mulVec, show Xᵀ *ᵥ v = 0 from hX.2.2 v hv, mulVec_zero]⟩
  exact ⟨Pᵀ, mem, kills, fun X hX h => by simpa using congrArg transpose (identity Xᵀ ⟨hX, fun _ => trivial, h⟩)⟩

theorem isSummand_killedBy (hF : CharAbove F n) (le : J ≤ (groupAlgebra F G).toSubmodule) : IsSummand G (killedBy J) := by
  obtain ⟨P, mem, kills, identity⟩ := exists_right_identity hF G (killedBy J)
  refine ⟨1 - P, sub_mem (one_mem _) mem, by simp [mul_sub, sub_mul, identity P mem kills], le_antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_killedBy.2 fun X hX => ?_
    rw [mulVecLin_apply, mulVec_mulVec, mul_sub, identity X (le hX) fun v hv => hv X hX]
    simp
  · exact ⟨v, by rw [mulVecLin_apply, sub_mulVec, kills v hv]; simp⟩

/-- **A radical breaks the symmetry.** If `G` fixed the vectors that the radical kills, they would have an invariant
complement. The radical would kill nothing there, although it is nilpotent. -/
theorem not_fixes_killedBy [Finite F] (hF : CharAbove F n) (le : B ≤ (groupAlgebra F G).toSubmodule)
    (mul : ∀ X ∈ B, ∀ Y ∈ B, X * Y ∈ B) (radical : traceRadical B ≠ ⊥) : ¬Fixes G (killedBy (traceRadical B)) := fun fixes => by
  obtain ⟨P, mem, kills, identity⟩ := exists_right_identity hF G (killedBy (traceRadical B))
  have invariant (g) (hg : g ∈ G) : P * permMatrix F g * P = P * permMatrix F g :=
    identity _ (mul_mem mem (groupAlgebra.perm_mem hg)) fun v hv => by
      rw [← mulVec_mulVec, permMatrix_mulVec]
      exact kills _ ((fixes g⁻¹ (G.inv_mem hg)).ge hv)
  refine radical (traceRadical_eq_bot hF mul fun X hX v killed => ?_)
  have right : X * P = X := identity X (le hX.1) fun v hv => hv X hX
  have left : P * X - X = 0 := hF.eq_zero_of_forall_trace (sub_mem (mul_mem mem (le hX.1)) (le hX.1)) fun g hg => by
    rw [sub_mul, trace_sub, sub_eq_zero, ← trace_mul_cycle, ← right, mul_assoc X, mul_assoc X, invariant g hg]
  rw [← sub_eq_zero.1 left, ← mulVec_mulVec, kills _ killed]

/-! ## The matrices that map one code into another -/

/-- The image of a word under a matrix over the prime field. -/
def imageOfWord (c : Fin n → K) : Square F n →ₗ[F] Fin n → K := (mulVecBilin F F).flip c ∘ₗ (Algebra.linearMap F K).mapMatrix

theorem imageOfWord_apply (c : Fin n → K) : imageOfWord c X = X.map (algebraMap F K) *ᵥ c := rfl

/-- The matrices of `A` that map `C` into `C'`. -/
def mapsInto (A : Submodule F (Square F n)) (C C' : LinearCode K (Fin n)) : Submodule F (Square F n) where
  carrier := {X | X ∈ A ∧ ∀ c ∈ C, imageOfWord c X ∈ C'}
  zero_mem' := by simp
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a _ h := ⟨A.smul_mem a h.1, fun c hc => by rw [map_smul]; exact C'.smul_of_tower_mem a (h.2 c hc)⟩

variable {A : Subalgebra F (Square F n)} {C C' C'' : LinearCode K (Fin n)}

theorem mul_mem_mapsInto (hX : X ∈ mapsInto A.toSubmodule C' C'') (hY : Y ∈ mapsInto A.toSubmodule C C') :
    X * Y ∈ mapsInto A.toSubmodule C C'' := by
  refine ⟨A.mul_mem hX.1 hY.1, fun c hc => ?_⟩
  rw [imageOfWord_apply, Matrix.map_mul, ← mulVec_mulVec]
  exact hX.2 _ (hY.2 c hc)

theorem perm_mem_mapsInto (hg : g ∈ G) (h : g • C = C') : permMatrix F g ∈ mapsInto (groupAlgebra F G).toSubmodule C C' :=
  ⟨groupAlgebra.perm_mem hg, fun c hc => by
    simpa [imageOfWord_apply, permMatrix_map, permMatrix_mulVec, ← h, mem_smul_code, Function.comp_def] using hc⟩

/-- The summand of a code: the vectors that are killed by the radical of the algebra that preserves the code. -/
def summandOf (A : Submodule F (Square F n)) (C : LinearCode K (Fin n)) : LinearCode F (Fin n) :=
  killedBy (traceRadical (mapsInto A C C))

/-- The summand is permuted along with the code. -/
theorem smul_summandOf (hg : g ∈ G) (h : g • C = C') :
    g • summandOf (groupAlgebra F G).toSubmodule C = summandOf (groupAlgebra F G).toSubmodule C' := by
  have maps {g v} {C C' : LinearCode K (Fin n)} (hg : g ∈ G) (h : g • C = C')
      (hv : v ∈ summandOf (groupAlgebra F G).toSubmodule C) :
      permMatrix F g *ᵥ v ∈ summandOf (groupAlgebra F G).toSubmodule C' := mem_killedBy.2 fun X hX => by
    have forth := perm_mem_mapsInto (F := F) hg h
    have back := perm_mem_mapsInto (F := F) (G.inv_mem hg) (inv_smul_eq_iff.2 h.symm)
    have := mem_killedBy.1 hv _ ⟨mul_mem_mapsInto back (mul_mem_mapsInto hX.1 forth), fun Y hY => by
      rw [traceForm_apply, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
      exact hX.2 _ (mul_mem_mapsInto forth (mul_mem_mapsInto hY back))⟩
    simpa [← mul_assoc] using congrArg (permMatrix F g *ᵥ ·) this
  refine Submodule.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
  · simpa [permMatrix_mulVec] using maps hg h (mem_smul_code.1 hv)
  · simpa [permMatrix_mulVec, mem_smul_code, Function.comp_def] using maps (G.inv_mem hg) (inv_smul_eq_iff.2 h.symm) hv

/-- **The two cases of Lemma 9.2.** If `G` does not fix the code, then some matrix commutes with all that preserves the code
but not with `G`, or `G` does not fix the summand of the code. -/
theorem exists_matrix_or_summand [Finite F] (hF : CharAbove F n) (moved : ¬Fixes G C) :
    (∃ P, (∀ Y ∈ mapsInto (groupAlgebra F G).toSubmodule C C, Y * P = P * Y) ∧ ∃ g ∈ G, permMatrix F g * P ≠ P * permMatrix F g) ∨
      ¬Fixes G (summandOf (groupAlgebra F G).toSubmodule C) := by
  let B := mapsInto (groupAlgebra F G).toSubmodule C C
  have one : 1 ∈ B := permMatrix_one (R := F) (n := n) ▸ perm_mem_mapsInto G.one_mem (one_smul _ C)
  have mul (X) (hX : X ∈ B) (Y) (hY : Y ∈ B) : X * Y ∈ B := mul_mem_mapsInto hX hY
  by_cases radical : traceRadical B = ⊥
  swap
  · exact .inr (not_fixes_killedBy hF (fun _ h => h.1) mul radical)
  left
  by_contra! commutes
  have le (g) (hg : g ∈ G) : C ≤ g⁻¹ • C := fun c hc => by
    have : (permMatrix F g).map (algebraMap F K) *ᵥ c ∈ C :=
      (mem_of_commutes one mul radical fun P hP => commutes P hP g hg).2 c hc
    rwa [permMatrix_map, permMatrix_mulVec] at this
  refine moved fun g hg => le_antisymm (fun c hc => ?_) (le g⁻¹ (G.inv_mem hg))
  simpa [mem_smul_code, Function.comp_def] using le g hg (mem_smul_code.1 hc)

end WorstCaseEquivalence
