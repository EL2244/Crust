import ThreeXors.Pads.TwoPartDecomposition.PolynomialsInFunctions

/-! Each player holds a subspace. A vector held by all but at most `Δ` players is called an atom, and `Shared` is
the span of the atoms. A monomial of degree `D` in atoms is missed by at most `D Δ` players (`Shared.poly_le`). -/

open scoped Classical

section
noncomputable section

namespace Pke.NormalForm

variable {Ω ι : Type}

theorem poly_span_range {I : Type} (v : I → Ω → F2) (d : ℕ) : Poly d (Submodule.span F2 (Set.range v)) =
    Submodule.span F2 (Set.range fun S : {S : Finset I // S.card ≤ d} => ∏ i ∈ S.1, v i) :=
  (Poly.span_range ..).trans (congrArg _ (Set.ext fun f => by simp [eq_comm]))

theorem Poly.span_set (d : ℕ) (G : Set (Ω → F2)) :
    Poly d (Submodule.span F2 G) =
      Submodule.span F2 {f | ∃ S : Finset (Ω → F2), S.card ≤ d ∧ ↑S ⊆ G ∧ f = ∏ g ∈ S, g} := by
  classical
  have h := Poly.span_range d (Subtype.val : G → Ω → F2)
  rw [Subtype.range_coe] at h
  rw [h]
  congr 1
  ext f
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map (Function.Embedding.subtype _), by simpa using hS, fun g hg => ?_, by simp⟩
    exact Finset.property_of_mem_map_subtype S hg
  · rintro ⟨S, hS, hG, rfl⟩
    refine ⟨S.subtype (· ∈ G), ?_, (Finset.prod_subtype_of_mem (fun g => g) fun g hg => hG hg).symm⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans hS

/-- A polynomial of degree at most `b` in functions of degree at most `a` has degree at most `a * b`. -/
theorem Poly.le_degLE [Bits Ω] {a : ℕ} {U : Submodule F2 (Ω → F2)} (h : U ≤ degLE Ω F2 a) (b : ℕ) :
    Poly b U ≤ degLE Ω F2 (a * b) := by
  induction b with
  | zero => exact Submodule.one_le.2 (DegLE.const 1)
  | succ b ih =>
    exact Submodule.mul_le.2 fun f hf g hg =>
      DegLE.mul (ih hf) ((sup_le (Submodule.one_le.2 (DegLE.const 1)) h : _ ≤ degLE Ω F2 a) hg)

section Bilinear
variable {I J L M : Type} [Fintype I] [Fintype J] [AddCommGroup M] [Module F2 M]

theorem bilinOf_single [DecidableEq J] (c : I → J → M) (t : I → F2) (j : J) :
    bilinOf c t (Pi.single j 1) = ∑ i, t i • c i j := by
  rw [bilinOf, Fintype.linearCombination_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, Fintype.linearCombination_apply_single, one_smul]

end Bilinear

end Pke.NormalForm
end
end

noncomputable section

namespace Pke.NormalForm

variable {M M' K K' : Type} [AddCommGroup M] [Module F2 M] [AddCommGroup M'] [Module F2 M']

/-- The span of the vectors missed by at most `Δ` players. -/
def Shared (Δ : ℕ) (U : K → Submodule F2 M) : Submodule F2 M :=
  Submodule.span F2 {g | {v | g ∉ U v}.ncard ≤ Δ}

theorem mem_shared {Δ : ℕ} {U : K → Submodule F2 M} {g : M} (h : {v | g ∉ U v}.ncard ≤ Δ) : g ∈ Shared Δ U :=
  Submodule.subset_span h

/-- The space of each player can be intersected with the span of the atoms without loss. -/
theorem Shared.le_shared_inf {Δ : ℕ} {U : K → Submodule F2 M} : Shared Δ U ≤ Shared Δ fun v => Shared Δ U ⊓ U v :=
  Submodule.span_mono fun g hg => by simpa [mem_shared hg] using hg

variable [Finite K] [Finite K']

theorem Shared.mono {Δ Δ' : ℕ} {U U' : K → Submodule F2 M} (h : Δ ≤ Δ') (hU : ∀ v, U v ≤ U' v) :
    Shared Δ U ≤ Shared Δ' U' := by
  refine Submodule.span_mono fun g hg => le_trans (Set.ncard_le_ncard ?_) (le_trans hg h)
  exact fun v hv hv' => hv (hU v hv')

omit [Finite K] in
theorem Shared.le_iSup {Δ : ℕ} {U : K → Submodule F2 M} (h : Δ < Nat.card K) : Shared Δ U ≤ ⨆ v, U v := by
  refine Submodule.span_le.2 fun g hg => ?_
  obtain ⟨v, hv⟩ := exists_notMem_of_ncard_lt (lt_of_le_of_lt hg h)
  exact Submodule.mem_iSup_of_mem v (not_not.1 hv)

omit [Finite K'] in
/-- `Shared` written as a sum indexed by the small sets of missing players. -/
theorem shared_eq_iSup {Δ : ℕ} {U : K → Submodule F2 M} (hΔ : Δ < Nat.card K) :
    Shared Δ U = ⨆ T : {T : Finset K // T.card ≤ Δ}, (⨆ v, U v) ⊓ ⨅ v ∉ T.1, U v := by
  refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (iSup_le fun T g hg => mem_shared ?_)
  · refine Submodule.mem_iSup_of_mem ⟨(Set.toFinite {v | g ∉ U v}).toFinset, ?_⟩
      (Submodule.mem_inf.2 ⟨Shared.le_iSup hΔ (mem_shared hg), by simp⟩)
    rwa [← Set.ncard_eq_toFinset_card]
  · refine le_trans (Set.ncard_le_ncard (t := T.1) fun v hv => by_contra fun hT => hv ?_) (by simpa using T.2)
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hg).2 v) hT

/-- Super-players: each `T k` is a set of players, and every player lies in at most `d` of these sets. -/
theorem Shared.superPlayers {Δ d : ℕ} {U : K → Submodule F2 M} {V : Submodule F2 M} (hU : ∀ v, U v ≤ V)
    (hΔ : Δ < Nat.card K) (T : K' → Set K) (hT : ∀ v, {k | v ∈ T k}.ncard ≤ d) :
    Shared Δ U ≤ Shared (Δ * d) fun k => V ⊓ ⨅ v ∈ T k, U v := by
  refine Submodule.span_mono fun g hg => ?_
  obtain ⟨v, hv⟩ := exists_notMem_of_ncard_lt (lt_of_le_of_lt hg hΔ)
  have hsub : {k | g ∉ V ⊓ ⨅ v ∈ T k, U v} ⊆ ⋃ v ∈ {v | g ∉ U v}, {k | v ∈ T k} := by
    intro k hk
    simpa [hU v (not_not.1 hv), and_comm] using hk
  exact (Set.ncard_le_ncard hsub).trans
    ((ncard_biUnion_le_mul (Set.toFinite _) fun v _ => hT v).trans (Nat.mul_le_mul_right d hg))

/-- A monotone map of subspaces that preserves sharing. -/
structure IsLift (Λ : Submodule F2 M → Submodule F2 M') : Prop where
  mono : Monotone Λ
  shared : ∀ {K : Type} [Finite K] {Δ : ℕ} {U : K → Submodule F2 M} {V : Submodule F2 M},
    V ≤ Shared Δ U → Λ V ≤ Shared Δ fun v => Λ (U v)

/-- Sending a space to the sum of its images under a family of linear maps and a fixed space `Y` is a lift. -/
theorem isLift_iSup_map_sup {C : Type} (e : C → M →ₗ[F2] M') (Y : Submodule F2 M') :
    IsLift fun V => (⨆ c, V.map (e c)) ⊔ Y where
  mono _ _ h := sup_le_sup_right (iSup_mono fun _ => Submodule.map_mono h) Y
  shared h := by
    refine sup_le (iSup_le fun c => (Submodule.map_mono h).trans ?_) fun y hy => mem_shared ?_
    · rw [Shared, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      refine mem_shared (le_trans (Set.ncard_le_ncard ?_) hg)
      exact fun v hv hv' =>
        hv (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem c (Submodule.mem_map_of_mem hv')))
    · simp [Submodule.mem_sup_right hy]

/-- At most `D Δ` players miss a monomial of degree `D` in atoms. -/
theorem Shared.poly_le {Ω : Type} {Δ D : ℕ} {U : K → Submodule F2 (Ω → F2)} :
    Poly D (Shared Δ U) ≤ Shared (D * Δ) fun v => Poly D (U v) := by
  rw [Shared, Poly.span_set, Submodule.span_le]
  rintro _ ⟨S, hS, hG, rfl⟩
  have hsub : {v | ∏ g ∈ S, g ∉ Poly D (U v)} ⊆ ⋃ g ∈ (S : Set (Ω → F2)), {v | g ∉ U v} := by
    intro v hv
    by_contra! h
    refine hv (Poly.mono (d := ∑ _g ∈ S, 1) (by simpa using hS) le_rfl (Poly.prod_mem S _ _ fun g hg => ?_))
    exact Poly.le_poly le_rfl _ ((by simpa using h : ∀ g ∈ S, g ∈ U v) g hg)
  refine mem_shared ((Set.ncard_le_ncard hsub).trans ((ncard_biUnion_le_mul S.finite_toSet hG).trans ?_))
  exact Nat.mul_le_mul_right Δ (by simpa using hS)

end Pke.NormalForm
