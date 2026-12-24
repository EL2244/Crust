import FourSphere.Homology.Chains

/-!
# Homology is cycles modulo boundaries

Mathlib shows that the homology of a simplicial set can be computed from its nondegenerate simplices. For a complex these are
the faces, each with its vertices in increasing order. So the chains of `Homology/Chains` compute `K.homology`.
-/
noncomputable section

namespace FourSphere.Homology

open Finset Function CategoryTheory

variable {K : SimplicialComplex} {σ : Finset ℕ} {k : ℕ}

/-- The formula `∂[v₀, …, vₖ] = ∑ (-1)ⁱ [v₀, …, vₖ without vᵢ]`. -/
theorem coboundary_image {N : Type} [AddCommGroup N] (f : Finset ℕ → N) {v : Fin (k + 1) → ℕ} (h : StrictMono v) :
    coboundary f (univ.image v) = ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val • f (univ.image (v ∘ i.succAbove)) := by
  rw [coboundary, sum_image h.injective.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [← image_image, Fin.image_succAbove_univ, compl_singleton, image_erase h.injective, sign, filter_image,
    card_image_of_injective _ h.injective]
  simp only [h.lt_iff_lt, filter_gt_eq_Iio, Fin.card_Iio]

section

open scoped Simplicial

/-! ## The nondegenerate simplices are the faces -/

/-- The vertices of a simplex of the simplicial set. -/
private def vertex (x : K.simplicialSet.toSSet _⦋k⦌) : Fin (k + 1) → ℕ := x.1.obj

private theorem nonDegenerate_iff {x : K.simplicialSet.toSSet _⦋k⦌} :
    x ∈ K.simplicialSet.toSSet.nonDegenerate k ↔ StrictMono (vertex x) :=
  (K.simplicialSet.mem_nonDegenerate_iff x).trans (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x.1)

private theorem image_vertex_mem_level {x : K.simplicialSet.toSSet _⦋k⦌} (h : StrictMono (vertex x)) :
    univ.image (vertex x) ∈ level K (k + 1) :=
  mem_level.2 ⟨x.2, by rw [card_image_of_injective _ h.injective, card_fin]⟩

private theorem exists_simplex (h : σ ∈ level K (k + 1)) :
    ∃ x : K.simplicialSet.toSSet _⦋k⦌, StrictMono (vertex x) ∧ univ.image (vertex x) = σ := by
  obtain ⟨face, card⟩ := mem_level.1 h
  have eq := σ.image_orderEmbOfFin_univ card
  have mem : univ.image (σ.orderEmbOfFin card) ∈ K.faces := by rwa [eq]
  exact ⟨⟨(σ.orderEmbOfFin card).monotone.functor, mem⟩, (σ.orderEmbOfFin card).strictMono, eq⟩

private theorem simplex_unique {x y : K.simplicialSet.toSSet _⦋k⦌} (hx : StrictMono (vertex x)) (hy : StrictMono (vertex y))
    (eq : univ.image (vertex x) = univ.image (vertex y)) : x = y :=
  Subtype.ext <| nerve.ext_of_isThin <| (hx.range_inj_of_wellFoundedLT hy).1 (by simpa using congrArg SetLike.coe eq)

/-! ## The normalized chain complex -/

private abbrev normalized (K : SimplicialComplex) : ChainComplex AddCommGrpCat ℕ :=
  K.simplicialSet.toSSet.normalizedChainComplex (.of ℤ)

/-- A simplex, as a normalized chain. -/
private def ofSimplex (x : K.simplicialSet.toSSet _⦋k⦌) : (normalized K).X k :=
  (SSet.ιNormalizedChainComplex (R := AddCommGrpCat.of ℤ) _ x).hom 1

/-- A face, as a normalized chain. -/
private def ofFace (K : SimplicialComplex) (k : ℕ) (σ : Finset ℕ) : (normalized K).X k :=
  if h : σ ∈ level K (k + 1) then ofSimplex (exists_simplex h).choose else 0

private theorem ofFace_image {x : K.simplicialSet.toSSet _⦋k⦌} (h : StrictMono (vertex x)) :
    ofFace K k (univ.image (vertex x)) = ofSimplex x :=
  have spec := (exists_simplex (image_vertex_mem_level h)).choose_spec
  (dite_eq_left (image_vertex_mem_level h)).trans (congrArg ofSimplex (simplex_unique spec.1 h spec.2))

private theorem d_ofFace (h : σ ∈ level K (k + 2)) :
    ((normalized K).d (k + 1) k).hom (ofFace K (k + 1) σ) = coboundary (ofFace K k) σ := by
  obtain ⟨x, mono, rfl⟩ := exists_simplex h
  have face (i : Fin (k + 2)) :
      ofFace K k (univ.image (vertex x ∘ i.succAbove)) = ofSimplex (K.simplicialSet.toSSet.δ i x) :=
    ofFace_image (x := K.simplicialSet.toSSet.δ i x) (mono.comp i.strictMono_succAbove)
  let atOne : (AddCommGrpCat.of ℤ ⟶ (normalized K).X k) →+ (normalized K).X k := .mk' (·.hom 1) fun _ _ => rfl
  have := congrArg atOne (SSet.ιNormalizedChainComplex_d _ x)
  simp only [map_sum, map_zsmul] at this
  simp only [ofFace_image mono, coboundary_image _ mono, face]
  exact this

/-- A function on the faces, as a normalized chain. -/
private def ofChain (K : SimplicialComplex) (k : ℕ) : (Finset ℕ → ℤ) →+ (normalized K).X k :=
  .mk' (fun c => ∑ σ ∈ level K (k + 1), c σ • ofFace K k σ) fun _ _ => by
    simp only [Pi.add_apply, add_zsmul, sum_add_distrib]

private theorem d_ofChain (c : Finset ℕ → ℤ) :
    ((normalized K).d (k + 1) k).hom (ofChain K (k + 1) c) = ofChain K k (boundary K (k + 1) c) := by
  simp only [ofChain, AddMonoidHom.mk'_apply, map_sum, map_zsmul, boundary_apply, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun σ hσ => ?_
  simp only [d_ofFace hσ, coboundary_eq_sum _ hσ, smul_sum, smul_smul, Int.cast_id, mul_comm]

/-- A normalized chain has a coefficient at each face. -/
private theorem exists_coefficients (K : SimplicialComplex) (k : ℕ) :
    ∃ f : (normalized K).X k →+ Finset ℕ → ℤ, ∀ σ ∈ level K (k + 1), f (ofFace K k σ) = Pi.single σ 1 := by
  have free := K.simplicialSet.toSSet.isColimitCofanNormalizedChainComplex (AddCommGrpCat.of ℤ) k
  let value (x : K.simplicialSet.toSSet.nonDegenerate k) :=
    AddCommGrpCat.ofHom (zmultiplesHom (Finset ℕ → ℤ) (Pi.single (univ.image (vertex x.1)) 1))
  refine ⟨(Limits.Cofan.IsColimit.desc free value).hom, fun σ h => ?_⟩
  obtain ⟨x, mono, rfl⟩ := exists_simplex h
  rw [ofFace_image mono]
  exact (congrArg (·.hom 1) (Limits.Cofan.IsColimit.fac free value ⟨x, nonDegenerate_iff.2 mono⟩)).trans (one_zsmul _)

private theorem ofChain_eq_iff {c c' : Finset ℕ → ℤ} :
    ofChain K k c = ofChain K k c' ↔ ∀ σ ∈ level K (k + 1), c σ = c' σ := by
  refine ⟨fun eq σ hσ => ?_, fun h => sum_congr rfl fun σ hσ => by rw [h σ hσ]⟩
  obtain ⟨f, hf⟩ := exists_coefficients K k
  simpa +contextual [ofChain, hf, Pi.single_apply, hσ] using congrArg (f · σ) eq

private theorem ofChain_surjective : Surjective (ofChain K k) := by
  obtain ⟨f, hf⟩ := exists_coefficients K k
  have back {σ} (h : σ ∈ level K (k + 1)) : ofChain K k (f (ofFace K k σ)) = ofFace K k σ := by
    simp [ofChain, hf σ h, Pi.single_apply, h]
  have : AddCommGrpCat.ofHom ((ofChain K k).comp f) = 𝟙 ((normalized K).X k) :=
    SSet.normalizedChainComplex_hom_ext _ fun x hx => AddCommGrpCat.int_hom_ext _ _ <| by
      have := back (image_vertex_mem_level (nonDegenerate_iff.1 hx))
      rwa [ofFace_image (nonDegenerate_iff.1 hx)] at this
  exact fun a => ⟨f a, congrArg (·.hom a) this⟩

end

/-! ## Homology -/

/-- The `k`-cycles. The homology is not reduced, so every 0-chain is a cycle. -/
def cycles (K : SimplicialComplex) : ℕ → AddSubgroup (Finset ℕ → ℤ)
  | 0 => ⊤
  | k + 1 => (boundary K (k + 1)).toAddMonoidHom.ker

private theorem mem_cycles_iff {z : Finset ℕ → ℤ} :
    z ∈ cycles K k ↔ ((normalized K).d k (k - 1)).hom (ofChain K k z) = 0 := by
  cases k with
  | zero => simp [cycles]
  | succ k =>
    show boundary K (k + 1) z = 0 ↔ ((normalized K).d (k + 1) k).hom _ = 0
    rw [d_ofChain, ← (ofChain K k).map_zero, ofChain_eq_iff, funext_iff]
    exact forall_congr' fun τ => ⟨fun h _ => h, fun h => (em _).elim h (boundary_eq_zero z)⟩

/-- **The homology group is the group of cycles modulo the boundaries.** -/
theorem exists_homologyClass (K : SimplicialComplex) (k : ℕ) :
    ∃ f : cycles K k →+ K.homology k, Surjective f ∧ ∀ z, f z = 0 ↔ IsBoundary K k z.1 := by
  let S := (normalized K).sc' (k + 1) k (k - 1)
  have e : S.g.hom.ker ⧸ S.abToCycles.range ≃+ K.homology k :=
    ((SSet.homotopyEquivNormalizedChainComplex _ _).toHomologyIso k ≪≫
      (normalized K).homologyIsoSc' (k + 1) k (k - 1) (by simp) (by cases k <;> simp) ≪≫
        S.abHomologyIso).symm.addCommGroupIsoToAddEquiv
  let f : cycles K k →+ S.g.hom.ker :=
    .mk' (fun z => ⟨ofChain K k z, mem_cycles_iff.1 z.2⟩) fun _ _ => Subtype.ext ((ofChain K k).map_add ..)
  have onto : Surjective f := by
    rintro ⟨z, cycle⟩
    obtain ⟨z, rfl⟩ := ofChain_surjective (K := K) (k := k) z
    exact ⟨⟨z, mem_cycles_iff.2 cycle⟩, rfl⟩
  refine ⟨(e.toAddMonoidHom.comp (QuotientAddGroup.mk' _)).comp f,
    (e.surjective.comp (QuotientAddGroup.mk'_surjective _)).comp onto, fun z => ?_⟩
  refine e.map_eq_zero_iff.trans <| (QuotientAddGroup.eq_zero_iff (f z)).trans <|
    (ofChain_surjective (K := K) (k := k + 1)).exists.trans <| exists_congr fun c => Subtype.ext_iff.trans ?_
  rw [← ofChain_eq_iff, ← d_ofChain]
  rfl

theorem subsingleton_homology_iff : Subsingleton (K.homology (k + 1)) ↔ Acyclic K ℤ (k + 1) := by
  obtain ⟨f, onto, kernel⟩ := exists_homologyClass K (k + 1)
  simp only [subsingleton_iff_forall_eq (0 : K.homology (k + 1)), onto.forall, kernel, Subtype.forall]
  rfl

/-- The homology group is `ℤ` if one integer tells whether a cycle bounds. -/
theorem nonempty_homology_equiv (degree : (Finset ℕ → ℤ) →ₗ[ℤ] ℤ) (one : ∃ z ∈ cycles K k, degree z = 1)
    (zero : ∀ z ∈ cycles K k, IsBoundary K k z ↔ degree z = 0) : Nonempty (K.homology k ≃+ ℤ) := by
  obtain ⟨f, onto, kernel⟩ := exists_homologyClass K k
  obtain ⟨z, cycle, one⟩ := one
  let g : cycles K k →+ ℤ := degree.toAddMonoidHom.comp (cycles K k).subtype
  have same : f.ker = g.ker := AddSubgroup.ext fun z => (kernel z).trans (zero z z.2)
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f onto).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq same).trans <|
      QuotientAddGroup.quotientKerEquivOfSurjective g fun n => ⟨n • ⟨z, cycle⟩, by rw [map_zsmul]; simp [g, one]⟩⟩

end FourSphere.Homology
