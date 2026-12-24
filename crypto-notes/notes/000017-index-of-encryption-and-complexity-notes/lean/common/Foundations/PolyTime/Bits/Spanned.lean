import Foundations.PolyTime.Bits.Linear
import Foundations.PolyTime.Search.Kernel
import Foundations.PolyTime.Search.Numbering

/-! Subspaces presented by a computed list of generators, possibly too large for their elements to be listed. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {W W' ι : α → Type}
  [∀ a, AddCommGroup (W a)] [∀ a, Module F2 (W a)] [∀ a, Coded (W a)]
  [∀ a, AddCommGroup (W' a)] [∀ a, Module F2 (W' a)] [∀ a, Coded (W' a)] [∀ a, Coded (ι a)]

/-- The subspace is spanned by a computed list. -/
def USpan (e : α → Tree) (U : ∀ a, Submodule F2 (W a)) : Prop :=
  ∃ l : ∀ a, List (W a), PTime e l ∧ ∀ a, Submodule.span F2 {x | x ∈ l a} = U a

namespace USpan
variable {U U' : ∀ a, Submodule F2 (W a)}

theorem pull (h : USpan e U) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USpan e' fun a => U (φ a) :=
  let ⟨l, hl, eq⟩ := h
  ⟨fun a => l (φ a), hl.pull φ hφ, fun a => eq (φ a)⟩
theorem congr (h : USpan e U) (eq : ∀ a, U' a = U a) : USpan e U' := (funext eq : U' = U) ▸ h
theorem span_range [∀ a, Finite (ι a)] {v : ∀ a, ι a → W a} (hv : PTime e v) :
    USpan e fun a => Submodule.span F2 (Set.range (v a)) :=
  ⟨fun a => (allOf (ι a)).map (v a), PTime.map hv.listed hv.unlam, fun _ => congrArg _ (Set.ext fun _ => by simp)⟩
theorem iSup [∀ a, Finite (ι a)] {U : ∀ a, ι a → Submodule F2 (W a)} (hι : Listed e ι)
    (h : USpan (ext e ι) fun p => U p.1 p.2) : USpan e fun a => ⨆ i, U a i :=
  let ⟨l, hl, eq⟩ := h
  ⟨fun a => (allOf (ι a)).flatMap fun i => l ⟨a, i⟩, PTime.flatMap hι hl, fun a => by
    simp only [← fun i => eq ⟨a, i⟩, List.mem_flatMap, mem_allOf, true_and, Set.ofPred_exists, Submodule.span_iUnion]⟩
theorem map {A : ∀ a, W a →ₗ[F2] W' a} (h : USpan e U) (hA : PTime (ext e W) fun p => A p.1 p.2) :
    USpan e fun a => (U a).map (A a) :=
  let ⟨l, hl, eq⟩ := h
  ⟨fun a => (l a).map (A a), hl.map (f := fun a => A a) hA, fun a => by
    simp only [← eq, Submodule.map_span]
    exact congrArg _ (Set.ext fun _ => List.mem_map)⟩

variable [∀ a, Bits (W a)] [∀ a, LinearBits (W a)] [∀ a, Coded (Idx (W a))]

omit [∀ a, Coded (W a)] in
/-- The images of the unit vectors generate the range of a computed linear map. -/
theorem range {A : ∀ a, W a →ₗ[F2] W' a} (hA : PTime e A) : USpan e fun a => LinearMap.range (A a) :=
  (span_range (ptime_columns_iff.2 hA)).congr fun a => le_antisymm
    (by
      rintro _ ⟨x, rfl⟩
      rw [apply_eq_sum_columns]
      exact (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨_, rfl⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩))
theorem top (hW : PSpace e W) : USpan e fun a => (⊤ : Submodule F2 (W a)) :=
  (range (A := fun _ => LinearMap.id) (.linear hW .var)).congr fun _ => LinearMap.range_id.symm
private theorem basis_of_bits {W ι : Type} [AddCommGroup W] [Module F2 W] [Bits W] [LinearBits W] {v : ι → W}
    {s : Finset ι} (indep : LinearIndepOn F2 (fun i => bits (v i)) s)
    (spans : ∀ i, bits (v i) ∈ Submodule.span F2 ((fun i => bits (v i)) '' s)) :
    (LinearIndependent F2 fun i : s => v i) ∧
      Submodule.span F2 (Set.range fun i : s => v i) = Submodule.span F2 (Set.range v) := by
  let φ : W →ₗ[F2] Idx W → F2 := (bitsEquiv W).toAddMonoidHom.toZModLinearMap 2
  refine ⟨.of_comp φ indep, le_antisymm (Submodule.span_mono (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))⟩
  refine (Submodule.apply_mem_span_image_iff_mem_span (f := φ) (bitsEquiv W).injective).1 ?_
  have := spans i
  rw [Set.image_eq_range] at this
  rwa [← Set.range_comp]
/-- A basis is chosen among the generators. -/
theorem exists_basis (h : USpan e U) (hW : PSpace e W) :
    ∃ v : ∀ a, Fin (Module.finrank F2 (U a)) → W a, PTime e v ∧
      ∀ a, LinearIndependent F2 (v a) ∧ Submodule.span F2 (Set.range (v a)) = U a := by
  obtain ⟨l, hl, eq⟩ := h
  have entry : PTime e fun a => (l a).get := .lam (.fin hl.length) (.getElem hl.weaken .var)
  obtain ⟨s, hs, basis⟩ := PTime.exists_basis (e := e) (v := fun a i => bits ((l a).get i))
    (.lam entry.listed (.bits (hW.read.pull _ ptree_ext) (hW.idx.pull _ ptree_ext) entry.unlam))
  have good (a) := basis_of_bits (linearIndepOn_finset_iff.2 (basis a).1) (basis a).2
  simp only [Set.range_list_get, eq] at good
  have card (a) : Module.finrank F2 (U a) = (s a).card := by
    rw [← (good a).2, finrank_span_eq_card (good a).1, Fintype.card_coe]
  obtain ⟨ψ, hψ⟩ := (Listed.fin (hs.card.congr card)).exists_equiv (.coeFinset hs) fun a => by simp [card]
  exact ⟨fun a j => (l a).get (ψ a j), .lam hψ.listed (.app _ _ entry.weaken hψ.unlam.subtypeVal), fun a =>
    ⟨(good a).1.comp _ (ψ a).injective, (congrArg _ ((ψ a).surjective.range_comp _)).trans (good a).2⟩⟩
end USpan

end Pke.Unif
