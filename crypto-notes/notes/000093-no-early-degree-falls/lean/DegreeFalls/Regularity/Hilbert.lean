import DegreeFalls.Regularity.Syzygies
import Shared.LinearAlgebra.Subspaces

/-!
# Regularity by counting

For a list `f` on `C = Λ / I`, let `Φ` be an exterior algebra with one variable for each member of `f`. The Hilbert
series always satisfy `[C] ≤ [C / fC] [Φ]`, and `f` is regular exactly if equality holds. The rule (Rank) of Section 5.1
follows. A series is represented by the function that adds up its coefficients over a set of degrees.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ Module

variable {k V G ι ι' : Type} [Field k] [AddCommMonoid G]

/-- The Hilbert series of `Λ / I`: the dimension of its part in the degrees `T`. -/
def hilbert (w : V → G) (I : Ideal (Λ k V)) (T : Set G) : ℕ := finrank k ((piece k w T).map (I.restrictScalars k).mkQ)

/-- The product of the series `H` with `[Φ] = ∏ i ∈ S, (1 + z ^ δ i)`. -/
def timesΦ (δ : ι → G) (S : Finset ι) (H : Set G → ℕ) (T : Set G) : ℕ := ∑ R ∈ S.powerset, H (shift T (∑ i ∈ R, δ i))

variable {w : V → G} {δ : ι → G} {T T' : Set G} {I J : Ideal (Λ k V)} {f : ι → Λ k V} {S : Finset ι} {e : G}
  {H H' : Set G → ℕ}

/-! ## Multiplying a series by `[Φ]` -/

@[simp] theorem timesΦ_empty : timesΦ δ ∅ H T = H T := by simp [timesΦ]

theorem timesΦ_insert [DecidableEq ι] {j : ι} (hj : j ∉ S) :
    timesΦ δ (insert j S) H T = timesΦ δ S (fun T => H T + H (shift T (δ j))) T := by
  rw [timesΦ, sum_powerset_insert hj, ← sum_add_distrib]
  refine sum_congr rfl fun R hR => ?_
  rw [sum_insert fun h => hj (mem_powerset.1 hR h), ← shift_shift]

theorem timesΦ_le_timesΦ [PartialOrder G] [CanonicallyOrderedAdd G] (hT : IsLowerSet T) (sub : T' ⊆ T)
    (h : ∀ T' ⊆ T, H T' ≤ H' T') : timesΦ δ S H T' ≤ timesΦ δ S H' T' :=
  sum_le_sum fun _ _ => h _ fun _ hd => hT le_self_add (sub hd)

/-! ## Comparing Hilbert series -/

variable [Fintype V]

theorem finrank_supported (A : Finset (Finset V)) : finrank k (supported k (A : Set (Finset V))) = #A := by
  rw [supported, Set.image_eq_range]
  exact (finrank_span_eq_card (linearIndependent_monomial.comp _ Subtype.val_injective)).trans (by simp)

theorem hilbert_add_finrank (w : V → G) (I : Ideal (Λ k V)) (T : Set G) :
    hilbert w I T + finrank k (piece k w T ⊓ I.restrictScalars k : Submodule k (Λ k V)) = finrank k (piece k w T) := by
  have := Submodule.finrank_map_add_finrank_inf_ker (I.restrictScalars k).mkQ (piece k w T)
  rwa [Submodule.ker_mkQ] at this

theorem hilbert_bot (w : V → G) (T : Set G) (A : Finset (Finset V)) (hA : ∀ s, s ∈ A ↔ degree w s ∈ T) :
    hilbert w (⊥ : Ideal (Λ k V)) T = #A := by
  have := hilbert_add_finrank w (⊥ : Ideal (Λ k V)) T
  rw [Submodule.restrictScalars_bot, inf_bot_eq, finrank_bot, add_zero] at this
  rw [this, ← finrank_supported (k := k), show (A : Set (Finset V)) = {s | degree w s ∈ T} from Set.ext hA]

/-- Passing to a larger ideal lowers the Hilbert series by the series of `J / I`. -/
theorem hilbert_eq_add_finrank (le : I ≤ J) :
    hilbert w I T = hilbert w J T + finrank k ((piece k w T ⊓ J.restrictScalars k).map (I.restrictScalars k).mkQ) := by
  have h := Submodule.finrank_map_add_finrank_inf_ker (I.restrictScalars k).mkQ (piece k w T ⊓ J.restrictScalars k)
  rw [Submodule.ker_mkQ, inf_assoc, inf_eq_right.2 (show I.restrictScalars k ≤ J.restrictScalars k from le)] at h
  have := hilbert_add_finrank w I T
  have := hilbert_add_finrank w J T
  omega

theorem hilbert_anti (le : I ≤ J) : hilbert w J T ≤ hilbert w I T := Nat.le.intro (hilbert_eq_add_finrank le).symm

theorem hilbert_of_forall_notMem (empty : ∀ d, d ∉ T) : hilbert w I T = 0 :=
  Nat.le_zero.1 ((hilbert_anti bot_le).trans_eq (hilbert_bot w T ∅ (by simp [empty])))

theorem hilbert_le_hilbert_iff (le : I ≤ J) : hilbert w I T ≤ hilbert w J T ↔ ∀ u ∈ piece k w T, u ∈ J → u ∈ I := by
  rw [hilbert_eq_add_finrank le, add_le_iff_nonpos_right, Nat.le_zero, Submodule.finrank_eq_zero, ← le_bot_iff,
    Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
  exact ⟨fun h u hu hJ => h ⟨hu, hJ⟩, fun h u hu => h u hu.1 hu.2⟩

/-- A linear map from the degrees `T` onto the degrees `T'` that takes `I` into `J` is onto between the quotients. -/
theorem hilbert_le_of_map (φ : Λ k V →ₗ[k] Λ k V) (onto : piece k w T' ≤ (piece k w T).map φ)
    (maps : ∀ u ∈ piece k w T, u ∈ I → φ u ∈ J) : hilbert w J T' ≤ hilbert w I T := by
  have kernel : piece k w T ⊓ I.restrictScalars k ≤ piece k w T ⊓ LinearMap.ker ((J.restrictScalars k).mkQ ∘ₗ φ) :=
    fun u hu => ⟨hu.1, (Submodule.Quotient.mk_eq_zero _).2 (maps u hu.1 hu.2)⟩
  have := Submodule.finrank_mono kernel
  have := Submodule.finrank_map_add_finrank_inf_ker ((J.restrictScalars k).mkQ ∘ₗ φ) (piece k w T)
  have := hilbert_add_finrank w I T
  refine (Submodule.finrank_mono (Submodule.map_mono onto)).trans ?_
  rw [← Submodule.map_comp]
  omega

variable [DecidableEq G]

theorem hilbert_union (hI : I.IsHomogeneous (forms k w)) (disjoint : Disjoint T T') :
    hilbert w I (T ∪ T') = hilbert w I T + hilbert w I T' := by
  have union : piece k w (T ∪ T') = piece k w T ⊔ piece k w T' := by
    simp only [piece, supported, Set.mem_union, Set.ofPred_or, Set.image_union, Submodule.span_union]
  rw [hilbert, union, Submodule.map_sup]
  refine Submodule.finrank_sup_of_disjoint (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', same⟩
  have mem := hI.component_mem T ((Submodule.Quotient.eq (I.restrictScalars k)).1 same.symm)
  have zero : component w T u' = 0 := part_eq_zero (piece_mono disjoint.subset_compl_left hu')
  rw [map_sub, part_eq_self hu, zero, sub_zero] at mem
  exact (Submodule.Quotient.mk_eq_zero _).2 mem

/-- Hilbert series can be compared one coefficient at a time. -/
theorem hilbert_le_of_each_degree (hI : I.IsHomogeneous (forms k w)) (hJ : J.IsHomogeneous (forms k w))
    (le : ∀ d ∈ T, hilbert w I {d} ≤ hilbert w J {d}) : hilbert w I T ≤ hilbert w J T := by
  wlog finite : T.Finite generalizing T
  · have same : piece k w (T ∩ Set.range (degree w)) = piece k w T := by simp [piece]
    have := this (fun d hd => le d hd.1) ((Set.finite_range (degree w)).inter_of_right T)
    rwa [hilbert, hilbert, same] at this
  induction T, finite using Set.Finite.induction_on with
  | empty => simp [hilbert_of_forall_notMem]
  | insert new _ ih =>
    rw [Set.forall_mem_insert] at le
    rw [Set.insert_eq, hilbert_union hI (by simpa), hilbert_union hJ (by simpa)]
    exact add_le_add le.1 (ih le.2)

/-! ## Dividing by one form -/

omit [Fintype V] in
theorem sup_span_le_colon {g : Λ k V} (square : g * g = 0) : I ⊔ Ideal.span {g} ≤ I.colon {g} :=
  sup_le Ideal.le_colon (by simp [square])

/-- The multiples of `g` in `Λ / I` are a shifted copy of `Λ / (I : g)`. -/
theorem hilbert_eq_add_colon (hI : I.IsHomogeneous (forms k w)) {g : Λ k V} (hg : g ∈ forms k w e) (T : Set G) :
    hilbert w I T = hilbert w (I ⊔ Ideal.span {g}) T + hilbert w (I.colon {g}) (shift T e) := by
  let φ := (I.restrictScalars k).mkQ ∘ₗ LinearMap.mulRight k g
  have image : (piece k w T ⊓ (I ⊔ Ideal.span {g}).restrictScalars k).map (I.restrictScalars k).mkQ =
      (piece k w (shift T e)).map φ := by
    apply le_antisymm
    · rintro _ ⟨u, ⟨hu, mem⟩, rfl⟩
      obtain ⟨c, deg, hc⟩ := hI.exists_multipliers (f := fun _ : Unit => g) (S := {()}) (fun _ => hg) hu
        (by rwa [idealOf_singleton])
      exact ⟨c (), deg (), ((Submodule.Quotient.eq _).2 (by simpa using hc)).symm⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨c * g, ⟨mul_mem_piece hc hg, Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨c, rfl⟩)⟩, rfl⟩
  have kernel : LinearMap.ker φ = (I.colon {g}).restrictScalars k := Submodule.ext fun u => by simp [φ]
  have h₁ := Submodule.finrank_map_add_finrank_inf_ker φ (piece k w (shift T e))
  have h₂ := hilbert_add_finrank w (I.colon {g}) (shift T e)
  rw [kernel] at h₁
  rw [hilbert_eq_add_finrank (le_sup_left : I ≤ I ⊔ Ideal.span {g}), image]
  omega

theorem hilbert_le_add (hI : I.IsHomogeneous (forms k w)) {g : Λ k V} (hg : g ∈ forms k w e) (hJ : J ≤ I.colon {g})
    (T : Set G) : hilbert w I T ≤ hilbert w (I ⊔ Ideal.span {g}) T + hilbert w J (shift T e) := by
  rw [hilbert_eq_add_colon hI hg]
  exact Nat.add_le_add_left (hilbert_anti hJ) _

theorem regularForm_iff_hilbert (hI : I.IsHomogeneous (forms k w)) {g : Λ k V} (hg : g ∈ forms k w e)
    (square : g * g = 0) : RegularForm w e T I g ↔
      hilbert w (I ⊔ Ideal.span {g}) T + hilbert w (I ⊔ Ideal.span {g}) (shift T e) ≤ hilbert w I T := by
  rw [hilbert_eq_add_colon hI hg T, Nat.add_le_add_iff_left, hilbert_le_hilbert_iff (sup_span_le_colon square)]
  simp [RegularForm]

theorem RegularForm.hilbert_eq (hI : I.IsHomogeneous (forms k w)) {g : Λ k V} (hg : g ∈ forms k w e)
    (square : g * g = 0) (reg : RegularForm w e T I g) (sub : T' ⊆ T) :
    hilbert w I T' = hilbert w (I ⊔ Ideal.span {g}) T' + hilbert w (I ⊔ Ideal.span {g}) (shift T' e) := by
  have lower : shift T' e ⊆ shift T e := fun _ hd => sub hd
  have reg' : RegularForm w e T' I g := fun u hu => reg u (piece_mono lower hu)
  rw [regularForm_iff_hilbert hI hg square] at reg'
  have := hilbert_le_add hI hg (sup_span_le_colon square) T'
  omega

/-! ## The criterion -/

variable [CharP k 2]

private theorem hilbert_le_insert [DecidableEq ι] (h : Graded w δ I f) (j : ι) (S : Finset ι) (T : Set G) :
    hilbert w (I ⊔ idealOf f S) T ≤
      hilbert w (I ⊔ idealOf f (insert j S)) T + hilbert w (I ⊔ idealOf f (insert j S)) (shift T (δ j)) := by
  rw [idealOf_insert, ← sup_assoc]
  exact hilbert_le_add (h.sup_idealOf S).ideal (h.form j) (sup_span_le_colon (h.mul_self j)) T

/-- For every list, `[C] ≤ [C / fC] [Φ]`. -/
theorem hilbert_le_timesΦ (h : Graded w δ I f) (S : Finset ι) (T : Set G) :
    hilbert w I T ≤ timesΦ δ S (hilbert w (I ⊔ idealOf f S)) T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [timesΦ_insert hj]; exact ih.trans (sum_le_sum fun _ _ => hilbert_le_insert h j S _)

variable [PartialOrder G] [CanonicallyOrderedAdd G]

/-- For a regular list, `[C] = [C / fC] [Φ]`. -/
theorem Regular.hilbert_eq (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S) (sub : T' ⊆ T) :
    hilbert w I T' = timesΦ δ S (hilbert w (I ⊔ idealOf f S)) T' := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    obtain ⟨reg, last⟩ := (regular_insert h hT hj).1 reg
    rw [ih reg, timesΦ_insert hj, idealOf_insert, ← sup_assoc]
    exact sum_congr rfl fun R _ =>
      last.hilbert_eq (h.sup_idealOf S).ideal (h.form j) (h.mul_self j) fun _ hd => hT le_self_add (sub hd)

/-- A list is regular if its quotient is no larger than that of a regular list would be. -/
theorem Regular.of_hilbert (h : Graded w δ I f) (hT : IsLowerSet T)
    (le : timesΦ δ S (hilbert w (I ⊔ idealOf f S)) T ≤ hilbert w I T) : Regular w δ T I f S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact regular_empty
  | insert j S hj ih =>
    rw [timesΦ_insert hj] at le
    have each (R) (_ : R ∈ S.powerset) := hilbert_le_insert h j S (shift T (∑ i ∈ R, δ i))
    refine (regular_insert h hT hj).2 ⟨ih ((sum_le_sum each).trans le), ?_⟩
    have := (sum_eq_sum_iff_of_le each).1 ((sum_le_sum each).antisymm (le.trans (hilbert_le_timesΦ h S T))) ∅
      (empty_mem_powerset S)
    rw [sum_empty, shift_zero, idealOf_insert, ← sup_assoc] at this
    exact (regularForm_iff_hilbert (h.sup_idealOf S).ideal (h.form j) (h.mul_self j)).2 this.ge

/-- **(Rank)** If `f` is regular, then so is every list of the same degrees whose quotient is no larger. -/
theorem Regular.of_hilbert_le {g : ι → Λ k V} (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S)
    (hg : ∀ i, g i ∈ forms k w (δ i))
    (le : ∀ T' ⊆ T, hilbert w (I ⊔ idealOf g S) T' ≤ hilbert w (I ⊔ idealOf f S) T') : Regular w δ T I g S :=
  .of_hilbert ⟨h.ideal, hg, h.ne_zero⟩ hT <|
    (timesΦ_le_timesΦ hT Set.Subset.rfl le).trans (reg.hilbert_eq h hT Set.Subset.rfl).ge

/-- Regularity depends only on the ideal that the list generates. -/
theorem Regular.of_mem_idealOf {g : ι → Λ k V} (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S)
    (hg : ∀ i, g i ∈ forms k w (δ i)) (mem : ∀ i ∈ S, f i ∈ I ⊔ idealOf g S) : Regular w δ T I g S :=
  reg.of_hilbert_le h hT hg fun _ _ => hilbert_anti (sup_le le_sup_left (idealOf_le.2 mem))

end
end DegreeFalls
