import FourSphere.Triangulation.Bridge
import FourSphere.Definitions.Complexes

/-!
# A complex as a semilinear set

A complex whose vertices are less than `n` is realized in `ℝⁿ`. There it is a compact semilinear set, and the
interior of a largest simplex is a chart with rational data.
-/
noncomputable section

namespace FourSphere

open Set Metric

variable {n : ℕ}

/-- A vector, followed by zeros. -/
def pad : R n →ₗ[ℝ] ℕ → ℝ := Function.ExtendByZero.linearMap ℝ Fin.val

/-- The first `n` terms of a sequence. -/
def truncate (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] R n := .funLeft ℝ ℝ Fin.val

@[simp] theorem pad_apply (x : R n) (i : Fin n) : pad x i = x i := Fin.val_injective.extend_apply x 0 i

theorem pad_of_le (x : R n) {v : ℕ} (h : n ≤ v) : pad x v = 0 :=
  Function.extend_apply' (f := Fin.val) x 0 v fun ⟨i, eq⟩ => h.not_gt (eq ▸ i.2)

@[simp] theorem truncate_pad (x : R n) : truncate n (pad x) = x := funext (pad_apply x)

namespace SimplicialComplex

variable {K : SimplicialComplex}

/-- All vertices of the complex are less than `n`. -/
def VerticesBelow (K : SimplicialComplex) (n : ℕ) : Prop := ∀ σ ∈ K.faces, σ ⊆ Finset.range n

theorem exists_verticesBelow (K : SimplicialComplex) : ∃ n, K.VerticesBelow n :=
  (Finset.exists_nat_subset_range (K.faces.biUnion id)).imp fun _ h σ hσ _ hv => h (Finset.mem_biUnion.2 ⟨σ, hσ, hv⟩)

/-- The geometric realization in `ℝⁿ`. -/
def model (K : SimplicialComplex) (n : ℕ) : Set (R n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ σ : K.faces, ∀ i : Fin n, i.1 ∉ σ.1 → x i = 0}

theorem isSemilinear_model : IsSemilinear (K.model n) := by semilinear

theorem isCompact_model : IsCompact (K.model n) := by
  have : K.model n = ⋃ σ : K.faces, stdSimplex ℝ (Fin n) ∩ ⋂ i : {i : Fin n // i.1 ∉ σ.1}, {x | x i.1 = 0} := by
    ext x
    simp only [model, stdSimplex, mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall, exists_and_left,
      and_assoc]
  exact this ▸ isCompact_iUnion fun σ =>
    (isCompact_stdSimplex ℝ _).inter_right (isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const)

namespace VerticesBelow

theorem mem_space (h : K.VerticesBelow n) {x : ℕ → ℝ} :
    x ∈ K.space ↔ (∀ v, 0 ≤ x v) ∧ ∑ v ∈ Finset.range n, x v = 1 ∧ ∃ σ ∈ K.faces, ∀ v ∉ σ, x v = 0 :=
  have sum {σ} (hσ : σ ∈ K.faces) (zero : ∀ v ∉ σ, x v = 0) := Finset.sum_subset (h σ hσ) fun v _ => zero v
  ⟨fun ⟨σ, hσ, nonneg, zero, one⟩ => ⟨nonneg, (sum hσ zero).symm.trans one, σ, hσ, zero⟩,
    fun ⟨nonneg, one, σ, hσ, zero⟩ => ⟨σ, hσ, nonneg, zero, (sum hσ zero).trans one⟩⟩

theorem pad_truncate (h : K.VerticesBelow n) {x : ℕ → ℝ} (hx : x ∈ K.space) : pad (truncate n x) = x := by
  obtain ⟨σ, hσ, -, zero, -⟩ := hx
  funext v
  by_cases hv : v < n
  · exact pad_apply _ ⟨v, hv⟩
  · rw [pad_of_le _ (Nat.not_lt.1 hv), zero v fun mem => hv (Finset.mem_range.1 (h σ hσ mem))]

theorem mapsTo_pad (h : K.VerticesBelow n) : MapsTo pad (K.model n) K.space := by
  rintro x ⟨nonneg, one, σ, zero⟩
  refine h.mem_space.2 ⟨fun v => ?_, by simpa [Finset.sum_range], σ, σ.2, fun v no => ?_⟩ <;> by_cases hv : v < n
  exacts [(nonneg _).trans_eq (pad_apply x ⟨v, hv⟩).symm, (pad_of_le x (Nat.not_lt.1 hv)).ge,
    (pad_apply x ⟨v, hv⟩).trans (zero _ no), pad_of_le x (Nat.not_lt.1 hv)]

theorem mapsTo_truncate (h : K.VerticesBelow n) : MapsTo (truncate n) K.space (K.model n) := fun _ hx =>
  let ⟨nonneg, one, σ, hσ, zero⟩ := h.mem_space.1 hx
  ⟨fun i => nonneg i, (Finset.sum_range _).symm.trans one, ⟨σ, hσ⟩, fun i => zero i⟩

theorem isPLHomeomorphism_pad (h : K.VerticesBelow n) : IsPLHomeomorphism pad (K.model n) K.space :=
  ⟨truncate n, pad.isPLOn, (truncate n).isPLOn, h.mapsTo_pad,
    h.mapsTo_truncate, fun x _ => truncate_pad x, fun _ => h.pad_truncate⟩

theorem isPLHomeomorphism_truncate (h : K.VerticesBelow n) : IsPLHomeomorphism (truncate n) K.space (K.model n) :=
  ⟨pad, (truncate n).isPLOn, pad.isPLOn, h.mapsTo_truncate, h.mapsTo_pad,
    fun _ => h.pad_truncate, fun x _ => truncate_pad x⟩

end VerticesBelow

theorem isFiniteDimensional (K : SimplicialComplex) : IsFiniteDimensional K.space :=
  let ⟨n, h⟩ := K.exists_verticesBelow
  ⟨n, truncate n, pad, continuous_pi fun _ => continuous_apply _, fun _ => h.pad_truncate⟩

theorem isCompact_space (K : SimplicialComplex) : IsCompact K.space :=
  let ⟨_, h⟩ := K.exists_verticesBelow
  h.isPLHomeomorphism_pad.bijOn.image_eq ▸ isCompact_model.image pad.continuous_on_pi

end SimplicialComplex

/-- The barycentric coordinates of a point of `ℝⁿ` with respect to the origin and the unit vectors. -/
def weights (y : R n) : R (n + 1) := Fin.cons (1 - ∑ i, y i) y

@[fun_prop] theorem continuous_weights : Continuous (weights (n := n)) :=
  .finCons (A := fun _ => ℝ) (by fun_prop) continuous_id

theorem sum_weights (y : R n) : ∑ i, weights y i = 1 := by simp [weights, Fin.sum_univ_succ]

theorem weights_tail {x : R (n + 1)} (one : ∑ i, x i = 1) : weights (fun i => x i.succ) = x :=
  funext (Fin.cases (by simp [weights, ← one, Fin.sum_univ_succ]) fun _ => rfl)

/-- The open `n`-simplex. -/
def openSimplex (n : ℕ) : Set (R n) := ⋂ j, {y | 0 < weights y j}

theorem isOpen_openSimplex : IsOpen (openSimplex n) :=
  isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ((continuous_apply j).comp continuous_weights)

theorem nonempty_openSimplex : (openSimplex n).Nonempty := by
  have : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun _ => (n + 1)⁻¹, mem_iInter.2 fun j => ?_⟩
  rw [mem_ofPred_eq, weights_tail (x := fun _ => (n + 1 : ℝ)⁻¹) (by simp [this.ne'])]
  positivity

/-- The interior of a simplex that lies in no larger one is open. The list `e` has the vertices of the simplex. -/
theorem SimplicialComplex.exists_emb_of_maximal {K : SimplicialComplex} {m : ℕ} {e : Fin (m + 1) → Fin n}
    (inj : e.Injective) (face : ∃ σ ∈ K.faces, ∀ j, (e j).1 ∈ σ)
    (maximal : ∀ σ ∈ K.faces, (∀ j, (e j).1 ∈ σ) → ∀ i : Fin n, i.1 ∈ σ → ∃ j, e j = i) :
    ∃ ψ, IsPLEmb ψ (openSimplex m) (K.model n) := by
  let spread (w : R (m + 1)) : R n := fun i => ∑ j, if e j = i then w j else 0
  have on (w j) : spread w (e j) = w j := by simp [spread, inj.eq_iff]
  have off (w) {i} (no : ¬∃ j, e j = i) : spread w i = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right fun h => no ⟨j, h⟩
  have sum (w) : ∑ i, spread w i = ∑ j, w j := by rw [Finset.sum_comm]; simp
  have cont : Continuous spread := continuous_pi fun i => continuous_finsetSum _ fun j _ => by
    split_ifs <;> fun_prop
  have inside {x} (hx : x ∈ (⋂ j, {x : R n | 0 < x (e j)}) ∩ K.model n) :
      spread (fun j => x (e j)) = x ∧ weights (fun j => x (e j.succ)) = fun j => x (e j) := by
    obtain ⟨pos, -, one, σ, zero⟩ := hx
    have eq : spread (fun j => x (e j)) = x := funext fun i => by
      by_cases h : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := h; exact on _ j
      · rw [off _ h,
          zero i (mt (maximal σ σ.2 (fun j => by_contra fun no => (mem_iInter.1 pos j).ne' (zero _ no)) i) h)]
    exact ⟨eq, weights_tail (x := fun j => x (e j)) (by rw [← sum, eq, one])⟩
  refine ⟨fun y => spread (weights y), .of_inverse (g := fun x j => x (e j.succ))
    (B := (⋂ j, {x : R n | 0 < x (e j)}) ∩ K.model n) (cont.comp continuous_weights).continuousOn
    (Continuous.continuousOn (by fun_prop)) (fun y hy => ?_) (fun x hx => ?_) (fun y _ => funext fun j => on _ _)
    (fun x hx => by rw [(inside hx).2, (inside hx).1])
    ⟨_, isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply _), rfl⟩, by semilinear⟩
  · obtain ⟨σ, hσ, mem⟩ := face
    have pos (j) : 0 < spread (weights y) (e j) := on _ j ▸ mem_iInter.1 hy j
    refine ⟨mem_iInter.2 pos, fun i => ?_, (sum _).trans (sum_weights y), ⟨σ, hσ⟩,
      fun i no => off _ fun ⟨j, h⟩ => no (h ▸ mem j)⟩
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h; exact (pos j).le
    · exact (off _ h).ge
  · exact mem_iInter.2 fun j => by rw [mem_ofPred_eq, (inside hx).2]; exact mem_iInter.1 hx.1 j

/-- In a triangulated `k`-manifold, the interior of a largest simplex is open, and so has dimension `k`. -/
theorem TriangulatedManifold.largest_simplex {k : ℕ} (M : TriangulatedManifold k) (below : M.1.VerticesBelow n) :
    M.1.HasDimension k ∧ ∃ χ : R k → R n, IsPLEmb χ (ball 0 1) (M.1.model n) := by
  obtain ⟨K, manifold, x, ⟨τ, hτ, _, _, one⟩, _⟩ := M
  obtain ⟨σ, hσ, largest⟩ := K.faces.exists_max_image Finset.card ⟨τ, hτ⟩
  obtain ⟨m, card⟩ : ∃ m, σ.card = m + 1 := Nat.exists_eq_succ_of_ne_zero fun zero => by
    simp [Finset.card_eq_zero.1 (Nat.le_zero.1 (zero ▸ largest τ hτ))] at one
  have e : Fin (m + 1) ≃ σ := (σ.equivFinOfCardEq card).symm
  obtain ⟨ψ, emb⟩ := K.exists_emb_of_maximal (e := fun j => ⟨e j, Finset.mem_range.1 (below σ hσ (e j).2)⟩)
    (fun i j h => e.injective (Subtype.ext (Fin.mk.inj h))) ⟨σ, hσ, fun j => (e j).2⟩ fun ρ hρ mem i hi => by
      obtain rfl : σ = ρ :=
        Finset.eq_of_subset_of_card_le (fun v hv => by simpa using mem (e.symm ⟨v, hv⟩)) (largest ρ hρ)
      exact ⟨e.symm ⟨i, hi⟩, by simp⟩
  have manifold :=
    PLHomeomorphic.isPLManifold ⟨_, below.isPLHomeomorphism_truncate⟩ K.isFiniteDimensional (.of_coords _) manifold
  obtain rfl : m = k := (emb.isPLManifold (by semilinear) manifold).dimension_eq isOpen_openSimplex nonempty_openSimplex
  exact ⟨⟨card ▸ largest, σ, hσ, card⟩, emb.exists_ball (by semilinear) isOpen_openSimplex nonempty_openSimplex⟩

theorem TriangulatedManifold.hasDimension {k : ℕ} (M : TriangulatedManifold k) : M.1.HasDimension k :=
  (M.largest_simplex M.1.exists_verticesBelow.choose_spec).1

/-- **A triangulated manifold is a compact semilinear set with a rational chart.** -/
theorem TriangulatedManifold.exists_model {k : ℕ} (M : TriangulatedManifold k) : ∃ (d : ℕ) (N : Set (R d)),
    IsSemilinear N ∧ IsCompact N ∧ PLHomeomorphic M.1.space N ∧ ∃ χ : R k → R d, IsPLEmb χ (ball 0 1) N :=
  let ⟨n, below⟩ := M.1.exists_verticesBelow
  ⟨n, _, M.1.isSemilinear_model, M.1.isCompact_model, ⟨_, below.isPLHomeomorphism_truncate⟩,
    (M.largest_simplex below).2⟩

end FourSphere
