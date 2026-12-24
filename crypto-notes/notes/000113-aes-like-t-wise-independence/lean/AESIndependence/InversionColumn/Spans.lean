import AESIndependence.Angles.Characters
import Shared.Probability.Uniform

/-! # Averages over groups of commuting involutions: a few more rules -/

noncomputable section
namespace AESIndependence.InversionColumn
open scoped RealInnerProductSpace

variable {A A' G E ι : Type} [AddCommGroup A] [AddCommGroup A'] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : OrthRep G E} {N : Involutions A G} {B B' : Set A} {f : E} {g : G}

theorem fixed_span : ρ.Fixed (N.span B) f ↔ ∀ a ∈ B, ρ (N a) f = f := OrthRep.fixed_iff_le.trans N.span_le

theorem span_mono (h : B ⊆ B') : N.span B ≤ N.span B' := N.span_le.2 fun _ ha => N.mem_span (h ha)

/-- The directions `v` such that `χ` is trivial on `h • v` for every function `h` in `K`. They form a subspace. -/
def blindDirections {F V : Type} [Field F] [AddCommGroup V] [Module F V] (χ : Character (F → V)) (K : Set (F → F))
    (closed : ∀ c : F, ∀ h ∈ K, (fun z => c * h z) ∈ K) : Submodule F V where
  carrier := {v | ∀ h ∈ K, χ (fun z => h z • v) = 0}
  zero_mem' h _ := by simp only [smul_zero]; exact map_zero χ
  add_mem' {v w} hv hw h hh := by
    simp only [smul_add]
    exact (map_add χ (fun z => h z • v) fun z => h z • w).trans (by rw [hv h hh, hw h hh, add_zero])
  smul_mem' c v hv h hh := by simpa only [smul_smul, mul_comm c] using hv _ (closed c h hh)

variable [Finite G]

variable (ρ) in
/-- If conjugation by `g` takes one family to another, then `g` takes the one average to the other. -/
theorem avg_span_map (N' : Involutions A' G) (e : A → A') (conj : ∀ a, N a * g = g * N' (e a)) (B : Set A) (f : E) :
    ρ.avg (N.span B) (ρ g f) = ρ g (ρ.avg (N'.span (e '' B)) f) := by
  refine ρ.avg_eq (fixed_span.2 fun a ha => ?_) fun v hv => ?_
  · rw [← ρ.mul_apply, conj, ρ.mul_apply, ρ.fixed_avg _ f _ (N'.mem_span (Set.mem_image_of_mem e ha))]
  · rw [ρ.inner_map_left, ρ.inner_map_left]
    refine (fixed_span.2 ?_).inner_avg f
    rintro _ ⟨a, ha, rfl⟩
    rw [← inv_mul_eq_of_eq_mul (conj a), ρ.mul_apply, ρ.mul_apply, ρ.apply_inv_apply, fixed_span.1 hv a ha]

variable (ρ) in
/-- If `g` normalises the group and fixes a vector, then it fixes the average of that vector. -/
theorem map_avg_span {e : A → A} (conj : ∀ a, N a * g = g * N (e a)) (closed : ∀ a ∈ B, e a ∈ B) (hf : ρ g f = f) :
    ρ g (ρ.avg (N.span B) f) = ρ.avg (N.span B) f := by
  have moved := avg_span_map ρ N e conj B f
  rw [hf] at moved
  have gap := (ρ.isProjection (N.span B)).sq_norm_sub (ρ.avg (N.span (e '' B)) f)
  rw [ρ.avg_avg_of_ge (span_mono (Set.image_subset_iff.2 closed)), ← ρ.norm_map g (ρ.avg (N.span (e '' B)) f), ← moved,
    sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at gap
  rwa [gap, eq_comm] at moved

variable (ρ) in
theorem avg_span_comm (B B' : Set A) (f : E) :
    ρ.avg (N.span B) (ρ.avg (N.span B') f) = ρ.avg (N.span B') (ρ.avg (N.span B) f) := by
  have stays {v : E} (hv : ρ.Fixed (N.span B) v) : ρ.Fixed (N.span B) (ρ.avg (N.span B') v) := fixed_span.2 fun a ha =>
    map_avg_span ρ (e := id) (fun b => by rw [← N.map_add, ← N.map_add, add_comm, id]) (fun _ => id)
      (fixed_span.1 hv a ha)
  refine ρ.avg_eq (stays (ρ.fixed_avg _ f)) fun v hv => ?_
  rw [(ρ.isProjection _).isSymmetric, (stays hv).inner_avg, ← (ρ.isProjection _).isSymmetric]

variable [Fintype A]

/-- If a group averages a vector to zero, then no character that occurs in the vector is trivial on the group. -/
theorem exists_ne_zero_of_avg_eq_zero (h : ρ.avg (N.span B) f = 0) {χ : Character A} (occurs : ρ.component N χ f ≠ 0) :
    ∃ a ∈ B, χ a ≠ 0 := by
  by_contra! trivial
  have fixed : ρ.Fixed (N.span B) (ρ.component N χ f) :=
    fixed_span.2 fun a ha => by simp [ρ.map_component, trivial a ha]
  have orthogonal := ρ.avg_eq_zero_iff.1 h _ fixed
  rw [(ρ.isProjection_component N χ).inner_self] at orthogonal
  exact occurs (by simpa using orthogonal)

/-- Lemma 8.3 for one vector: only the characters that occur in it have to escape rarely. -/
theorem ex_sq_norm_avg_span_le (μ : Law ι) (B : ι → Set A) {p : ℝ}
    (escape : ∀ χ, ρ.component N χ f ≠ 0 → (μ.pr fun i => ∀ a ∈ B i, χ a = 0) ≤ p) :
    (μ.ex fun i => ‖ρ.avg (N.span (B i)) f‖ ^ 2) ≤ p * ‖f‖ ^ 2 := by
  classical
  rw [μ.ex_congr fun i => ρ.sq_norm_avg_span N (B i) f, Law.ex_sum, ← ρ.sum_sq_norm_component N f, Finset.mul_sum]
  refine Finset.sum_le_sum fun χ _ => ?_
  by_cases zero : ρ.component N χ f = 0
  · simp [zero]
  · rw [Law.ex_ite]
    linarith [mul_le_mul_of_nonneg_right (escape χ zero) (sq_nonneg ‖ρ.component N χ f‖)]

end AESIndependence.InversionColumn
