import DeterminantPCP.Definitions

/-!
# Degree along a direction

The functions of degree at most `d` along a direction form a vector space, and degrees add under products (Section 5.3).
-/

noncomputable section

namespace DeterminantPCP

variable {F X X' Y Y' ι : Type} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup X'] [Module F X']
  [AddCommGroup Y] [Module F Y] [AddCommGroup Y'] [Module F Y'] {d d' : ℕ} {h : X} {f g : X → Y}

variable (F Y) in
/-- The functions of one variable that are polynomials of degree at most `d`, with coefficients in `Y`. -/
def polynomials (d : ℕ) : Submodule F (F → Y) := .span F {φ | ∃ i ≤ d, ∃ y : Y, φ = fun t => t ^ i • y}

theorem monomial_mem_polynomials {i : ℕ} (hi : i ≤ d) (y : Y) : (fun t : F => t ^ i • y) ∈ polynomials F Y d :=
  Submodule.subset_span ⟨i, hi, y, rfl⟩

theorem sum_mem_polynomials (s : Finset ι) {φ : ι → F → Y} (hφ : ∀ i ∈ s, φ i ∈ polynomials F Y d) :
    (fun t => ∑ i ∈ s, φ i t) ∈ polynomials F Y d := by
  simpa only [Finset.sum_fn] using Submodule.sum_mem _ hφ

theorem mem_polynomials {φ : F → Y} :
    φ ∈ polynomials F Y d ↔ ∃ y : Fin (d + 1) → Y, ∀ t, φ t = ∑ i : Fin (d + 1), t ^ i.val • y i := by
  refine ⟨fun hφ => ?_, fun ⟨y, hy⟩ => ?_⟩
  · induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨i, hi, y, rfl⟩ := hφ
      exact ⟨fun j => if j = ⟨i, by omega⟩ then y else 0, fun t => by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' =>
      obtain ⟨⟨y, hy⟩, y', hy'⟩ := h, h'
      exact ⟨y + y', by simp [hy, hy', Finset.sum_add_distrib]⟩
    | smul c _ _ h =>
      obtain ⟨y, hy⟩ := h
      exact ⟨c • y, by simp [hy, Finset.smul_sum, smul_comm c]⟩
  · rw [funext hy]
    exact sum_mem_polynomials _ fun i _ => monomial_mem_polynomials (Nat.le_of_lt_succ i.2) _

theorem degreeAlong_iff : DegreeAlong F f d h ↔ ∀ x, (fun t : F => f (x + t • h)) ∈ polynomials F Y d := by
  simp only [DegreeAlong, mem_polynomials]

namespace DegreeAlong

theorem congr (hf : DegreeAlong F f d h) (same : ∀ x, f x = g x) : DegreeAlong F g d h := funext same ▸ hf

theorem mono (hf : DegreeAlong F f d h) (le : d ≤ d') : DegreeAlong F f d' h :=
  degreeAlong_iff.2 fun x =>
    Submodule.span_mono (by exact fun _ ⟨i, hi, y⟩ => ⟨i, hi.trans le, y⟩) (degreeAlong_iff.1 hf x)

theorem const (y : Y) : DegreeAlong F (fun _ : X => y) d h :=
  degreeAlong_iff.2 fun _ => by simpa using monomial_mem_polynomials (F := F) d.zero_le y

theorem add (hf : DegreeAlong F f d h) (hg : DegreeAlong F g d h) : DegreeAlong F (fun x => f x + g x) d h :=
  degreeAlong_iff.2 fun x => Submodule.add_mem _ (degreeAlong_iff.1 hf x) (degreeAlong_iff.1 hg x)

theorem sub (hf : DegreeAlong F f d h) (hg : DegreeAlong F g d h) : DegreeAlong F (fun x => f x - g x) d h :=
  degreeAlong_iff.2 fun x => Submodule.sub_mem _ (degreeAlong_iff.1 hf x) (degreeAlong_iff.1 hg x)

theorem sum (s : Finset ι) {f : ι → X → Y} (hf : ∀ i ∈ s, DegreeAlong F (f i) d h) :
    DegreeAlong F (fun x => ∑ i ∈ s, f i x) d h :=
  degreeAlong_iff.2 fun x => sum_mem_polynomials s fun i hi => degreeAlong_iff.1 (hf i hi) x

/-- Degrees add under products. -/
theorem mul {f g : X → F} (hf : DegreeAlong F f d h) (hg : DegreeAlong F g d' h) :
    DegreeAlong F (fun x => f x * g x) (d + d') h := by
  refine degreeAlong_iff.2 fun x => ?_
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := hf x, hg x
  simp only [hy, hy', Finset.sum_mul_sum]
  refine sum_mem_polynomials _ fun i _ => sum_mem_polynomials _ fun j _ => ?_
  convert monomial_mem_polynomials (F := F) (show i.val + j.val ≤ d + d' by omega) (y i * y' j) using 2
  simp only [smul_eq_mul]
  ring

theorem const_mul {f : X → F} (hf : DegreeAlong F f d h) (c : F) : DegreeAlong F (fun x => c * f x) d h :=
  ((const (d := 0) c).mul hf).mono (by omega)

theorem prod (s : Finset ι) {f : ι → X → F} (hf : ∀ i ∈ s, DegreeAlong F (f i) d h) :
    DegreeAlong F (fun x => ∏ i ∈ s, f i x) (s.card * d) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (F := F) (d := 0) (h := h) (1 : F)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((hf i (by simp)).mul (ih fun j hj => hf j (by simp [hj]))).mono (le_of_eq (by ring))

/-- A linear map of the values does not raise the degree. -/
theorem map (hf : DegreeAlong F f d h) (L : Y →ₗ[F] Y') : DegreeAlong F (fun x => L (f x)) d h := fun x =>
  let ⟨y, hy⟩ := hf x
  ⟨fun i => L (y i), fun t => by simp [hy]⟩

/-- A linear map of the points takes lines to lines. -/
theorem comp (L : X' →ₗ[F] X) {h : X'} (hf : DegreeAlong F f d (L h)) : DegreeAlong F (fun x => f (L x)) d h :=
  fun x => by simpa using hf (L x)

theorem apply {f : X → ι → Y} (hf : DegreeAlong F f d h) (i : ι) : DegreeAlong F (fun x => f x i) d h :=
  hf.map (LinearMap.proj (R := F) (φ := fun _ : ι => Y) i)

theorem pi {f : X → ι → Y} (hf : ∀ i, DegreeAlong F (fun x => f x i) d h) : DegreeAlong F f d h := fun x => by
  choose y hy using fun i => hf i x
  exact ⟨fun k i => y i k, fun t => funext fun i => by simpa [Finset.sum_apply] using hy i t⟩

theorem dotProduct [Fintype ι] {f g : X → ι → F} (hf : DegreeAlong F f d h) (hg : DegreeAlong F g d' h) :
    DegreeAlong F (fun x => f x ⬝ᵥ g x) (d + d') h :=
  sum _ fun i _ => (hf.apply i).mul (hg.apply i)

theorem of_affine (hf : ∀ x, ∃ y, ∀ t : F, f (x + t • h) = f x + t • y) : DegreeAlong F f 1 h := fun x =>
  let ⟨y, hy⟩ := hf x
  ⟨![f x, y], fun t => by simp [hy, Fin.sum_univ_succ]⟩

theorem linear (L : X →ₗ[F] Y) : DegreeAlong F (fun x => L x) 1 h := of_affine fun x => ⟨L h, by simp⟩

/-- Adding a direction along which `f` has degree one raises the degree by at most one. -/
theorem add_direction {h' : X} (hf : DegreeAlong F f d h) (one : DegreeAlong F f 1 h') :
    DegreeAlong F f (d + 1) (h + h') := by
  refine degreeAlong_iff.2 fun x => ?_
  have split (t : F) : f (x + t • (h + h')) = f (x + t • h) + t • (f (x + h' + t • h) - f (x + t • h)) := by
    obtain ⟨y, hy⟩ := one (x + t • h)
    have at_zero : f (x + t • h) = y 0 := by simpa [Fin.sum_univ_succ] using hy 0
    have at_one : f (x + t • h + h') = y 0 + y 1 := by simpa [Fin.sum_univ_succ] using hy 1
    rw [smul_add, ← add_assoc, hy, add_right_comm x h', at_one, at_zero]
    simp [Fin.sum_univ_succ]
  simp only [split]
  refine Submodule.add_mem _ (degreeAlong_iff.1 (hf.mono d.le_succ) x) ?_
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := hf x, hf (x + h')
  simp only [hy, hy', ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_smul, ← pow_succ']
  exact sum_mem_polynomials _ fun i _ => monomial_mem_polynomials (by omega) _

end DegreeAlong

end DeterminantPCP
