import BlockCiphers.SumsOfProducts.BilinearMasks.DeterminedFunctions
import BlockCiphers.SumsOfProducts.NormalForm.DecoderIdentity

/-! For all positive `a` and `b` there are `κ > 0` and a function `G(z, α)` over `F2`, of degree at most `κ/b` in
the `κ` bits `α`, such that adding `σ α^p` to every `z_p` changes `G` by `σ ∏ α_i` (`exists_shift`). Here `p` ranges
over sets of at most `κ/a` indices. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

namespace Shift

variable {ι : Type}

/-- The type of pairs `(z, α)`. -/
abbrev Point (ι : Type) : Type := (Finset ι → F2) × (ι → F2)

/-- Shifting by `σ`: add `σ α^p` to each coordinate `z_p` and keep `α`. -/
def shift (σ : F2) (x : Point ι) : Point ι := (fun p => x.1 p + σ * monom p x.2, x.2)

/-- The functions invariant under every shift. -/
def invariants (ι : Type) : Subalgebra F2 (Point ι → F2) where
  carrier := {f | ∀ σ x, f (shift σ x) = f x}
  mul_mem' := fun hf hg σ x => by simp only [Pi.mul_apply, hf σ x, hg σ x]
  add_mem' := fun hf hg σ x => by simp only [Pi.add_apply, hf σ x, hg σ x]
  algebraMap_mem' := fun _ _ _ => rfl
  one_mem' := fun _ _ => rfl
  zero_mem' := fun _ _ => rfl

/-- The functions `α^S z_p + z_{S ∪ p}` are unchanged by shifts; these are the basic invariants. -/
theorem shift_pair [DecidableEq ι] (S p : Finset ι) (σ : F2) (x : Point ι) :
    monom S (shift σ x).2 * (shift σ x).1 p + (shift σ x).1 (S ∪ p) = monom S x.2 * x.1 p + x.1 (S ∪ p) := by
  simp only [shift, monom_union]
  linear_combination ZModModule.add_self (σ * monom S x.2 * monom p x.2)

/-- The function that returns the coordinate `z_p` of a point. -/
def coord (p : Finset ι) (x : Point ι) : F2 := x.1 p

/-- The span of the terms `α^I φ`, where `|I| ≤ n` and `φ` depends on at most `d` coordinates `z_p` with
`|p| ≤ r`. -/
def terms (ι : Type) (d r n : ℕ) : Submodule F2 (Point ι → F2) :=
  Submodule.span F2 {f | ∃ (I : Finset ι) (P : Finset (Finset ι)) (φ : Point ι → F2), #I ≤ n ∧ #P ≤ d ∧
    (∀ p ∈ P, #p ≤ r) ∧ φ ∈ Det (coord '' (P : Set (Finset ι))) ∧ f = fun x => monom I x.2 * φ x}

theorem term_mem {d r n : ℕ} {I : Finset ι} {P : Finset (Finset ι)} {φ : Point ι → F2} (hI : #I ≤ n)
    (hP : #P ≤ d) (hr : ∀ p ∈ P, #p ≤ r) (hφ : φ ∈ Det (coord '' (P : Set (Finset ι)))) :
    (fun x => monom I x.2 * φ x) ∈ terms ι d r n :=
  Submodule.subset_span ⟨I, P, φ, hI, hP, hr, hφ, rfl⟩

theorem degLE_of_mem_terms [Finite ι] {d r n : ℕ} {f : Point ι → F2} (hf : f ∈ terms ι d r n)
    (z : Finset ι → F2) : DegLE (fun α => f (z, α)) n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨I, P, φ, hI, -, -, hφ, rfl⟩ := hf
    have : (fun α => monom I α * φ (z, α)) = φ (z, 0) • monom I := by
      funext α
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, hφ (z, α) (z, 0)]
      rintro _ ⟨p, -, rfl⟩
      rfl
    exact this ▸ Submodule.smul_mem _ _ (degLE_monom hI)
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

theorem congr_of_mem_terms {d r n : ℕ} {f : Point ι → F2} (hf : f ∈ terms ι d r n) {z z' : Finset ι → F2}
    (h : ∀ p, #p ≤ r → z p = z' p) (α : ι → F2) : f (z, α) = f (z', α) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨I, P, φ, -, -, hr, hφ, rfl⟩ := hf
    refine congrArg _ (hφ _ _ ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact h p (hr p hp)
  | zero => rfl
  | add f g _ _ hf hg => rw [Pi.add_apply, Pi.add_apply, hf, hg]
  | smul c f _ hf => rw [Pi.smul_apply, Pi.smul_apply, hf]

/-- A single stage: up to invariants, the degree in `α` drops by `d s`, provided it exceeds `16 d s`. -/
theorem terms_le {d r r' n n' s : ℕ} (hr : r + s ≤ r') (hs : 16 * d * s ≤ n') (hn : n ≤ n' + d * s) :
    terms ι d r n ≤ terms ι (d * (1 + 16 * d)) r' n' ⊔ (invariants ι).toSubmodule := by
  classical
  rw [terms, Submodule.span_le]
  rintro _ ⟨I, P, φ, hI, hP, hPr, hφ, rfl⟩
  rcases le_or_gt #I n' with hI' | hI'
  · exact Submodule.mem_sup_left
      (term_mem hI' (hP.trans (by nlinarith)) (fun p hp => by have := hPr p hp; omega) hφ)
  obtain ⟨B, R, hB, hR, hBR⟩ := exists_monom_eq_prod (Fin (16 * d)) (s := s) (S := I) (by simpa using hs.trans hI'.le)
  rw [Set.image_eq_range] at hφ
  obtain ⟨Φ, hΦ⟩ := mem_det_range.1 hφ
  obtain ⟨ℓ, ψ, Θ, hΘ⟩ := exists_decoder (ι := (P : Set (Finset ι))) (e := d) (m := 16 * d)
    (by have : Fintype.card (P : Set (Finset ι)) = #P := Fintype.card_coe P; omega) Φ
  let t : Point ι → ↥(P : Set (Finset ι)) → F2 := fun x p => coord p.1 x
  let w : Point ι → Fin (16 * d) → F2 := fun x i => ℓ i fun p => coord (B i ∪ p.1) x
  let θ : Point ι → F2 := fun x => monom R x.2 *
    Θ (fun i => monom (B i) x.2) fun i => ℓ i fun p => monom (B i) x.2 * x.1 p + x.1 (B i ∪ p)
  have hθ : θ ∈ invariants ι := fun σ x => by
    simp only [θ, shift_pair]
    rfl
  let g : Finset (Fin (16 * d)) → Point ι → F2 := fun T x => monom (R ∪ Tᶜ.biUnion B) x.2 * (ψ T (t x) * ∏ i ∈ T, w x i)
  have key : (fun x => monom I x.2 * φ x) = θ - ∑ T : Finset (Fin (16 * d)) with d < #T, g T := by
    funext x
    have hl : ∀ i, (ℓ i fun p => monom (B i) x.2 * x.1 p + x.1 (B i ∪ p)) =
        monom (B i) x.2 * ℓ i (t x) + w x i := fun i => by
      rw [← smul_eq_mul (monom (B i) x.2) (ℓ i (t x)), ← map_smul, ← map_add]
      rfl
    rw [Pi.sub_apply, eq_sub_iff_add_eq, Finset.sum_apply]
    simp only [θ, hl, hΘ, g, monom_union, monom_biUnion]
    rw [mul_add, ← mul_assoc, mul_comm (monom R x.2), ← hBR, mul_sum, hΦ]
    refine congrArg _ (sum_congr rfl fun T _ => by ring)
  rw [SetLike.mem_coe, key]
  refine Submodule.sub_mem _ (Submodule.mem_sup_right hθ) (Submodule.mem_sup_left (Submodule.sum_mem _ ?_))
  intro T hT
  let P' : Finset (Finset ι) := P ∪ (univ ×ˢ P).image fun y : Fin (16 * d) × Finset ι => B y.1 ∪ y.2
  have hc : ∀ p ∈ P', coord p ∈ Det (coord '' (P' : Set (Finset ι))) := fun p hp => subset_det _ ⟨p, hp, rfl⟩
  refine term_mem (P := P') ?_ ?_ ?_ (mul_mem ?_ ?_)
  · have h1 : d * s ≤ #T * s := Nat.mul_le_mul_right _ (mem_filter.1 hT).2.le
    have h2 := card_union_le R (Tᶜ.biUnion B)
    have h3 := card_biUnion_le_card_mul Tᶜ B s fun i _ => (hB i).le
    rw [← card_compl_add_card T, add_mul] at hR
    omega
  · refine (card_union_le _ _).trans ((Nat.add_le_add hP card_image_le).trans ?_)
    rw [card_product, card_univ, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (16 * d) hP]
  · intro p hp
    rcases mem_union.1 hp with hp | hp
    · have := hPr p hp; omega
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := mem_image.1 hp
      have := hPr q (mem_product.1 hq).2
      have h := card_union_le (B i) q
      rw [hB] at h
      exact h.trans (by omega)
  · exact comp_mem_det (fun p : (P : Set (Finset ι)) => hc p (mem_union_left _ p.2)) (ψ T)
  · have hw : (fun x => ∏ i ∈ T, w x i) = ∏ i ∈ T, fun x => w x i := (Finset.prod_fn T _).symm
    change (fun x => ∏ i ∈ T, w x i) ∈ _
    rw [hw]
    exact prod_mem fun i _ => comp_mem_det (fun p : (P : Set (Finset ι)) => hc (B i ∪ p.1)
      (mem_union_right _ (mem_image.2 ⟨(i, p), mem_product.2 ⟨mem_univ _, p.2⟩, rfl⟩))) (ℓ i)

/-- How many coordinates of `z` a term depends on after `k` stages. -/
def width (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => width a k * (1 + 16 * width a k)

theorem width_dvd (a : ℕ) {j k : ℕ} (h : j ≤ k) : width a j ∣ width a k := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.mul_right _

theorem width_pos {a : ℕ} (ha : 0 < a) (k : ℕ) : 0 < width a k := by
  induction k with
  | zero => exact ha
  | succ k ih => exact Nat.mul_pos ih (by omega)

/-- The stages iterated: for `D = width a K`, every stage reduces the degree by `D` and lets the sets grow by
at most `D / a`. -/
theorem terms_le_iterate {a K : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≤ K) :
    terms ι a 0 ((16 + K) * width a K) ≤
      terms ι (width a k) (k * (width a K / a)) ((16 + (K - k)) * width a K) ⊔ (invariants ι).toSubmodule := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    refine (ih (by omega)).trans (sup_le ?_ le_sup_right)
    have hD : width a k * (width a K / width a k) = width a K := Nat.mul_div_cancel' (width_dvd a (by omega))
    refine terms_le (s := width a K / width a k) ?_ ?_ ?_
    · rw [add_mul, one_mul]
      exact Nat.add_le_add_left
        (Nat.div_le_div_left (Nat.le_of_dvd (width_pos ha k) (width_dvd a k.zero_le)) ha) _
    · rw [mul_assoc, hD]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [hD, ← add_one_mul]
      exact Nat.mul_le_mul_right _ (by omega)

end Shift

open Shift

/-- Subsets of `Fin κ` of cardinality at most `κ / a`. -/
abbrev SmallSet (κ a : ℕ) : Type := {p : Finset (Fin κ) // a * p.card ≤ κ}

/-- The shift identity, for a function `G` that reads `z p` only for sets `p` holding at most a fraction
`1 / a` of the indices and whose degree in `α` is at most `κ / b`. -/
theorem exists_shift {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ κ : ℕ, 0 < κ ∧ ∃ G : (SmallSet κ a → F2) → (Fin κ → F2) → F2,
      (∀ z, DegLE (G z) (κ / b)) ∧
      ∀ σ α z, G (fun p => z p + σ * monom p.1 α) α + G z α = σ * ∏ i, α i := by
  set D := width a (16 * b) with hD
  have hD0 : 0 < D := width_pos ha _
  set κ := b * (16 * D) with hκ
  refine ⟨κ, by positivity, ?_⟩
  have h0 : (fun x : Point (Fin κ) => monom univ x.2 * coord ∅ x) ∈ terms (Fin κ) a 0 ((16 + 16 * b) * D) :=
    term_mem (P := {∅}) (by rw [card_univ, Fintype.card_fin, hκ]; nlinarith) ha (by simp)
      (subset_det _ ⟨∅, by simp, rfl⟩)
  obtain ⟨g, hg, v, hv, hgv⟩ := Submodule.mem_sup.1 (terms_le_iterate ha le_rfl h0)
  let ext : (SmallSet κ a → F2) → Finset (Fin κ) → F2 := fun z p => if h : a * #p ≤ κ then z ⟨p, h⟩ else 0
  refine ⟨fun z α => g (ext z, α), fun z => ?_, fun σ α z => ?_⟩
  · have := degLE_of_mem_terms hg (ext z)
    rwa [Nat.sub_self, add_zero, ← hD, ← Nat.mul_div_cancel_left (16 * D) hb] at this
  · have hext : g (ext fun p => z p + σ * monom p.1 α, α) = g (shift σ (ext z, α)) := by
      refine congr_of_mem_terms hg (fun p hp => ?_) α
      have h : a * #p ≤ κ := by
        have h1 := Nat.mul_le_mul_left a hp
        have h2 := Nat.mul_le_mul_left (16 * b) (Nat.mul_div_le D a)
        rw [← hD] at h1
        nlinarith
      simp only [ext, dite_eq_left h]
    have h1 := congrFun hgv (shift σ (ext z, α))
    have h2 := congrFun hgv (ext z, α)
    rw [Pi.add_apply, hv σ] at h1
    simp only [Pi.add_apply, shift, coord, monom, prod_empty, mul_one] at h1 h2 hext ⊢
    rw [hext]
    linear_combination h1 + h2 + ZModModule.add_self ((∏ i, α i) * ext z ∅ - v (ext z, α))

end Pke.NormalForm
