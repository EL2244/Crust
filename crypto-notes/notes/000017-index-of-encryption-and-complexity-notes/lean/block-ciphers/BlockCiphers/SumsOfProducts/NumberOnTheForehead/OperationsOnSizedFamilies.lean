import BlockCiphers.SumsOfProducts.NumberOnTheForehead.AddingIdempotentVectors
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.FunctionsIntoFiniteFields
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.RewritingAsShortSums

/-! A `Gauge` measures the size of a family of algebra elements by counting linear maps and products, and
`Gauge.atom` collects the families with values in a given space. Multiplying, splitting, interpolating, adding a
vector of idempotents and guessing the value of a vector each rewrite such families as short sums. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

/-- A size measure for families `y ↦ φ y`, whose unit is the cost of one linear map or one product. -/
structure Gauge (K Y R : Type) [Field K] [CommRing R] [Algebra K R] where
  /-- The size of the family is bounded by the given number. -/
  Has : (Y → R) → ℕ → Prop
  const (a : R) : Has (fun _ => a) 0
  linear (π : R →ₗ[K] R) {φ : Y → R} {s : ℕ} : Has φ s → Has (fun y => π (φ y)) (s + 1)
  mul {φ φ' : Y → R} {s s' : ℕ} : Has φ s → Has φ' s' → Has (φ * φ') (s + s' + 1)

section Algebra
variable {K Y R ι : Type} [Field K] [CommRing R] [Algebra K R] (μ : Gauge K Y R) {U U' : Submodule K R}

/-- The families with values in `U`, each paired with a size. -/
def Gauge.atom (U : Submodule K R) : Set (Sized (Y → R)) := {p | (∀ y, p.1 y ∈ U) ∧ μ.Has p.1 p.2.toAdd}

theorem Gauge.atom_mono (h : U ≤ U') : μ.atom U ⊆ μ.atom U' := fun _ hp => ⟨fun y => h (hp.1 y), hp.2⟩

theorem Gauge.one_subset_atom (h : 1 ≤ U) : 1 ⊆ μ.atom U :=
  Set.one_subset.2 ⟨fun _ => Submodule.one_le.1 h, μ.const 1⟩

theorem Gauge.red_mul (U U' : Submodule K R) : Red (μ.atom U * μ.atom U') (μ.atom (U * U')) 0 1 := by
  rintro _ ⟨p, hp, q, hq, rfl⟩
  exact ⟨{(p.1 * q.1, .ofAdd (p.2.toAdd + q.2.toAdd + 1))}, le_rfl, by
    simpa using ⟨fun y => Submodule.mul_mem_mul (hp.1 y) (hq.1 y), μ.mul hp.2 hq.2⟩, by simp⟩

theorem Gauge.red_prod (s : Finset ι) (U : ι → Submodule K R) :
    Red (∏ i ∈ s, μ.atom (U i)) (μ.atom (∏ i ∈ s, U i)) 0 s.card := by
  induction s using Finset.cons_induction with
  | empty => exact .of_subset (μ.one_subset_atom le_rfl)
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons]
    exact (ih.mul_left _).trans (μ.red_mul _ _)

/-- A linear map applied to a family, together with the size of the result. -/
def Gauge.image (π : R →ₗ[K] R) (p : Sized (Y → R)) : Sized (Y → R) := (fun y => π (p.1 y), .ofAdd (p.2.toAdd + 1))

theorem Gauge.image_mem {π : R →ₗ[K] R} (h : ∀ u ∈ U, π u ∈ U') {p : Sized (Y → R)} (hp : p ∈ μ.atom U) :
    image π p ∈ μ.atom U' := ⟨fun y => h _ (hp.1 y), μ.linear π hp.2⟩

/-- A family lying in a sum of multiples of spaces decomposes as a sum of terms, each a constant times a
family in one of the spaces. -/
theorem Gauge.red_split [Fintype ι] (a : ι → R) (W : ι → Submodule K R) {c : ℕ} (hι : Fintype.card ι ≤ 2 ^ c)
    (h : U ≤ ⨆ i, (K ∙ a i) * W i) : Red (μ.atom U) (⋃ i, {(fun _ => a i, 1)} * μ.atom (W i)) c 1 := by
  obtain ⟨π, hπ⟩ := exists_split a W h
  refine .of_fintype hι fun p hp => ⟨fun i => (fun _ => a i, 1) * image (π i) p, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact Set.mem_iUnion.2 ⟨i, Set.mul_mem_mul rfl (μ.image_mem (fun u hu => (hπ u hu).1 i) hp)⟩
  · simp [image]
  · ext y
    simpa [image] using (hπ _ (hp.1 y)).2

theorem Gauge.red_iSup [Fintype ι] {W : ι → Submodule K R} {c : ℕ} (hι : Fintype.card ι ≤ 2 ^ c) (h : U ≤ ⨆ i, W i) :
    Red (μ.atom U) (⋃ i, μ.atom (W i)) c 1 := by
  have := μ.red_split (U := U) (fun _ => 1) W hι (by simpa [← Submodule.one_eq_span] using h)
  exact this.mono_right (Set.iUnion_mono fun i => (one_mul (μ.atom (W i))).subset)

variable [Fintype K] {lam : ℕ}

theorem card_units_le [Fintype Kˣ] (hK : Fintype.card K ≤ 2 ^ lam) : Fintype.card Kˣ ≤ 2 ^ lam :=
  (Fintype.card_le_of_injective _ Units.val_injective).trans hK

theorem Gauge.red_mask (hK : Fintype.card K ≤ 2 ^ lam) (U : Submodule K R) {v : R → ι → R} {d e : ℕ}
    (hv : ∀ i, IsPolyFun d fun θ => v θ i) (he : e * d + 1 < Fintype.card K) :
    Red (μ.atom (U * aff K (v 0) ^ e)) (⋃ θ : Kˣ, μ.atom (U * aff K (v (algebraMap K R θ)) ^ e)) lam 1 := by
  have := Fintype.ofFinite Kˣ
  exact μ.red_iSup (card_units_le hK) ((mul_le_mul_right (aff_pow_le_iSup hv he) U).trans (Submodule.mul_iSup _ _).le)

theorem Gauge.red_load [CharP K 2] [Fintype ι] (hK : Fintype.card K ≤ 2 ^ lam) (U U' : Submodule K R) (v : ι → R)
    {w : ι → R} (hw : ∀ i, IsIdempotentElem (w i)) {a e : ℕ} (he : e < 2 ^ a) (hι : 1 ≤ Fintype.card ι)
    (hQ : 2 ^ a * Fintype.card ι + 1 < Fintype.card K) :
    Red (μ.atom (U * aff K v ^ e) * μ.atom (U' * (alg K w).toSubmodule))
      (⋃ t : K, μ.atom (U * aff K (v + t • w) ^ e) * μ.atom (U' * aff K (v + t • w) ^ (2 ^ a * Fintype.card ι)))
      lam 2 := by
  have := Fintype.ofFinite Kˣ
  obtain ⟨π, π', hπ, hπ', hsum⟩ := exists_load U U' v hw he hι hQ
  refine .of_fintype (card_units_le hK) ?_
  rintro _ ⟨p, hp, p', hp', rfl⟩
  refine ⟨fun t => image (π t) p * image (π' t) p', fun t => ⟨?_, ?_⟩, ?_⟩
  · exact Set.mem_iUnion.2 ⟨t, Set.mul_mem_mul (μ.image_mem (hπ t) hp) (μ.image_mem (hπ' t) hp')⟩
  · simp only [image, Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
    omega
  · ext y
    simpa [image] using hsum _ (hp.1 y) _ (hp'.1 y)

end Algebra

theorem Gauge.red_guess {K Y Ω ι : Type} [Field K] [Fintype K] [Fintype ι] (μ : Gauge K Y (Ω → K)) {lam : ℕ}
    (hK : Fintype.card K ≤ 2 ^ lam) (U : Submodule K (Ω → K)) {A : Subalgebra K (Ω → K)} {v : ι → Ω → K}
    (hv : ∀ i, v i ∈ A) :
    Red (μ.atom (U * (alg K v).toSubmodule)) (μ.atom A.toSubmodule * μ.atom U) (lam * Fintype.card ι) 1 := by
  classical
  have card : Fintype.card (ι → K) ≤ 2 ^ (lam * Fintype.card ι) := by
    rw [Fintype.card_fun, pow_mul]
    exact Nat.pow_le_pow_left hK _
  refine (μ.red_split (ind v) (fun _ => U) card (mul_alg_le_iSup U v)).mono_right (Set.iUnion_subset fun p => ?_)
  exact Set.mul_subset_mul_right (Set.singleton_subset_iff.2 ⟨fun _ => ind_mem hv p, μ.const _⟩)

end Pke.Keys.Forehead
