import PlantedClique.TensorPca.Affine
import PlantedClique.TensorPca.Numerals
import PlantedClique.TensorPca.RandomMeans

/-!
# Tests on real inputs

The paper's tests are random circuits that read the digits of real numbers. Its proofs substitute affine maps into them,
so it has to follow rounding errors, by way of near-tests (Remark 14.11) and robust tests (Section 14.8).

We use a wider class instead, which is closed under these substitutions exactly. It keeps the one property of a circuit
that the proofs need: if the input is an affine function of some signs, then the test is the mean of a small random
circuit in these signs (`Tossable`). A circuit has this property whatever real coefficients the affine function has
(`realTest_of_circuit`), by Muroga's theorem on threshold gates (`hasCirc_threshold`, in the companion note 000188).
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Complexity Finset Matrix MeasureTheory

variable {U V I α : Type} [AddCommGroup U] [Module ℝ U] [MeasurableSpace U] [AddCommGroup V] [Module ℝ V]
  [MeasurableSpace V] [MeasurableSpace α] {m m' C C' : ℕ}

/-- `F` is a test on real inputs, of size about `m ^ C`. Whenever the input is an affine function of `ℓ` signs, a random
circuit of size `(m + ℓ + 2) ^ C` reads these signs and tosses one whose mean is the value of `F`. -/
structure RealTest (m C : ℕ) (F : V → ℝ) : Prop where
  measurable : Measurable F
  tossable : ∀ (J : Type) [Fintype J] (g : (J → ℝ) → V), Affine g →
    Tossable ((m + Fintype.card J + 2) ^ C) fun y : J → Bool => F (g fun j => sgn (y j))

/-- The means of the random circuits of size `s` are the convex hull of the circuits of that size. -/
private theorem tossable_iff_mem_convexHull {X : Type} [Bits X] {s : ℕ} {f : X → ℝ} :
    Tossable s f ↔ f ∈ convexHull ℝ ((sgn ∘ ·) '' {g : X → Bool | LocalCirc g s}) := by
  refine ⟨fun h => ?_, fun mem => ?_⟩
  · obtain ⟨C, small, tosses⟩ := h.toss
    have mean : f = ∑ g ∈ C.support, C.mass g • (sgn ∘ g) := funext fun x => by
      simpa [tosses, C.ex_eq_sum_support] using (h.ex_sgn x).symm
    exact mean ▸ (convex_convexHull ℝ _).sum_mem (fun g _ => C.mass_nonneg g) (C.sum_mass_of_subset le_rfl)
      fun g mem => subset_convexHull ℝ _ (Set.mem_image_of_mem _ (small g mem))
  · obtain ⟨ι, _, p, z, nonneg, total, circuits, rfl⟩ := mem_convexHull_iff_exists_fintype.1 mem
    choose g small same using circuits
    exact (Tossable.mix (.ofFinset univ p (fun i _ => nonneg i) total) fun i => .sgn (small i)).congr fun x => by
      simp [Law.ex_ofFinset, ← same]

/-- A random circuit may have real numbers for coins. There are only finitely many circuits, so their convex hull is
closed, and a mean of points of a closed convex set lies in it. -/
theorem tossable_ex {X : Type} [Bits X] [Finite X] {s : ℕ} (μ : Random α) {f : α → X → ℝ} (h : ∀ a, Tossable s (f a))
    (measurable : ∀ x, Measurable (f · x)) : Tossable s fun x => μ.ex (f · x) := by
  have := Fintype.ofFinite X
  have integrable (x : X) : Integrable (f · x) μ.toMeasure := .of_bounded (measurable x) fun a => (h a).bounded x
  have mean : Tossable s (∫ a, f a ∂μ) := tossable_iff_mem_convexHull.2 <|
    (convex_convexHull ℝ _).integral_mem (((Set.toFinite _).image _).isClosed_convexHull ℝ)
      (.of_forall fun a => tossable_iff_mem_convexHull.1 (h a)) (.of_eval integrable)
  exact mean.congr fun x => (eval_integral integrable x).symm

namespace RealTest

variable {F : V → ℝ}

theorem bounded (h : RealTest m C F) (v : V) : |F v| ≤ 1 := (h.tossable Unit _ (.const v)).bounded fun _ => true

theorem mono (h : RealTest m C F) (hm : m ≤ m') (hC : C ≤ C') : RealTest m' C' F :=
  ⟨h.measurable, fun J _ g affine => (h.tossable J g affine).mono (by gcongr; omega)⟩

/-- A power in the base can be moved to the exponent. -/
theorem of_pow {c : ℕ} (h : RealTest (m ^ (c + 1)) C F) : RealTest m ((c + 1) * C) F := by
  refine ⟨h.measurable, fun J _ g affine => (h.tossable J g affine).mono ?_⟩
  rw [pow_mul, add_assoc, add_assoc]
  exact Nat.pow_le_pow_left ((Nat.add_le_add_left (Nat.le_self_pow c.succ_ne_zero _) _).trans
    (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) c.succ_ne_zero)) C

/-- An affine substitution is free, whatever real numbers its coefficients are. -/
theorem comp (h : RealTest m C F) {g : U → V} (affine : Affine g := by fun_prop)
    (measurable : Measurable g := by fun_prop) : RealTest m C fun u => F (g u) :=
  ⟨h.measurable.fun_comp measurable, fun J _ _ inner => h.tossable J _ (affine.comp inner)⟩

/-- So are coins of any kind. -/
theorem mix (μ : Random α) {F : α → V → ℝ} (h : ∀ a, RealTest m C (F a))
    (measurable : Measurable fun p : V × α => F p.2 p.1 := by fun_prop) : RealTest m C fun v => μ.ex fun a => F a v :=
  ⟨Random.measurable_ex measurable_const measurable, fun J _ g affine =>
    tossable_ex μ (fun a => (h a).tossable J g affine) fun _ => measurable.comp measurable_prodMk_left⟩

/-- The same for coins with finitely many values, which need no proof of measurability. -/
theorem mix_law {Ω : Type} (μ : Law Ω) {F : Ω → V → ℝ} (h : ∀ ω, RealTest m C (F ω)) :
    RealTest m C fun v => μ.ex fun ω => F ω v :=
  ⟨Random.measurable_law_ex μ fun ω => (h ω).measurable, fun J _ g affine => .mix μ fun ω => (h ω).tossable J g affine⟩

/-- A test may be scaled down. -/
theorem const_mul (h : RealTest m C F) {c : ℝ} (hc : |c| ≤ 1) : RealTest m (C + 1) fun v => c * F v :=
  ⟨measurable_const.mul h.measurable, fun J _ g affine =>
    (Tossable.mul ⟨fun _ => hc, .const _⟩ (h.tossable J g affine)).mono <| by
      rw [zero_add]; exact Nat.pow_lt_pow_succ (by omega)⟩

/-- To prove that `F` is a test, it is enough to toss a sign of mean `F y` when every affine function of the input `y`
is easy to compute. -/
theorem of_easy (c : ℕ) {K : ℕ} (measurable : Measurable F)
    (h : ∀ (X : Type) [Bits X] (Z : ℕ) (y : X → V), 2 ≤ Z → m ^ c ≤ Z →
      (∀ a : V → ℝ, Affine a → EasyReal Z fun x => a (y x)) → Tossable (Z ^ K) fun x => F (y x)) :
    RealTest m ((c + 5) * K) F := by
  refine ⟨measurable, fun J _ g affine => ?_⟩
  have room : 2 ^ 4 * (m + Fintype.card J + 2) ≤ (m + Fintype.card J + 2) ^ (c + 5) := by
    rw [pow_succ _ (c + 4)]
    gcongr ?_ ^ ?_ * _ <;> omega
  rw [pow_mul]
  refine h _ _ _ (by omega) (by gcongr ?_ ^ ?_ <;> omega) fun a ha => ?_
  obtain ⟨w, formula⟩ := (ha.comp affine).exists_coefficients
  exact (((EasyReal.sum univ fun j => (EasyReal.sgn (localCirc_wires (.apply j))).const_mul (w j)).add
    (.const _)).congr fun _ => formula _).mono (by omega)

end RealTest

/-- Every circuit that reads digits and has its values in `[-1, 1]` is a test. With `RealTest.mix` for their coins, this
covers the paper's tests. -/
theorem realTest_of_circuit (C : ℕ) : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (m : ℕ) (f : (I → ℝ) → ℝ),
    HasRealCirc (fun y (_ : Unit) => f y) (m ^ C) → (∀ y, |f y| ≤ 1) → RealTest m K f := by
  -- Here and in the other bounds on sizes, the exponent is left open until `poly_size` or `easy` finds one.
  apply Exists.intro
  intro I _ m f circuit bounded
  apply RealTest.of_easy C (circuit.measurable.eval (a := ()))
  intro X _ Z y hZ size forms
  obtain ⟨A, small, computes⟩ := circuit
  generalize m ^ C = S at *
  have output := localCirc_call small.localCirc (.pi fun i => localCirc_digits S (forms _ (.apply i)))
  exact (((easyReal_value (localCirc_apply output ())).congr fun x => computes (y x) ()).tossable fun _ =>
    bounded _).mono (by poly_size)

/-- Tossing signs whose means are the real inputs, and testing these signs, is a test on real inputs. -/
theorem realTest_signs : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (f : (I → Bool) → ℝ), Tossable Z f →
    RealTest Z K fun y => (signs y).ex f := by
  apply Exists.intro
  intro I _ Z f test
  apply RealTest.of_easy 1 (by fun_prop)
  intro X _ W y hW hZ forms
  rw [pow_one] at hZ
  easy [test.call, fun i => forms _ (.apply i)]

end PlantedClique.Pca
