import OptimalRounds.Sparse.SetsOfWords
import Shared.Probability.Fourier.EfronStein

/-!
# The Efron–Stein decomposition (Definition 13.1)

A function of `t` states is an orthogonal sum of components `Π_A f`, one for each set `A` of positions. The component
for `A` depends only on the words in `A`, and has mean zero in each of them. Its degree is `|A|`.

The shared library has this decomposition for any independent coordinates. Here coordinate `i` of a tuple `x` is
`swap x i`, the `t` words at position `i`.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Finset Function AESIndependence
open scoped RealInnerProductSpace

/-- A tuple of `t` states. -/
abbrev Tuple (Pos : Type) (b t : ℕ) := Fin t → State Pos b

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t : ℕ}

theorem card_tuple_pos : (0 : ℝ) < Fintype.card (Tuple Pos b t) := Nat.cast_pos.2 Fintype.card_pos

/-! ## One component -/

/-- The projection `Π_A`. -/
def component (A : Finset Pos) : TupleSpace (State Pos b) t →ₗ[ℝ] TupleSpace (State Pos b) t where
  toFun f := .toLp 2 fun x => EfronStein.component (fun _ => unif (Fin t → Word b)) (fun z => f (swap z)) A (swap x)
  map_add' _ _ := PiLp.ext fun _ => EfronStein.component_add ..
  map_smul' _ _ := PiLp.ext fun _ => EfronStein.component_const_mul ..

variable (f g : TupleSpace (State Pos b) t) (A : Finset Pos)

theorem inner_eq_ex : ⟪f, g⟫ = Fintype.card (Tuple Pos b t) *
    (Law.pi fun _ : Pos => unif (Fin t → Word b)).ex fun z => f (swap z) * g (swap z) := by
  rw [inner_eq_sum, sum_eq_card_mul_ex_unif, ← unif_pi, ← ex_unif_equiv (.piComm fun (_ : Pos) (_ : Fin t) => Word b)]
  rfl

theorem sum_component : ∑ A, component A f = f := by
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact EfronStein.sum_component _ (fun z => f (swap z)) (swap x)

theorem inner_component_component {A B : Finset Pos} (ne : A ≠ B) : ⟪component A f, component B g⟫ = 0 :=
  (inner_eq_ex _ _).trans (mul_eq_zero_of_right _ (EfronStein.ex_component_mul_component _ _ _ ne))

theorem inner_component : ⟪component A f, g⟫ = ⟪component A f, component A g⟫ := by
  rw [← Fintype.sum_eq_single A fun B ne => inner_component_component f g ne.symm, ← inner_sum, sum_component]

theorem isProjection_component : (component (b := b) (t := t) A).IsSymmetricProjection := by
  have symm : (component (b := b) (t := t) A).IsSymmetric := fun f g => by
    rw [inner_component, real_inner_comm, ← inner_component, real_inner_comm]
  exact ⟨LinearMap.ext fun f => ext_inner_right ℝ fun g => (symm _ g).trans (inner_component f g A).symm, symm⟩

theorem sum_sq_norm_component : ∑ A, ‖component A f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← sum_congr rfl fun A _ => (isProjection_component A).inner_self f, ← inner_sum, sum_component,
    real_inner_self_eq_norm_sq]

/-- `Π_A f` depends only on the words in `A`. -/
theorem ignores_component : Ignores Aᶜ (component A f) := fun _ _ same =>
  EfronStein.component_congr _ _ fun i hi => funext fun j => same j i (by simpa using hi)

/-- The tuple with the words `w` at position `i`, and zeros elsewhere. -/
def atPosition (i : Pos) (w : Fin t → Word b) : Tuple Pos b t := fun j => Pi.single i (w j)

/-- `Π_A f` has mean zero in each word of `A`. -/
theorem sum_component_eq_zero {A : Finset Pos} {i : Pos} (hi : i ∈ A) (x : Tuple Pos b t) :
    ∑ w, component A f (x + atPosition i w) = 0 := by
  have shift (w) : swap (x + atPosition i w) = update (swap x) i (swap x i + w) := by
    funext l j
    by_cases hl : l = i <;> simp [swap, atPosition, hl]
  have mean := EfronStein.ex_component_update (fun _ => unif (Fin t → Word b)) (fun z => f (swap z)) hi (swap x)
  rw [← ex_unif_comp (law_add_left (swap x i))] at mean
  simp only [← shift] at mean
  exact (sum_eq_card_mul_ex_unif _).trans (mul_eq_zero_of_right _ mean)

variable {f A} in
/-- A function that ignores the words in `K` has no component on a set that meets `K`. -/
theorem Ignores.component_eq_zero {K : Finset Pos} (hf : Ignores K f) (meets : ¬A ⊆ Kᶜ) : component A f = 0 := by
  have fixed : EfronStein.condEx (fun _ => unif (Fin t → Word b)) (fun z => f (swap z)) Kᶜ = fun z => f (swap z) :=
    funext fun z => (Law.ex_congr _ fun _ => hf _ (swap z) fun j i hi => by simp [swap, hi]).trans (Law.ex_const _ _)
  ext x
  have zero := EfronStein.component_condEx (fun _ => unif (Fin t → Word b)) (fun z => f (swap z)) A Kᶜ (swap x)
  rwa [fixed, ite_eq_right meets] at zero

/-! ## Several components -/

open Classical in
/-- The sum of the components `Π_A f` over the sets `A` with `P A`. -/
def components (P : Finset Pos → Prop) : TupleSpace (State Pos b) t →ₗ[ℝ] TupleSpace (State Pos b) t :=
  ∑ A with P A, component A

variable (P : Finset Pos → Prop)

theorem components_eq_sum [DecidablePred P] : components P f = ∑ A with P A, component A f := by
  rw [components, LinearMap.sum_apply]
  congr

theorem components_split (Q : Finset Pos → Prop) :
    components P f = components (fun A => P A ∧ Q A) f + components (fun A => P A ∧ ¬Q A) f := by
  classical simp only [components_eq_sum, ← filter_filter, sum_filter_add_sum_filter_not]

variable {f P}

theorem Ignores.components_eq_self {K : Finset Pos} (hf : Ignores K f) (hP : ∀ A ⊆ Kᶜ, P A) : components P f = f := by
  classical
  rw [components_eq_sum, sum_filter_of_ne fun A _ ne => hP A (not_not.1 (mt hf.component_eq_zero ne)), sum_component]

theorem components_components {Q : Finset Pos → Prop} (imp : ∀ A, Q A → P A) :
    components P (components Q f) = components Q f := by
  classical
  rw [components_eq_sum _ P, sum_filter_of_ne fun A _ => not_imp_comm.1 fun hA => ?_, sum_component]
  refine ext_inner_right ℝ fun g => ?_
  rw [(isProjection_component A).isSymmetric, components_eq_sum, sum_inner, inner_zero_left]
  exact sum_eq_zero fun B hB => inner_component_component f g fun same => hA (same ▸ imp B (mem_filter.1 hB).2)

variable (P) in
theorem isProjection_components : (components (b := b) (t := t) P).IsSymmetricProjection :=
  ⟨LinearMap.ext fun _ => components_components fun _ => id,
    LinearMap.isSymmetric_sum _ fun A _ => (isProjection_component A).isSymmetric⟩

/-! ## Low degrees -/

variable {A} in
/-- A function of few words takes each of its values on many tuples. -/
theorem Ignores.sq_apply_le (hf : Ignores Aᶜ f) (x : Tuple Pos b t) :
    f x ^ 2 * Fintype.card (Tuple Pos b t) ≤ 2 ^ (b * #A * t) * ‖f‖ ^ 2 := by
  let shifts := Fintype.piFinset fun _ : Fin t => statesOn b Aᶜ
  have count : Fintype.card (Tuple Pos b t) = 2 ^ (b * #A * t) * #shifts := by
    rw [Fintype.card_piFinset_const, card_statesOn, pow_mul, pow_mul, ← mul_pow, ← pow_add, card_add_card_compl]
    simp
  have same : ∀ δ ∈ shifts, f (x + δ) ^ 2 = f x ^ 2 := fun δ hδ =>
    congrArg (· ^ 2) (hf _ _ fun j i hi => by simp [mem_statesOn.1 (Fintype.mem_piFinset.1 hδ j) i hi])
  calc f x ^ 2 * Fintype.card (Tuple Pos b t)
    _ = 2 ^ (b * #A * t) * ∑ δ ∈ shifts, f (x + δ) ^ 2 := by
      rw [sum_eq_card_nsmul same, nsmul_eq_mul, count]
      push_cast
      ring
    _ ≤ 2 ^ (b * #A * t) * ∑ δ, f (x + δ) ^ 2 := by gcongr; exact subset_univ _
    _ = _ := by rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp (.addLeft x) (f · ^ 2)]; rfl

/-- A component `u` of a distribution is short, because `‖u‖² = ⟪f, u⟫` is at most the largest value of `u`. -/
theorem sq_norm_component_le (nonneg : ∀ x, 0 ≤ f x) (mass : ∑ x, f x ≤ 1) :
    ‖component A f‖ ^ 2 * Fintype.card (Tuple Pos b t) ≤ 2 ^ (b * #A * t) := by
  obtain ⟨x, largest⟩ := Finite.exists_max fun x => |component A f x|
  have le_max : ‖component A f‖ ^ 2 ≤ |component A f x| := by
    rw [← (isProjection_component A).inner_self, inner_eq_sum]
    refine le_trans ?_ (mul_le_of_le_one_left (abs_nonneg _) mass)
    rw [sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (largest y)) (nonneg y)
  obtain zero | pos := (sq_nonneg ‖component A f‖).eq_or_lt
  · rw [← zero, zero_mul]
    positivity
  refine le_of_mul_le_mul_right (le_trans ?_ ((ignores_component f A).sq_apply_le x)) pos
  rw [mul_right_comm, ← sq, ← sq_abs (component A f x)]
  gcongr

/-- **Low degrees.** Little entropy can be missing from few words. -/
theorem sq_norm_low_degrees {s : ℕ} (nonneg : ∀ x, 0 ≤ f x) (mass : ∑ x, f x ≤ 1) (low : ∀ A, P A → #A ≤ s) :
    ‖components P f‖ ^ 2 * Fintype.card (Tuple Pos b t) ≤ 2 ^ (Fintype.card Pos + b * s * t) := by
  classical
  rw [← (isProjection_components P).inner_self, components_eq_sum, inner_sum, sum_mul, pow_add]
  refine (sum_le_card_nsmul _ _ (2 ^ (b * s * t)) fun A hA => ?_).trans ?_
  · grw [(isProjection_component A).inner_self, sq_norm_component_le A nonneg mass, low A (mem_filter.1 hA).2]
    exact one_le_two
  · rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast (card_le_univ _).trans_eq Fintype.card_finset

end OptimalRounds.Sparse
