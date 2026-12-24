import Froberg.Background.Cokernels
/-!
# Semicontinuity (Lemma 5.1)

A quotient can only become smaller under a general deformation, because a minor that is nonzero at one point
has finitely many roots. "For all but finitely many s" is written `∀ᶠ s in cofinite`.
-/
namespace Froberg
open Module Submodule Filter

variable {F M M' : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

/-- Polynomial functions of one scalar with values in a vector space. -/
inductive IsPolynomial : (F → M) → Prop
  | const (a : M) : IsPolynomial fun _ => a
  | add {f g : F → M} : IsPolynomial f → IsPolynomial g → IsPolynomial fun s => f s + g s
  | smul {f : F → M} : IsPolynomial f → IsPolynomial fun s => s • f s

theorem IsPolynomial.congr {f g : F → M} (h : IsPolynomial f) (e : ∀ s, f s = g s) : IsPolynomial g :=
  funext e ▸ h

theorem IsPolynomial.line (a b : M) : IsPolynomial fun s : F => a + s • b := .add (.const a) (.smul (.const b))

theorem IsPolynomial.segment (a b : M) : IsPolynomial fun s : F => (1 - s) • a + s • b :=
  (line a (b - a)).congr fun s => by module

theorem IsPolynomial.map {f : F → M} (h : IsPolynomial f) (θ : M →ₗ[F] M') : IsPolynomial fun s => θ (f s) := by
  induction h with
  | const a => exact .const _
  | add _ _ h h' => exact (h.add h').congr fun _ => (map_add θ _ _).symm
  | smul _ h => exact h.smul.congr fun _ => (map_smul θ _ _).symm

theorem IsPolynomial.app {f : F → M →ₗ[F] M'} {g : F → M} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial fun s => f s (g s) := by
  induction hf with
  | const θ => exact hg.map θ
  | add _ _ h h' => exact h.add h'
  | smul _ h => exact h.smul

theorem IsPolynomial.exists_eval {f : F → F} (h : IsPolynomial f) : ∃ p : Polynomial F, ∀ s, p.eval s = f s := by
  induction h with
  | const a => exact ⟨.C a, by simp⟩
  | add _ _ h h' => exact h.elim fun p hp => h'.elim fun q hq => ⟨p + q, by simp [hp, hq]⟩
  | smul _ h => exact h.elim fun p hp => ⟨.X * p, by simp [hp]⟩

/-- In a polynomial family of maps, if one is injective then all but finitely many are. -/
theorem eventually_injective [FiniteDimensional F M] (Φ : F → M →ₗ[F] M')
    (hΦ : ∀ v, IsPolynomial fun s => Φ s v) {s₀ : F} (h₀ : Function.Injective (Φ s₀)) :
    ∀ᶠ s in cofinite, Function.Injective (Φ s) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h₀)
  let b := finBasis F M
  -- The determinant of L ∘ Φ(s) is a polynomial in s, with the value 1 at s₀.
  choose P hP using fun i j => ((hΦ (b j)).map (b.coord i ∘ₗ L)).exists_eval
  have minor (s : F) : (Matrix.of P).det.eval s = (L ∘ₗ Φ s).det := by
    rw [← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [hP, LinearMap.toMatrix_apply]
  have nonzero : (Matrix.of P).det ≠ 0 := fun h => by simpa [h, hL] using minor s₀
  filter_upwards [(Polynomial.finite_setOfPred_isRoot nonzero).compl_mem_cofinite] with s hs
  exact .of_comp (f := L) ((L ∘ₗ Φ s).equivOfDetNeZero (minor s ▸ hs)).injective

/-- Vectors that depend polynomially on `s` have their largest span at a general point. -/
theorem eventually_finrank_span_le {κ : Type*} (w : F → κ → M) (hw : ∀ c, IsPolynomial fun s => w s c)
    (finite : ∀ s, FiniteDimensional F (span F (Set.range (w s)))) (s₀ : F) :
    ∀ᶠ s in cofinite, finrank F (span F (Set.range (w s₀))) ≤ finrank F (span F (Set.range (w s))) := by
  -- Express the elements of the span at s₀ linearly through the vectors, and let these move.
  obtain ⟨L, hL⟩ := (Finsupp.linearCombination F (w s₀)).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  have (s : F) : FiniteDimensional F (LinearMap.range (Finsupp.linearCombination F (w s))) := by
    rw [Finsupp.range_linearCombination]
    exact finite s
  have moves (a : κ →₀ F) : IsPolynomial fun s => Finsupp.linearCombination F (w s) a := by
    induction a using Finsupp.induction_linear with
    | zero => simpa using .const 0
    | add _ _ h h' => simpa using h.add h'
    | single c t => exact ((hw c).map (LinearMap.lsmul F M t)).congr fun _ => by simp
  have start (v) : Finsupp.linearCombination F (w s₀) (L v) = v := congrArg Subtype.val (LinearMap.congr_fun hL v)
  filter_upwards [eventually_injective (fun s => Finsupp.linearCombination F (w s) ∘ₗ L) (fun v => moves (L v))
    (s₀ := s₀) fun v v' h => Subtype.ext ((start v).symm.trans (h.trans (start v')))] with s hs
  rw [← Finsupp.range_linearCombination, ← Finsupp.range_linearCombination]
  exact LinearMap.finrank_le_finrank_of_injective (f := (Finsupp.linearCombination F (w s)).rangeRestrict ∘ₗ L)
    fun v v' h => hs (congrArg Subtype.val h)

/-- **Lemma 5.1.** In a polynomial family of graded maps, the cokernel in a given degree is no larger at a
general point than at `s₀`. -/
theorem eventually_cokerDim_le {α : Type*} {G : ℕ → Submodule F M} [∀ e, FiniteDimensional F (G e)]
    (A : F → α → End F M) {d : α → ℕ} (raises : ∀ s i, Raises G (A s i) (d i))
    (hA : ∀ i b, IsPolynomial fun s => A s i b) (s₀ : F) (e : ℕ) :
    ∀ᶠ s in cofinite, cokerDim G (A s) d e ≤ cokerDim G (A s₀) d e := by
  let w (s : F) (p : {p : α × M // ∃ c, c + d p.1 = e ∧ p.2 ∈ G c}) : M := A s p.1.1 p.1.2
  have spanned (s : F) : span F (Set.range (w s)) = images G (A s) d e :=
    congrArg _ (Set.ext fun _ => ⟨fun ⟨⟨(i, b), c, he, hb⟩, h⟩ => ⟨i, c, he, b, hb, h⟩,
      fun ⟨i, c, he, b, hb, h⟩ => ⟨⟨(i, b), c, he, hb⟩, h⟩⟩)
  have total (s : F) : cokerDim G (A s) d e + finrank F (span F (Set.range (w s))) = finrank F (G e) := by
    rw [spanned, ← inf_eq_right.2 (images_le_component (raises s))]
    exact dimModulo_add_finrank_inf _ _
  filter_upwards [eventually_finrank_span_le w (fun p => hA _ _)
    (fun s => finiteDimensional_of_le ((spanned s).trans_le (images_le_component (raises s)))) s₀] with s hs
  have := total s
  have := total s₀
  omega

end Froberg
