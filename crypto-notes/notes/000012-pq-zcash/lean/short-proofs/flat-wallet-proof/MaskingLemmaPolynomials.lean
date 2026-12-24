import FlatBackEnd

/-! Zero knowledge: abstract masking lemma, polynomial lemmas for the table cancellation. -/
open Polynomial Finset Module
namespace SampledLists.FlatHiding
open PinProtocolCounts Fold
open UniformProbability (Pr)

/-- two-stage masking: front masks are matched by e, back masks by a translation -/
theorem mask_law {M M' N V : Type} [Fintype M] [Fintype M'] [AddGroup N] [Fintype N] (e : M ≃ M')
    (f : M → N → V) (f' : M' → N → V) (h : ∀ m, ∃ d, ∀ n, f m n = f' (e m) (d + n)) (p : V → Prop) :
    Pr (fun o : M × N => p (f o.1 o.2)) = Pr fun o : M' × N => p (f' o.1 o.2) := by
  choose d hd using h
  rw [← Pr_equiv (e.prodShear fun m => Equiv.addLeft (d m))]
  simp [hd]

variable {F K : Type} [Field F] [Field K] [Algebra F K]
lemma lt_iff {f : F[X]} {n : ℕ} : f ∈ degreeLT F n ↔ ∀ i, n ≤ i → f.coeff i = 0 := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
lemma lt_mono {f : F[X]} {n m : ℕ} (h : f ∈ degreeLT F n) (e : n ≤ m) : f ∈ degreeLT F m := degreeLT_mono e h
lemma lt_nat {f : F[X]} {n : ℕ} (h : f.natDegree < n) : f ∈ degreeLT F n :=
  lt_iff.2 fun _ e => coeff_eq_zero_of_natDegree_lt (by omega)
lemma nat_le {f : F[X]} {n : ℕ} (h : f ∈ degreeLT F n) : f.natDegree ≤ n - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ e => lt_iff.1 h _ (by omega)
lemma lt_mul {f g : F[X]} {a n m : ℕ} (hf : f.natDegree ≤ a) (hg : g ∈ degreeLT F n) (e : a + n ≤ m) :
    f * g ∈ degreeLT F m := by
  by_cases g0 : g = 0
  · simp [g0]
  have := (natDegree_lt_iff_degree_lt g0).2 (mem_degreeLT.1 hg)
  exact lt_nat (natDegree_mul_le.trans_lt (by omega))
lemma lt_div {f g : F[X]} {n m : ℕ} (hf : f ≠ 0) (h : f * g ∈ degreeLT F m) (e : m ≤ f.natDegree + n) :
    g ∈ degreeLT F n := by
  by_cases g0 : g = 0
  · simp [g0]
  have := (natDegree_lt_iff_degree_lt (mul_ne_zero hf g0)).2 (mem_degreeLT.1 h)
  rw [natDegree_mul hf g0] at this
  exact lt_nat (by omega)
lemma divmod (f : F[X]) {g : F[X]} (hg : g ≠ 0) : ∃ u r, f = g * u + r ∧ r ∈ degreeLT F g.natDegree :=
  ⟨f / g, f % g, (EuclideanDomain.div_add_mod f g).symm, mem_degreeLT.2 (by
    rw [← degree_eq_natDegree hg]; exact EuclideanDomain.mod_lt f hg)⟩
lemma lagr {S : Type} [Fintype S] {x : S → F} (hx : Function.Injective x) (c : S → F) :
    ∃ p ∈ degreeLT F (Fintype.card S), ∀ s, p.eval (x s) = c s := by
  classical
  exact ⟨Lagrange.interpolate univ x c, mem_degreeLT.2 (Lagrange.degree_interpolate_lt _ hx.injOn),
    fun s => Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ s)⟩
lemma lift [FiniteDimensional F K] {ζ : K} (h : Gen F ζ (finrank F K)) (z : K) :
    ∃ a ∈ degreeLT F (finrank F K), aeval ζ a = z := by
  let L : degreeLT F (finrank F K) →ₗ[F] K := (aeval ζ).toLinearMap ∘ₗ Submodule.subtype _
  have := (degreeLTEquiv F (finrank F K)).symm.finiteDimensional
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun a e => Subtype.ext (by_contra
    fun n => (h a n ((natDegree_lt_iff_degree_lt n).2 (mem_degreeLT.1 a.2))).ne_zero e)
  obtain ⟨a, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(degreeLTEquiv F _).finrank_eq]; simp)).1 inj z
  exact ⟨a, a.2, e⟩

/-- τ on coefficients -/
noncomputable def cmp (τ : K →ₗ[F] F) (p : K[X]) : F[X] := p.sum fun n a => monomial n (τ a)
lemma cmp_coeff (τ : K →ₗ[F] F) (p : K[X]) (n) : (cmp τ p).coeff n = τ (p.coeff n) := by
  simp only [cmp, Polynomial.sum, finsetSum_coeff, coeff_monomial, sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h <;> simp_all
lemma cmp_eval (τ : K →ₗ[F] F) (p : K[X]) (x : F) : (cmp τ p).eval x = τ (p.eval (algebraMap F K x)) := by
  rw [eval_eq_sum (p := p)]
  simp only [cmp, Polynomial.sum, eval_finsetSum, eval_monomial, map_sum]
  exact sum_congr rfl fun n _ => by rw [← map_pow, mul_comm (p.coeff n), ← Algebra.smul_def, map_smul]; simp [mul_comm]
lemma cmp_lt (τ : K →ₗ[F] F) {p : K[X]} {n} (h : p ∈ degreeLT K n) : cmp τ p ∈ degreeLT F n :=
  lt_iff.2 fun i e => by rw [cmp_coeff, lt_iff.1 h i e, map_zero]
lemma cmp_sum {A : Type} [Fintype A] (ka : Basis A F K) (p : K[X]) (y : K) :
    ∑ a, ka a * aeval y (cmp (ka.coord a) p) = p.eval y := by
  have : ∑ a, C (ka a) * (cmp (ka.coord a) p).map (algebraMap F K) = p := by
    ext n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, cmp_coeff]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (ka.sum_repr _)
    rw [Algebra.smul_def, mul_comm]; rfl
  conv_rhs => rw [← this]
  simp [eval_finsetSum, eval_map_algebraMap]

lemma bez {A : Type} [Fintype A] {G u : A → F[X]} {a0 : A} (h0 : G a0 ≠ 0)
    (hd : ∀ a, (G a).natDegree ≤ (G a0).natDegree) (hu : ∑ a, G a * u a = 1) {kp : ℕ}
    (hk : (G a0).natDegree ≤ kp) {w : F[X]} (hw : w ∈ degreeLT F ((G a0).natDegree + kp)) :
    ∃ g : A → F[X], (∀ a, g a ∈ degreeLT F kp) ∧ ∑ a, G a * g a = w := by
  classical
  choose s r e d using fun a => divmod (u a * w) h0
  have k : G a0 * ∑ a, G a * s a = w - ∑ a, G a * r a := by
    rw [eq_sub_iff_add_eq, mul_sum, ← sum_add_distrib, ← one_mul w, ← hu, sum_mul]
    exact sum_congr rfl fun a _ => by rw [mul_assoc, e a]; ring
  have m : ∑ a, G a * s a ∈ degreeLT F kp := lt_div h0 (k ▸ sub_mem hw
    (Submodule.sum_mem _ fun a _ => lt_mul (hd a) (d a) (by omega))) le_rfl
  refine ⟨r + Pi.single a0 (∑ a, G a * s a), fun a => ?_, ?_⟩
  · rw [Pi.add_apply, Pi.single_apply]
    exact add_mem (lt_mono (d a) hk) (by split_ifs; exacts [m, zero_mem _])
  · simp [mul_add, sum_add_distrib, Pi.single_apply, k]
end SampledLists.FlatHiding
#print axioms SampledLists.FlatHiding.mask_law
#print axioms SampledLists.FlatHiding.bez
