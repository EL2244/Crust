import MinimumBisection.Background.Characters
import MinimumBisection.Parity.Tests

/-!
# Scattering (Sections 3 and 7.4)

The variables form a vector space over F₂, and `κ` is a random tuple of offsets. To scatter an equation, replace each
variable `u` by the sum of the variables `u + z c`, with a new tuple `z` every time. We check the three claims of
Section 3.1: an honest assignment does as well as before, no assignment does noticeably better, and the pairs now mix.
Nothing here depends on where the equations or the offsets come from.
-/

noncomputable section

namespace MinimumBisection

open Finset

variable {n r : ℕ} {U : Type} [AddCommGroup U] (κ : Law (Fin r → U))

/-- Scattering one equation. -/
def Equation.scatter (E : Equation n U) : Law (Equation (n * r) U) :=
  (κ.iid (Fin n)).map fun z => .ofTable (fun i c => E.var i + z i c) E.rhs

/-- Scattering a system. -/
def scatter (S : System U) : System U := S.bind fun E => (E.2.scatter κ).map fun E' => ⟨E.1 * r, E'⟩

variable {κ}

theorem pr_violates_scatter (E : Equation n U) (A : U → ZMod 2) :
    (E.scatter κ).pr (Violates A) = (κ.iid (Fin n)).pr fun z => ∑ i, ∑ c, A (E.var i + z i c) ≠ E.rhs :=
  (κ.iid (Fin n)).pr_congr fun _ => violates_ofTable

/-- **An honest assignment does as well as before,** because each sum equals the variable that it replaced. -/
theorem violated_scatter {A : U → ZMod 2} (honest : ∀ z ∈ κ.support, ∀ u, ∑ c, A (u + z c) = A u) (S : System U) :
    violated (scatter κ S) A = violated S A := by
  refine S.ex_congr fun E => (pr_violates_scatter E.2 A).trans ?_
  refine (Law.pr_congr_support _ (F := fun _ => Violates A E.2) fun z hz => ?_).trans (Law.ex_const ..)
  simp only [honest _ (Law.mem_support_pi.1 hz _), Violates]

variable [Finite U]

/-- **No assignment does noticeably better.** Choose offsets once for each old variable, and set the variable equal to
the sum. On an equation with distinct variables, this does exactly as well on average. -/
theorem exists_violated_le_scatter (S : System U) (A : U → ZMod 2) :
    ∃ A', violated S A' ≤ violated (scatter κ S) A + repeats S := by
  classical
  let gather (z : U → Fin r → U) (u : U) : ZMod 2 := ∑ c, A (u + z u c)
  obtain ⟨z, hz⟩ := (κ.iid U).exists_le_ex fun z => violated S (gather z)
  refine ⟨gather z, hz.trans ?_⟩
  calc _ = S.ex fun E => (κ.iid U).pr fun z => Violates (gather z) E.2 := Law.ex_comm ..
    _ ≤ S.ex fun E => (E.2.scatter κ).pr (Violates A) + if ¬Function.Injective E.2.var then 1 else 0 := by
      refine S.ex_mono fun E => ?_
      by_cases distinct : Function.Injective E.2.var
      · rw [ite_eq_right (not_not.2 distinct), add_zero, pr_violates_scatter]
        exact (congrArg (Law.pr · fun z => ∑ i, ∑ c, A (E.2.var i + z i c) ≠ E.2.rhs)
          (Law.pi_map_comp (fun _ => κ) distinct)).le
      · rw [ite_eq_left distinct]
        exact le_add_of_nonneg_of_le (Law.pr_nonneg ..) (Law.pr_le_one ..)
    _ = _ := by rw [Law.ex_add, ← Law.pr_eq]; rfl

/-! ## The pairs mix -/

variable {T : Law (Equation n U)} {η : ℝ}

theorem UniformVariables.scatter (h : UniformVariables T) : UniformVariables (T.bind (Equation.scatter κ)) := by
  intro j φ
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Equation.scatter, Law.ex_bind, Law.ex_map, Equation.ofTable_var]
  rw [Law.ex_comm, Law.ex_congr _ fun z : Fin n → Fin r → U => (h i fun u => φ (u + z i c)).trans (ex_add_right φ _),
    Law.ex_const]

private theorem abs_ex_mul_le {Ω : Type} {μ : Law Ω} {φ ψ : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hφ : (μ.ex fun ω => φ ω ^ 2) ≤ a ^ 2) (hψ : (μ.ex fun ω => ψ ω ^ 2) ≤ b ^ 2) : |μ.ex fun ω => φ ω * ψ ω| ≤ a * b :=
  abs_le_of_sq_le_sq ((μ.ex_mul_sq_le φ ψ).trans <|
    mul_pow a b 2 ▸ mul_le_mul hφ hψ (μ.ex_nonneg _ fun _ => sq_nonneg _) (sq_nonneg _)) (mul_nonneg ha hb)

variable [Module (ZMod 2) U]

/-- Each offset, and the difference of any two, is a step of bias at most `η`. -/
structure Spreads (κ : Law (Fin r → U)) (η : ℝ) : Prop where
  offset : ∀ c, HasBiasLE (κ.map fun z => z c) η
  difference : ∀ c c', c ≠ c' → HasBiasLE (κ.map fun z => z c' - z c) η

/-- Two variables of a scattered equation are nearly uncorrelated. If they come from the same old variable, they are one
random step apart. If not, each is an independent random step away from a uniform variable. -/
theorem Spreads.correlation_le (spreads : Spreads κ η) (η0 : 0 ≤ η) (η1 : η ≤ 1) (h : UniformVariables T) {σ : U → ℝ}
    (mean : (unif U).ex σ = 0) (variance : ((unif U).ex fun u => σ u ^ 2) ≤ 1) {j j' : Fin (n * r)} (ne : j ≠ j') :
    |(T.bind (Equation.scatter κ)).ex fun E => σ (E.var j) * σ (E.var j')| ≤ η := by
  have shrinks {ν : Law U} (bias : HasBiasLE ν η) : ((unif U).ex fun u => average ν σ u ^ 2) ≤ η ^ 2 :=
    (bias.variance_average_le mean).trans (mul_le_of_le_one_right (sq_nonneg η) variance)
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨i', c'⟩, rfl⟩ := finProdFinEquiv.surjective j'
  simp only [Equation.scatter, Law.ex_bind, Law.ex_map, Equation.ofTable_var]
  rcases eq_or_ne i i' with rfl | apart
  · have same : (T.ex fun E => (κ.iid (Fin n)).ex fun z => σ (E.var i + z i c) * σ (E.var i + z i c')) =
        (unif U).ex fun u => σ u * average (κ.map fun z => z c' - z c) σ u := calc
      _ = T.ex fun E => κ.ex fun z => σ (E.var i + z c) * σ (E.var i + z c') :=
        T.ex_congr fun E => Law.ex_pi_apply (fun _ => κ) i fun z => σ (E.var i + z c) * σ (E.var i + z c')
      _ = κ.ex fun z => (unif U).ex fun u => σ (u + z c) * σ (u + z c') :=
        (h i fun u => κ.ex fun z => σ (u + z c) * σ (u + z c')).trans (Law.ex_comm ..)
      _ = κ.ex fun z => (unif U).ex fun u => σ u * σ (u + (z c' - z c)) :=
        κ.ex_congr fun z => by simpa using ex_add_right (fun u => σ u * σ (u + (z c' - z c))) (z c)
      _ = _ := by rw [Law.ex_comm]; simp only [Law.ex_const_mul]; rfl
    rw [same]
    simpa using abs_ex_mul_le zero_le_one η0 (by simpa using variance) (shrinks (spreads.difference c c' (by grind)))
  · have separate (E : Equation n U) : ((κ.iid (Fin n)).ex fun z => σ (E.var i + z i c) * σ (E.var i' + z i' c')) =
        average (κ.map fun z => z c) σ (E.var i) * average (κ.map fun z => z c') σ (E.var i') := by
      simpa [prod_pair apart, apart.symm, average] using
        Law.ex_pi_prod_finset (fun _ => κ) {i, i'} fun l z => σ (E.var l + z (if l = i then c else c'))
    rw [T.ex_congr separate]
    exact (abs_ex_mul_le η0 η0 ((h i _).trans_le (shrinks (spreads.offset c)))
      ((h i' _).trans_le (shrinks (spreads.offset c')))).trans (mul_le_of_le_one_right η0 η1)

variable [Fintype U]

/-- Under any assignment, two variables of a scattered equation agree about as often as independent ones. -/
theorem Spreads.agreement_le (spreads : Spreads κ η) (η0 : 0 ≤ η) (η1 : η ≤ 1) (h : UniformVariables T) (A : U → ZMod 2)
    {j j' : Fin (n * r)} (ne : j ≠ j') :
    |(T.bind (Equation.scatter κ)).ex fun E => bitSign (A (E.var j) + A (E.var j')) - mean A ^ 2| ≤ η := by
  have μ : ((unif U).ex fun u => bitSign (A u)) = mean A := ex_unif ..
  let σ (u : U) := bitSign (A u) - mean A
  have centered : (unif U).ex σ = 0 := by simp [σ, Law.ex_sub, μ]
  have expand (u v : U) : bitSign (A u + A v) - mean A ^ 2 = σ u * σ v + mean A * (σ u + σ v) := by
    simp only [σ, bitSign_add]
    ring
  simp only [expand]
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_add, h.scatter j σ, h.scatter j' σ, centered, add_zero, mul_zero, add_zero]
  refine spreads.correlation_le η0 η1 h centered ?_ ne
  simpa only [μ] using (unif U).ex_sub_ex_sq_le fun u => (abs_bitSign (A u)).le

/-- **The pairs mix** after scattering, provided that each variable of each test was uniform before. -/
theorem Spreads.pairsMix (spreads : Spreads κ η) (η0 : 0 ≤ η) (η1 : η ≤ 1) {K : Type} {arity : K → ℕ} (choice : Law K)
    {T : ∀ t, Law (Equation (arity t) U)} (h : ∀ t, UniformVariables (T t)) {k : ℕ} (short : ∀ t, arity t * r ≤ k) :
    PairsMix (scatter κ (mixture choice T)) (k ^ 2 / 2 * η) := fun A => by
  refine choice.abs_ex_le_const (φ := fun t => ((T t).bind (Equation.scatter κ)).ex fun E =>
    ∑ p ∈ pairs (arity t * r), (bitSign (A (E.var p.1) + A (E.var p.2)) - mean A ^ 2)) fun t => ?_
  rw [Law.ex_sum]
  calc _ ≤ ∑ _p ∈ pairs (arity t * r), η := (abs_sum_le_sum_abs ..).trans <|
        sum_le_sum fun p hp => spreads.agreement_le η0 η1 (h t) A (mem_filter.1 hp).2.ne
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_pairs_le (short t)) η0

end MinimumBisection
