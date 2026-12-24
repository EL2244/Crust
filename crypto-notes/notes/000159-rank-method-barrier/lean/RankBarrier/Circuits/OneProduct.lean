import RankBarrier.Statements
import RankBarrier.Circuits.Tuples
import RankBarrier.Tools.RankRatio

/-!
# One product comes within a factor `2n + 6` of the maximal rank (Proposition 6.2)

Let `Ψ` have rank at most `r` on products. We delete rows and columns in four rounds, until nothing of `Ψ` is left.

1. `Ψ(PQ)` splits as `A(P) B(Q) + C(Q) D(P)`.
2. The factors can exchange a variable `x i` without affecting either term.
3. They can also exchange their auxiliary variables, and so, one variable at a time, change places altogether.
4. Now each term is written in two orders, and can be removed.

The argument is carried out for tuples of forms. Single forms are the case of no auxiliary variables.
-/

noncomputable section

namespace RankBarrier

open MvPolynomial
open AddMonoidAlgebra (single single_mul_single)

/-- The space `Y_k ⊗ S_e` of tuples of forms of degree `e` in `n` variables. -/
abbrev formTuples (F : Type) [Field F] (n m k e : ℕ) : Submodule F (Tuple m (MvPolynomial (Fin n) F)) :=
  tuples m k (homogeneousSubmodule (Fin n) F e)

namespace OneProduct

variable {F : Type} [Field F] {n m k l l' e p q r : ℕ}

local notation "𝕄" => Matrix (Fin p) (Fin q) F
local notation "𝕋" => Tuple m (MvPolynomial (Fin n) F)
local notation "E" => formTuples F n m k

/-! ## Multiplying a tuple by a monomial in `x` -/

/-- Multiplication by the monomial `x^γ`. -/
def times (γ : Fin n →₀ ℕ) : 𝕋 →ₗ[F] 𝕋 := LinearMap.mulLeft F (single 0 (monomial γ 1))

/-- Multiplication by the variable `x_i`. -/
abbrev x (i : Fin n) : 𝕋 →ₗ[F] 𝕋 := times (.single i 1)

theorem times_single (γ α : Fin n →₀ ℕ) (μ : Fin m →₀ ℕ) :
    times γ (single μ (monomial α (1 : F))) = single μ (monomial (γ + α) 1) := by
  rw [times, LinearMap.mulLeft_apply, single_mul_single, zero_add, monomial_mul_monomial, mul_one]

theorem times_mul (γ : Fin n →₀ ℕ) (P Q : 𝕋) : times γ P * Q = times γ (P * Q) := mul_assoc _ P Q

theorem mul_times (γ : Fin n →₀ ℕ) (P Q : 𝕋) : P * times γ Q = times γ (P * Q) := mul_left_comm P _ Q

theorem times_comm (γ γ' : Fin n →₀ ℕ) (P : 𝕋) : times γ (times γ' P) = times γ' (times γ P) := mul_left_comm _ _ P

theorem x_mem (i : Fin n) (P : 𝕋) (h : P ∈ E e) : x i P ∈ E (e + 1) := by
  rw [← Nat.zero_add k, add_comm e]
  exact mul_mem_tuples (S := homogeneousSubmodule (Fin n) F 1)
    (single_mem_tuples (mem_monomialsOfDegree_zero.2 rfl) (isHomogeneous_X F i)) h fun _ ha _ hb => IsHomogeneous.mul ha hb

/-- The monomials in `x` and `y` span the tuples of forms. -/
theorem ext_monomials (φ ψ : 𝕋 →ₗ[F] 𝕄) (h : ∀ μ ∈ monomialsOfDegree (Fin m) k, ∀ α ∈ monomialsOfDegree (Fin n) e,
    φ (single μ (monomial α 1)) = ψ (single μ (monomial α 1))) {P : 𝕋} (hP : P ∈ E e) : φ P = ψ P :=
  tuples_ext (s := (monomial · 1) '' monomialsOfDegree (Fin n) e) (by rw [homogeneousSubmodule_eq, restrictSupport_eq_span])
    φ ψ (by rintro μ hμ _ ⟨α, hα, rfl⟩; exact h μ hμ α hα) hP

/-- A linear map that vanishes on all products vanishes everywhere. -/
theorem eq_zero_of_products (φ : 𝕋 →ₗ[F] 𝕄) (h : ∀ P ∈ E l, ∀ Q ∈ E l', φ (P * Q) = 0) {T : 𝕋}
    (hT : T ∈ formTuples F n m (k + k) (l + l')) : φ T = 0 := by
  refine ext_monomials φ 0 (fun _ hy _ hx => ?_) hT
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := exists_factors_of_mem hy
  obtain ⟨α, hα, β, hβ, rfl⟩ := exists_factors_of_mem hx
  have := h _ (single_mem_tuples hμ (monomial_mem hα)) _ (single_mem_tuples hν (monomial_mem hβ))
  rwa [single_mul_single, monomial_mul_monomial, mul_one] at this

/-! ## The deletions -/

variable [Infinite F]

/-- **The factors change places.** Suppose that a part of the splitting is unaffected when the factors exchange a variable
`x_i`. After a compression of cost `2mr`, it has the same value at `(P, x^γ Q)` as at `(Q, x^γ P)`. -/
theorem factors_change_places {Ψ : 𝕋 → 𝕄} (c : ℕ) (M : Splitting r (E (l + 1)) (E (l + c + 1)) fun P Q => Ψ (P * Q)) :
    ∃ Z, IsCompression (2 * m * r) Z ∧ ∀ s,
      (∀ i j, ∀ G ∈ E l, ∀ H ∈ E (l + c), M.part s (x i G) (x j H) = M.part s (x j G) (x i H)) →
      ∀ γ ∈ monomialsOfDegree (Fin n) c, ∀ P ∈ E (l + 1), ∀ Q ∈ E (l + 1),
        Z (M.part s P (times γ Q)) = Z (M.part s Q (times γ P)) := by
  obtain ⟨Z, hZ, auxiliary⟩ := M.exchange_auxiliary
  refine ⟨Z, hZ, fun s exchange γ hγ P hP Q hQ => ?_⟩
  -- Both sides are bilinear, so we may take `P` and `Q` to be monomials.
  refine ext_monomials (Z ∘ₗ (M.part s).flip (times γ Q)) (Z ∘ₗ M.part s Q ∘ₗ times γ) (fun μ hμ α hα => ?_) hP
  refine ext_monomials (Z ∘ₗ M.part s _ ∘ₗ times γ) (Z ∘ₗ (M.part s).flip _) (fun ν hν β hβ => ?_) hQ
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, times_single]
  have hγβ : γ + β ∈ monomialsOfDegree (Fin n) (l + c + 1) := by
    rw [add_comm l c]
    exact add_mem_monomialsOfDegree (k := c) (l := l + 1) hγ hβ
  rw [auxiliary s _ (monomial_mem hα) _ (monomial_mem hγβ) μ hμ ν hν ν hν μ (add_comm _ _)]
  refine congrArg Z <| eq_of_exchange (fun α β => M.part s (single ν (monomial α 1)) (single μ (monomial β 1)))
    (fun i j α β hα hβ => ?_) hα hγβ hβ (by abel)
  simp only [← times_single]
  exact exchange i j _ (single_mem_tuples hν (monomial_mem (single_add_mem_monomialsOfDegree.1 hα)))
    _ (single_mem_tuples hμ (monomial_mem (single_add_mem_monomialsOfDegree.1 hβ)))

/-- Lemma 3.3 with one product on each side. -/
theorem two_orders_one {V : Type} [AddCommGroup V] [Module F V] {𝒰 𝒱 : Submodule F V} {φ ψ : V →ₗ[F] V →ₗ[F] 𝕄}
    (hφ : IsProduct r φ) (hψ : IsProduct r ψ) (eq : ∀ P ∈ 𝒰, ∀ Q ∈ 𝒱, φ P Q = ψ Q P) :
    ∃ Z, IsCompression (2 * r) Z ∧ ∀ P ∈ 𝒰, ∀ Q ∈ 𝒱, Z (φ P Q) = 0 :=
  let ⟨Z, hZ, kills⟩ := two_orders_single (ι := Unit) 𝒰 (fun _ => hφ) fun _ => hψ
  ⟨Z, hZ, fun P hP Q hQ => kills () () Q Q (fun P hP => eq P hP Q hQ) P hP⟩

/-- **Even degree.** Each of the two parts becomes symmetric, so each is written in two orders. -/
theorem vanishes_even {Ψ : 𝕋 → 𝕄} (M : Splitting r (E (l + 1)) (E (l + 1)) fun P Q => Ψ (P * Q)) :
    ∃ Z, IsCompression ((2 * n + 2 * m + 4) * r) Z ∧ ∀ P ∈ E (l + 1), ∀ Q ∈ E (l + 1), Z (Ψ (P * Q)) = 0 := by
  obtain ⟨Z₁, h₁, exchange⟩ := M.exchange (E l) x x_mem
  obtain ⟨Z₂, h₂, change⟩ := factors_change_places (Ψ := fun T => Z₁ (Ψ T)) 0 (M.compress h₁)
  let M' := (M.compress h₁).compress h₂
  have symm (s) (P) (hP : P ∈ E (l + 1)) (Q) (hQ : Q ∈ E (l + 1)) : M'.part s P Q = M'.part s Q P := by
    have := change s (fun i j G hG H hH => exchange i j _ (x_mem j H hH) _ (x_mem i H hH)
      (fun G _ => by rw [times_mul, mul_times, times_mul, mul_times, times_comm]) s G hG)
      0 (mem_monomialsOfDegree_zero.2 rfl) P hP Q hQ
    rwa [show times 0 P = P from one_mul P, show times 0 Q = Q from one_mul Q] at this
  obtain ⟨Z₃, h₃, plus⟩ := two_orders_one M'.plus M'.plus (symm true)
  obtain ⟨Z₄, h₄, minus⟩ := two_orders_one M'.minus M'.minus fun Q hQ P hP => symm false P hP Q hQ
  obtain ⟨Z, h, both⟩ := h₃.exists_both h₄
  refine ⟨_, ((h₁.andThen h₂).andThen h).mono (by rw [Fintype.card_fin]; grind), fun P hP Q hQ => ?_⟩
  refine (congrArg Z (M'.eq P hP Q hQ)).trans ?_
  rw [Z.map_add, both _ 0 (.inl ((plus P hP Q hQ).trans Z₃.map_zero.symm)),
    both (M'.part false P Q) 0 (.inr ((minus Q hQ P hP).trans Z₄.map_zero.symm)), Z.map_zero, add_zero]

/-- **Odd degree.** Moving the extra variable to the other factor turns one part into the other. So the two parts become
equal, and this common value is written in two orders. -/
theorem vanishes_odd {Ψ : 𝕋 → 𝕄} (M : Splitting r (E (l + 1)) (E (l + 1 + 1)) fun P Q => Ψ (P * Q)) :
    ∃ Z, IsCompression ((2 * n + 2 * m + 4) * r) Z ∧ ∀ P ∈ E (l + 1), ∀ Q ∈ E (l + 1 + 1), Z (Ψ (P * Q)) = 0 := by
  obtain ⟨Z₁, h₁, move⟩ := M.move M.flip x x_mem
  -- Equation (6.1).
  have turn (i) (G) (hG : G ∈ E (l + 1)) (H) (hH : H ∈ E (l + 1)) :
      Z₁ (M.part true G (x i H)) = Z₁ (M.part false H (x i G)) :=
    move i _ (x_mem i H hH) H hH (fun G _ => by rw [mul_times, mul_times, mul_comm G]) true G hG
  obtain ⟨Z₂, h₂, change⟩ := factors_change_places (Ψ := fun T => Z₁ (Ψ T)) 1 (M.compress h₁)
  have change := change true fun i j G hG H hH => by
    rw [Splitting.compress_part, Splitting.compress_part, turn j _ (x_mem i G hG) H hH, turn i _ (x_mem j G hG) H hH,
      times_comm]
  let M' := (M.compress h₁).compress h₂
  have equal (P) (hP : P ∈ E (l + 1)) (Q) (hQ : Q ∈ E (l + 1 + 1)) : M'.part true P Q = M'.part false P Q := by
    refine ext_monomials _ _ (fun μ hμ _ h => ?_) hQ
    obtain ⟨i, α, hα, rfl⟩ := exists_variable_of_mem h
    have hG := single_mem_tuples hμ (monomial_mem (F := F) hα)
    have hi : .single i 1 ∈ monomialsOfDegree (Fin n) 1 := by simp [mem_monomialsOfDegree, Finsupp.single_apply]
    rw [← times_single]
    exact (change _ hi P hP _ hG).trans (congrArg Z₂ (turn i _ hG P hP))
  obtain ⟨Z, h, zero⟩ := two_orders_one M'.plus M'.minus equal
  refine ⟨_, ((h₁.andThen h₂).andThen h).mono (by rw [Fintype.card_fin]; grind), fun P hP Q hQ => ?_⟩
  refine (congrArg Z (M'.eq P hP Q hQ)).trans ?_
  rw [← equal P hP Q hQ, Z.map_add, zero P hP Q hQ, add_zero]

/-- Proposition 6.2, with the two degrees given. -/
theorem rankRatio (hl : 1 ≤ l) (balanced : l' = l ∨ l' = l + 1) :
    RankRatioLE F (Set.image2 (· * ·) (E l : Set 𝕋) (E l')) (formTuples F n m (k + k) (l + l'))
      (2 * n + 2 * m + 6 : ℕ) := by
  refine .of_compression ⟨_, 0, Submodule.zero_mem _, 0, Submodule.zero_mem _, rfl⟩ fun p q r Ψ low => ?_
  obtain ⟨Z₁, h₁, ⟨M⟩⟩ := exists_splitting (E l) (E l') ((LinearMap.mul F 𝕋).compr₂ Ψ)
    fun P hP Q hQ => low _ ⟨P, hP, Q, hQ, rfl⟩
  obtain ⟨Z₂, h₂, zero⟩ : ∃ Z, IsCompression ((2 * n + 2 * m + 4) * r) Z ∧
      ∀ P ∈ E l, ∀ Q ∈ E l', Z (Z₁ (Ψ (P * Q))) = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
    rcases balanced with rfl | rfl
    exacts [vanishes_even (Ψ := fun T => Z₁ (Ψ T)) M, vanishes_odd (Ψ := fun T => Z₁ (Ψ T)) M]
  exact ⟨_, (h₁.andThen h₂).mono (by grind), fun T hT => eq_zero_of_products (Z₂ ∘ₗ Z₁ ∘ₗ Ψ) zero hT⟩

end OneProduct

variable (F : Type) [Field F] [Infinite F] (n : ℕ) {e : ℕ}

/-- **Proposition 6.2.** The products of two tuples of half the degree have rank ratio at most `2n + 2m + 6`. -/
theorem rankRatio_tuple_products (m k : ℕ) (he : 2 ≤ e) :
    RankRatioLE F (V := Tuple m (MvPolynomial (Fin n) F))
      (Set.image2 (· * ·) (formTuples F n m k (e / 2)) (formTuples F n m k (e - e / 2)))
      (formTuples F n m (k + k) e) (2 * n + 2 * m + 6 : ℕ) := by
  have := OneProduct.rankRatio (F := F) (n := n) (m := m) (k := k) (l := e / 2) (l' := e - e / 2) (by omega) (by omega)
  rwa [show e / 2 + (e - e / 2) = e by omega] at this

/-- **Proposition 6.2 with `m = 0`.** The products of two forms of half the degree have rank ratio at most `2n + 6`. -/
theorem rankRatio_form_products (he : 2 ≤ e) :
    RankRatioLE F (Set.image2 (· * ·) (forms n (e / 2) F) (forms n (e - e / 2) F)) (forms n e F) (2 * n + 6) := by
  refine ((rankRatio_tuple_products F n 0 0 he).image (Tuple.entry F 0)).mono ?_ (fun f hf => ?_) (by simp)
  · rintro _ ⟨_, ⟨P, hP, Q, hQ, rfl⟩, rfl⟩
    exact ⟨_, coeff_mem_of_mem_tuples hP 0, _, coeff_mem_of_mem_tuples hQ 0, (constantCoeff.map_mul P Q).symm⟩
  · exact ⟨single 0 f, single_mem_tuples (mem_monomialsOfDegree_zero.2 rfl) hf, Finsupp.single_eq_same⟩

theorem one_product : Statements.OneProduct := by
  intro F _ _ n d rows cols hd Ψ target h
  obtain ⟨_, ⟨g, hg, h, hh, rfl⟩, le⟩ := rankRatio_form_products F n hd _ _ Ψ target h
  exact ⟨g, hg, h, hh, by exact_mod_cast le⟩

end RankBarrier
