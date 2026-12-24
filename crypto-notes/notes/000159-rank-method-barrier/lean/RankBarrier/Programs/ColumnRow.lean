import RankBarrier.Background.Monomials
import RankBarrier.Tools.RankRatio
import RankBarrier.Tools.TwoOrders

/-!
# One column times one row (Proposition 4.2)

Let `Ψ` have rank at most `r` on the products of a column of `s` forms with a row of `s` forms. A compression of cost
`(2n + 6)r` lets the two factors change places, in each part of a splitting separately. Then each part is written in two
orders, and a further compression of cost `4sr` removes all of `Ψ`.
-/

noncomputable section

namespace RankBarrier

open MvPolynomial

variable {F : Type} [Field F] {n s p q r l l' : ℕ}

local notation "𝕄" => Matrix (Fin p) (Fin q) F
local notation "𝕊" => MvPolynomial (Fin n) F

variable (F n s) in
/-- The columns, or rows, of `s` forms of degree `e`. -/
def vectors (e : ℕ) : Submodule F (Fin s → 𝕊) := .pi .univ fun _ => homogeneousSubmodule (Fin n) F e

variable (F n s) in
/-- The space `T_e` of `s × s` arrays of forms of degree `e`. -/
def arrays (e : ℕ) : Set (Matrix (Fin s) (Fin s) 𝕊) := (forms n e F).matrix

/-- A column times a row. -/
def outer : (Fin s → 𝕊) →ₗ[F] (Fin s → 𝕊) →ₗ[F] Matrix (Fin s) (Fin s) 𝕊 := vecMulVecBilin F F

theorem outer_apply (P Q : Fin s → 𝕊) (i j : Fin s) : outer P Q i j = P i * Q j := rfl

/-- The vector with a given form in the position `y`, and zero elsewhere. -/
private def place (y : Fin s) : 𝕊 →ₗ[F] Fin s → 𝕊 := LinearMap.single F (fun _ => 𝕊) y

/-- Multiplication of a vector by a variable. -/
private def timesX (i : Fin n) : (Fin s → 𝕊) →ₗ[F] Fin s → 𝕊 := (LinearMap.mulLeft F (X i : 𝕊)).compLeft (Fin s)

private theorem place_apply (y y' : Fin s) (g : 𝕊) : place y g y' = if y' = y then g else 0 := Pi.single_apply y g y'

private theorem timesX_apply (i : Fin n) (P : Fin s → 𝕊) (y : Fin s) : timesX i P y = X i * P y := rfl

private theorem place_mem {g : 𝕊} (hg : IsHomogeneous g l) (y : Fin s) : place y g ∈ vectors F n s l := fun y' _ => by
  rw [place_apply]
  split
  exacts [hg, isHomogeneous_zero _ _ l]

private theorem timesX_mem (i : Fin n) (P) (hP : P ∈ vectors F n s l) : timesX i P ∈ vectors F n s (l + 1) :=
  fun y hy => add_comm 1 l ▸ (isHomogeneous_X F i).mul (hP y hy)

/-- A monomial, in the position `y` of a vector. -/
private abbrev unit (y : Fin s) (μ : Fin n →₀ ℕ) : Fin s → 𝕊 := place y (monomial μ 1)

private theorem unit_mem {μ : Fin n →₀ ℕ} (hμ : μ ∈ monomialsOfDegree (Fin n) l) (y : Fin s) :
    unit y μ ∈ vectors F n s l :=
  place_mem (monomial_mem hμ) y

private theorem unit_single_add (y : Fin s) (i : Fin n) (μ : Fin n →₀ ℕ) :
    unit y (.single i 1 + μ) = timesX i (unit (F := F) y μ) :=
  _root_.funext fun y' => by simp only [timesX_apply, unit, place_apply, X, mul_ite, monomial_mul_monomial, mul_one, mul_zero]

/-- The map `Ψ` has splittings in the degrees `(l, l')` and `(l', l)` whose parts agree when two monomials change places. -/
private def ChangesPlaces (r l l' : ℕ) (Ψ : Matrix (Fin s) (Fin s) 𝕊 →ₗ[F] 𝕄) : Prop :=
  ∃ (S : Splitting r (vectors F n s l) (vectors F n s l') fun P Q => Ψ (outer P Q))
    (S' : Splitting r (vectors F n s l') (vectors F n s l) fun P Q => Ψ (outer P Q)),
    ∀ b y z, ∀ μ ∈ monomialsOfDegree (Fin n) l, ∀ ν ∈ monomialsOfDegree (Fin n) l',
      S.part b (unit y μ) (unit z ν) = S'.part b (unit y ν) (unit z μ)

/-- A linear identity holds for all forms if it holds for monomials. -/
private theorem eq_on_forms (φ ψ : 𝕊 →ₗ[F] 𝕄) (h : ∀ μ ∈ monomialsOfDegree (Fin n) l, φ (monomial μ 1) = ψ (monomial μ 1)) :
    ∀ g ∈ homogeneousSubmodule (Fin n) F l, φ g = ψ g := fun g hg => by
  rw [homogeneousSubmodule_eq, restrictSupport_eq_span] at hg
  exact LinearMap.eqOn_span (by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ) hg

/-- The products of a column with a row, each holding one monomial, span `T_e`. -/
private theorem eq_zero_on_arrays (Ψ : Matrix (Fin s) (Fin s) 𝕊 →ₗ[F] 𝕄)
    (h : ∀ y z, ∀ μ ∈ monomialsOfDegree (Fin n) l, ∀ ν ∈ monomialsOfDegree (Fin n) l', Ψ (outer (unit y μ) (unit z ν)) = 0) :
    ∀ T ∈ arrays F n s (l + l'), Ψ T = 0 := fun T hT => by
  have shift (y z : Fin s) (g h : 𝕊) : outer (place y (g * h)) (place z 1) = outer (place y g) (place z h) :=
    Matrix.ext fun i j => by simp only [outer_apply, place_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  have expand : T = ∑ y, ∑ z, outer (place y (T y z)) (place z 1) :=
    Matrix.ext fun i j => by simp [Matrix.sum_apply, outer_apply, place_apply]
  rw [expand]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ =>
    eq_on_forms (Ψ ∘ₗ outer.flip (place z 1) ∘ₗ place y) 0 (fun _ degree => ?_) _ (hT y z)
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := exists_factors_of_mem degree
  have := h y z μ hμ ν hν
  rwa [← shift, monomial_mul_monomial, mul_one] at this

variable [Infinite F] {Ψ : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F) →ₗ[F] Matrix (Fin p) (Fin q) F}

/-- **Even degree.** After a compression, the two factors can exchange variables, one at a time. -/
private theorem changesPlaces_even
    (low : ∀ P ∈ vectors F n s (l + 1), ∀ Q ∈ vectors F n s (l + 1), (Ψ (outer P Q)).rank ≤ r) :
    ∃ Z, IsCompression ((2 * n + 6) * r) Z ∧ ChangesPlaces r (l + 1) (l + 1) (Z ∘ₗ Ψ) := by
  obtain ⟨Z₁, h₁, ⟨S⟩⟩ := exists_splitting _ _ (outer.compr₂ Ψ) low
  obtain ⟨Z₂, h₂, exchange⟩ := S.exchange (vectors F n s l) timesX timesX_mem
  refine ⟨_, (h₁.andThen h₂).mono (by rw [Fintype.card_fin]; lia), S.compress h₂, S.compress h₂, fun b y z μ hμ ν hν => ?_⟩
  refine eq_of_exchange (fun μ ν => Z₂ (S.part b (unit y μ) (unit z ν))) (fun i j μ ν hμ hν => ?_) hμ hν hν (add_comm μ ν)
  rw [single_add_mem_monomialsOfDegree] at hμ hν
  simp only [unit_single_add]
  refine exchange i j _ (timesX_mem j _ (unit_mem hν z)) _ (timesX_mem i _ (unit_mem hν z)) (fun G _ => ?_) b _
    (unit_mem hμ y)
  exact congrArg (fun T => Z₁ (Ψ T)) (Matrix.ext fun _ _ => by simp only [outer_apply, timesX_apply]; ring)

/-- **Odd degree.** After a compression, a variable can move from the longer factor to the shorter. Two such moves make an
exchange. -/
private theorem changesPlaces_odd (low : ∀ P ∈ vectors F n s l, ∀ Q ∈ vectors F n s (l + 1), (Ψ (outer P Q)).rank ≤ r)
    (low' : ∀ P ∈ vectors F n s (l + 1), ∀ Q ∈ vectors F n s l, (Ψ (outer P Q)).rank ≤ r) :
    ∃ Z, IsCompression ((2 * n + 6) * r) Z ∧ ChangesPlaces r l (l + 1) (Z ∘ₗ Ψ) := by
  obtain ⟨Z₁, h₁, ⟨S₀⟩⟩ := exists_splitting _ _ (outer.compr₂ Ψ) low
  obtain ⟨Z₂, h₂, ⟨S'⟩⟩ := exists_splitting _ _ (outer.compr₂ (Z₁ ∘ₗ Ψ))
    fun P hP Q hQ => (h₁.rank_apply_le _).trans (low' P hP Q hQ)
  have S := S₀.compress h₂
  obtain ⟨Z₃, h₃, moves⟩ := S.move S' timesX timesX_mem
  refine ⟨_, ((h₁.andThen h₂).andThen h₃).mono (by rw [Fintype.card_fin]; lia), S.compress h₃, S'.compress h₃,
    fun b y z μ hμ _ hν => ?_⟩
  let φ (μ ν : Fin n →₀ ℕ) := Z₃ (S.part b (unit y μ) (unit z ν))
  have move (i : Fin n) {μ ν} (hμ : μ ∈ monomialsOfDegree (Fin n) l) (hν : ν ∈ monomialsOfDegree (Fin n) l) :
      φ μ (.single i 1 + ν) = Z₃ (S'.part b (unit y (.single i 1 + μ)) (unit z ν)) := by
    simp only [φ, unit_single_add]
    refine moves i _ (timesX_mem i _ (unit_mem hν z)) _ (unit_mem hν z) (fun G _ => ?_) b _ (unit_mem hμ y)
    exact congrArg (fun T => Z₂ (Z₁ (Ψ T))) (Matrix.ext fun _ _ => by simp only [outer_apply, timesX_apply]; ring)
  obtain ⟨i, ν, hν₀, rfl⟩ := exists_variable_of_mem hν
  refine (eq_of_exchange φ (fun i j μ ν hμ hν => ?_) hμ hν hν₀ (by abel)).trans (move i hν₀ hμ)
  rw [single_add_mem_monomialsOfDegree] at hν
  rw [move j hμ hν, move i (replace_mem_monomialsOfDegree hμ j) hν, add_left_comm]

/-- Once the factors can change places, each part is written in two orders, with `s` positions for the factor `g`. -/
private theorem ChangesPlaces.vanishes (h : ChangesPlaces r l l' Ψ) :
    ∃ Z, IsCompression (4 * s * r) Z ∧ ∀ T ∈ arrays F n s (l + l'), Z (Ψ T) = 0 := by
  obtain ⟨S, S', change⟩ := h
  have change (b y z ν hν) := eq_on_forms ((S.part b).flip (unit z ν) ∘ₗ place y) (S'.part b (unit y ν) ∘ₗ place z)
    fun μ hμ => change b y z μ hμ ν hν
  obtain ⟨Z₁, h₁, plus⟩ := two_orders_single (homogeneousSubmodule (Fin n) F l)
    (fun y => S.plus.compl₁₂ (place y) .id) fun z => S'.plus.compl₁₂ .id (place z)
  obtain ⟨Z₂, h₂, minus⟩ := two_orders_single (homogeneousSubmodule (Fin n) F l)
    (fun z => S'.minus.compl₁₂ (place z) .id) fun y => S.minus.compl₁₂ .id (place y)
  obtain ⟨Z, hZ, both⟩ := h₁.exists_both h₂
  refine ⟨Z, hZ.mono (by rw [Fintype.card_fin]; lia), eq_zero_on_arrays (Z ∘ₗ Ψ) fun y z μ hμ ν hν => ?_⟩
  have hg := monomial_mem (F := F) hμ
  have plus : Z (S.part true (unit y μ) (unit z ν)) = Z 0 :=
    both _ _ (.inl ((plus y z _ _ (change true y z ν hν) _ hg).trans Z₁.map_zero.symm))
  have minus : Z (S.part false (unit y μ) (unit z ν)) = Z 0 := (congrArg Z (change false y z ν hν _ hg)).trans <|
    both _ _ (.inr ((minus z y _ _ (fun g hg => (change false y z ν hν g hg).symm) _ hg).trans Z₂.map_zero.symm))
  rw [LinearMap.comp_apply, S.eq _ (unit_mem hμ y) _ (unit_mem hν z), Z.map_add, plus, minus, Z.map_zero, add_zero]

/-- The products, under `β`, of an element of `X l` and an element of `X l'`, in either order. -/
def inEitherOrder {U V : Type} (β : U → U → V) (X : ℕ → Set U) (l l' : ℕ) : Set V :=
  Set.image2 β (X l) (X l') ∪ Set.image2 β (X l') (X l)

variable (F n s) in
/-- The products of a column with a row, of degrees `l` and `l'` in either order. -/
def columnRows (l l' : ℕ) : Set (Matrix (Fin s) (Fin s) 𝕊) := inEitherOrder (outer · ·) (fun e => ↑(vectors F n s e)) l l'

/-- **Proposition 4.2.** The balanced products of a column with a row have rank ratio at most `2n + 6 + 4s`. -/
theorem rankRatio_column_row (hl : 1 ≤ l) (balanced : l' = l ∨ l' = l + 1) :
    RankRatioLE F (columnRows F n s l l') (arrays F n s (l + l')) (2 * n + 6 + 4 * s : ℕ) := by
  refine .of_compression ⟨_, .inl ⟨0, zero_mem _, 0, zero_mem _, rfl⟩⟩ fun p q r Ψ low => ?_
  obtain ⟨Z₁, h₁, change⟩ : ∃ Z, IsCompression ((2 * n + 6) * r) Z ∧ ChangesPlaces r l l' (Z ∘ₗ Ψ) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
    rcases balanced with rfl | rfl
    · exact changesPlaces_even fun P hP Q hQ => low _ (.inl ⟨P, hP, Q, hQ, rfl⟩)
    · exact changesPlaces_odd (fun P hP Q hQ => low _ (.inl ⟨P, hP, Q, hQ, rfl⟩))
        fun P hP Q hQ => low _ (.inr ⟨P, hP, Q, hQ, rfl⟩)
  obtain ⟨Z₂, h₂, zero⟩ := change.vanishes
  exact ⟨_, (h₁.andThen h₂).mono (by lia), zero⟩

end RankBarrier
