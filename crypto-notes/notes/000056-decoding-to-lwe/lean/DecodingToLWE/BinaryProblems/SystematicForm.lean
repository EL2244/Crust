import DecodingToLWE.Preliminaries.Probability.InvertibleMatrices
import DecodingToLWE.Preliminaries.Programs.Elimination
import DecodingToLWE.Tools.RandomSums

/-! # Systematic form (Lemma 8.1, Step 2)

With probability at least 1/4, half of a parity-check matrix is invertible and can be turned into the identity. The syndrome is
then `A X + e`, where the error vector is `(X, e)`. These are `n` LPN samples with the sparse secret `X`. We also count the `n`
trivial equations `X i = 0` as samples, since most of them are true. So there are `2 n` samples, with the errors `(X, e)`. -/

noncomputable section
namespace DecodingToLWE.Decoding
open Classical Matrix Sum
local prefix:max "#" => Fintype.card
local notation "F₂" => ZMod 2
variable {X Y n m : Type} [Layout X] [Layout Y] [Fintype n] [DecidableEq n] [Fintype m] {B : Prims} [Arith B (ZMod 2)] {c d : ℕ}

/-! ## Reductions that need an invertible matrix -/

/-- A reduction that works only when a uniform square matrix `T x` is invertible loses a factor 4. It rejects otherwise. -/
theorem when_invertible {μ ν : Law X} {μ' ν' : Law Y} (T : X → Matrix n n F₂) (g : X → Matrix n n F₂ → Y) (hT : Fn B T c)
    (hg : Fn B (fun p : X × _ => g p.1 p.2) d)
    (real : ∀ F, (μ.ex fun x => if IsUnit (T x).det then F (g x (T x)⁻¹) else 0) = prInvertible F₂ n * μ'.ex F)
    (random : ∀ F, (ν.ex fun x => if IsUnit (T x).det then F (g x (T x)⁻¹) else 0) = prInvertible F₂ n * ν'.ex F) :
    Reduces B (Decision.mk μ ν).adv (Decision.mk μ' ν').adv 1 (c + d + 73 * (#n + 1) ^ 3) fun ε => 4 * ε := by
  refine .one (W := fun D x => do
    let v ← pure (invert (T x))
    let accepted ← D (g x v.2)
    pure (if v.1 = true then accepted else false)) (fun B' _ Ω _ run t attack => ?_) fun D ε advantage => ?_
  · wire [attack, hT, hg, invert_prog (B := B) (n := n)]; cost
  · rw [Decision.adv_eq] at advantage ⊢
    rw [show acc _ = fun x => if IsUnit (T x).det then acc D (g x (T x)⁻¹) else 0 from funext fun x => by
      by_cases unit : (T x).det = 1 <;> simp [acc, invert, unit]] at advantage
    rw [real, random, ← mul_sub, abs_mul, abs_of_pos prInvertible_pos] at advantage
    dsimp only
    linarith [mul_le_mul_of_nonneg_right (quarter_le_prInvertible (R := F₂) (n := n))
      (abs_nonneg (μ'.ex (acc D) - ν'.ex (acc D)))]

theorem ex_if {α : Type} (μ : Law α) (P : Prop) [Decidable P] (F : α → ℝ) :
    (μ.ex fun x => if P then F x else 0) = if P then μ.ex F else 0 := by split <;> simp

/-- If one half `A` of a uniform matrix is invertible, then the other half is `C * A` for a uniform `C`. -/
theorem ex_halves {H : Matrix n n F₂ → Matrix n n F₂ → ℝ} (G : Matrix n n F₂ → ℝ) (h : ∀ A C, IsUnit A.det → H A (C * A) = G C) :
    ((unif _).ex fun A => (unif _).ex fun C => if IsUnit A.det then H A C else 0) = prInvertible F₂ n * (unif _).ex G := by
  refine Eq.trans (ex_congr fun A => (ex_if _ _ _).trans ?_)
    ((Law.ex_ite _ (fun A : Matrix n n F₂ => IsUnit A.det) ((unif _).ex G) 0).trans (by rw [mul_zero, add_zero]; rfl))
  split_ifs with unit
  · rw [← ex_unif_mul_unit unit]; exact ex_congr fun C => h A C unit
  · rfl

omit [DecidableEq n] in
theorem sum_halves (f : n ⊕ n → F₂) (A C : Matrix n n F₂) :
    (fun k => ∑ i, f i * (Sum.elim A C : n ⊕ n → n → F₂) i k) = (f ∘ inl) ᵥ* A + (f ∘ inr) ᵥ* C :=
  funext fun _ => Fintype.sum_sum_type _

/-! ## The given samples -/

variable (ζ φ : Law (n ⊕ n → ZMod 2)) (β : Law (ZMod 2))

/-- The pair `(A, A X + e)`, for an error vector `(X, e)` from `ζ`. -/
def systematic : Law (Samples F₂ n n) := do
  let A ← unif (Matrix n n F₂)
  let z ← ζ
  pure (A, A *ᵥ (z ∘ inl) + z ∘ inr)

theorem systematic_uniform : systematic (unif (n ⊕ n → F₂)) = unif _ := ext_ex fun F => by
  simp only [systematic, ex_bind, ex_pure, ex_unif_pair, ex_unif_elim]
  exact ex_congr fun A => (ex_congr fun x => ex_add_unif _ fun y => F (A, y)).trans (ex_const _ _)

/-- **A pseudorandom syndrome stays pseudorandom in systematic form.** -/
theorem systematic_of_subsetSum (D : Law (n ⊕ n → ℤ)) :
    Reduces B (knapsack (n → F₂) D).adv (Decision.mk (systematic (modulo 2 D)) (unif _)).adv 1 (85 * (#n + 1) ^ 3)
      fun ε => 4 * ε := by
  have transposed : ∀ G : Matrix n n F₂ → ℝ, ((unif (Matrix n n F₂)).ex fun A => G Aᵀ) = (unif _).ex G :=
    ex_unif_bijective (transpose_involutive n F₂).bijective
  refine (when_invertible (c := #n) (d := 8 * (#n + 1) ^ 3) (fun x => of (x.1 ∘ inr))
    (fun x V => ((of (x.1 ∘ inl) * V)ᵀ, x.2 ᵥ* V)) (by wire; cost) (by wire; cost)
    (fun F => ?real) fun F => ?uniform).cost (by cost)
  case real =>
    simp only [systematic, modulo, ex_bind, ex_map, ex_pure, ex_unif_elim, ex_if D]
    rw [ex_comm, ← transposed fun C => D.ex _]
    refine ex_halves _ fun A C unit => ex_congr fun e => congrArg F (Prod.ext ?_ ?_)
    · exact congrArg transpose (mul_nonsing_inv_cancel_right A C unit)
    · refine (congrArg (· ᵥ* A⁻¹) ((funext (sum_smul_apply e _)).trans (sum_halves _ (C * A) A))).trans ?_
      simp only [add_vecMul, vecMul_vecMul, mul_nonsing_inv_cancel_right A C unit, mul_nonsing_inv A unit, vecMul_one,
        mulVec_transpose]
  case uniform =>
    simp only [ex_unif_pair, ex_unif_elim, ex_if (unif (n → F₂))]
    rw [ex_comm, ← transposed fun C => (unif (n → F₂)).ex _]
    refine ex_halves _ fun A C unit => ?_
    rw [← ex_unif_onto (· ᵥ* A⁻¹) (fun _ _ => add_vecMul ..)
      (fun y => ⟨y ᵥ* A, by simp only [vecMul_vecMul, mul_nonsing_inv A unit, vecMul_one]⟩) fun y => F (Cᵀ, y)]
    exact ex_congr fun y => congrArg F (Prod.ext (congrArg transpose (mul_nonsing_inv_cancel_right A C unit)) rfl)

/-! ## New samples -/

variable (m) in
/-- New samples, each a combination of the trivial equations and the given ones with coefficients from `φ`. -/
def moreSamples (x : Samples F₂ n n) : Law (Samples F₂ m n) := do
  let f ← iid φ m
  pure (of fun j => f j ∘ inl + (f j ∘ inr) ᵥ* x.1, fun j => (f j ∘ inr) ⬝ᵥ x.2)

theorem moreSamples_prog : Prog B (moreSamples m φ) (10 * #m * (#n + 1) ^ 2) := by unfold moreSamples; wire; cost

/-- **If sums of equations look like new equations,** then in systematic form they look like LPN samples with the secret `X`. -/
theorem moreSamples_of_manySums :
    Reduces B (manySums n m ζ φ β).adv
      (Decision.mk (systematic ζ >>= moreSamples m φ) (noisyEquations (unif _) ((· ∘ inl) <$> ζ) (iid β m)).real).adv 1
      (90 * (#m + 1) * (#n + 1) ^ 3) fun ε => 4 * ε := by
  refine (when_invertible (c := #n) (d := 10 * (#m + 1) * (#n + 1) ^ 3) (fun x => of (x.1.1 ∘ inl))
    (fun x V => ((of fun j => (x.2 j).1) * V, ((of fun j => (x.2 j).1) * V) *ᵥ (x.1.2 ∘ inl) + fun j => (x.2 j).2))
    (by wire; cost) (by wire; cost) (fun F => ?sums) fun F => ?new).cost (by cost)
  case sums =>
    simp only [systematic, moreSamples, joint, oldEquations, ex_bind, ex_pure, ex_combinations, ex_unif_elim, ex_if ζ,
      ex_if (iid φ m)]
    refine ex_halves _ fun A C unit => ex_congr fun z => ex_congr fun f => congrArg F ?_
    have rows : (of fun j k => ∑ i, f j i * (Sum.elim A (C * A) : n ⊕ n → n → F₂) i k) * A⁻¹ =
        of fun j => f j ∘ inl + (f j ∘ inr) ᵥ* C := funext fun j => by
      refine (congrArg (· ᵥ* A⁻¹) (sum_halves (f j) A (C * A))).trans ?_
      simp only [add_vecMul, vecMul_vecMul, mul_nonsing_inv_cancel_right A C unit, mul_nonsing_inv A unit, vecMul_one]; rfl
    refine Prod.ext rows ((congrArg (· *ᵥ (z ∘ inl) + fun j => ∑ i, f j i * z i) rows).trans (funext fun j => ?_))
    show (f j ∘ inl + (f j ∘ inr) ᵥ* C) ⬝ᵥ (z ∘ inl) + ∑ i, f j i * z i = (f j ∘ inr) ⬝ᵥ (C *ᵥ (z ∘ inl) + z ∘ inr)
    rw [Fintype.sum_sum_type, add_dotProduct, dotProduct_add, dotProduct_mulVec]
    exact (by decide : ∀ a b c : F₂, a + b + (a + c) = b + c) _ _ _
  case new =>
    simp only [noisyEquations, joint, oldEquations, ex_bind, ex_map, ex_pure, ex_newEquations, ex_unif_elim, ex_if ζ,
      ex_if (iid β m), ex_if (unif (m → n → F₂))]
    rw [← (unif (Matrix n n F₂)).ex_const ((unif (Matrix m n F₂)).ex _)]
    refine ex_halves _ fun A C unit => (ex_comm _ _ _).trans ?_
    exact ex_unif_mul_unit (isUnit_nonsing_inv_det _ unit) fun G => ζ.ex fun z => (iid β m).ex fun b => F (G, G *ᵥ (z ∘ inl) + b)

end DecodingToLWE.Decoding
