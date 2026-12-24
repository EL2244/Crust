import ReversibleCircuits.Ring.Moves
import Shared.Probability.Fourier.Binary
import Shared.Probability.RandomLinear
import Shared.Algebra.MvPolynomial.SchwartzZippel
/-!
# Neighbours have cosine at most 1/4 (Lemma 2.3)

Take three consecutive blocks `a`, `b`, `c`. The move `Y` adds a function of `a` to `b`, and the move `X` adds a function of `b` to
`c`. After a Fourier transform in the blocks `c` of all the strings, averaging over `X` is a test, which keeps some points and
erases the rest. Every squared cosine is the fraction of an orbit of `Y` that passes, and that fraction is 1 or at most 1/16.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n m t : ℕ}

/-! ## Averaging over `X` is a test -/

/-- The tuple `z`, with the bits `d` added to the block `c` of its strings. -/
def offset {c : Finset (Fin n)} (z : Tuple n t) (d : Fin t × c → ZMod 2) : Tuple n t := fun j => z j + pad fun u => d (j, u)

/-- The Fourier transform of `g` in the block `c` of every string, at the frequencies `w`. The other wires are as in `z`. -/
def blockFourier {c : Finset (Fin n)} (w : Fin t × c → ZMod 2) (g : Tuple n t → ℝ) (z : Tuple n t) : ℝ :=
  Cube.coeffAt (fun d => g (offset z d)) w

theorem exists_blockFourier_ne_zero (c : Finset (Fin n)) {g : Tuple n t → ℝ} (h : g ≠ 0) :
    ∃ (w : Fin t × c → ZMod 2) (z : Tuple n t), blockFourier w g z ≠ 0 := by
  contrapose! h
  funext z
  have inversion := Cube.sum_coeffAt_mul_bitSign (fun d : Fin t × c → ZMod 2 => g (offset z d)) 0
  have : offset z (0 : Fin t × c → ZMod 2) = z := funext fun j => add_eq_left.2 pad.map_zero
  simp only [blockFourier] at h
  simpa [h, this] using inversion.symm

/-- The test (2.2). For each wire of `c`, every term of `X` must sum to zero over the strings whose frequency has a 1 there. -/
def Passes (X : Move n) (w : Fin t × X.target → ZMod 2) (z : Tuple n t) : Prop :=
  ∀ (φ : X.terms) (u : X.target), ∑ j, w (j, u) * φ.1 (z j) = 0

open Classical in
/-- An element of `X` multiplies each Fourier coefficient by a sign, whose mean is 1 if the test is passed and 0 otherwise. -/
theorem blockFourier_average_eq_test (X : Move n) (w : Fin t × X.target → ZMod 2) (g : Tuple n t → ℝ) (z : Tuple n t) :
    blockFourier w (average X.group t *ᵥ g) z = (if Passes X w z then 1 else 0) * blockFourier w g z := by
  let added (A : X.Coeffs) (p : Fin t × X.target) := X.shift A (z p.1) p.2
  let sums (φ : X.terms) (u : X.target) := ∑ j, w (j, u) * φ.1 (z j)
  have translates (A d) : X.perm A • offset z d = offset z (d + added A) := funext fun j => by
    change X.perm A (z j + pad _) = _
    rw [X.perm_apply, X.shift_add_pad X.disjoint, add_assoc, ← map_add]
    rfl
  have exponent (A) : w ⬝ᵥ added A = ∑ φ, sums φ ⬝ᵥ A φ := by
    simp only [dotProduct, added, sums, Move.shift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun φ _ => Fintype.sum_prod_type_right _
  calc blockFourier w (average X.group t *ᵥ g) z
      = (unif X.Coeffs).ex fun A => Cube.coeffAt (fun d => g (offset z (d + added A))) w := by
        simp only [blockFourier, X.average_mulVec, translates, Cube.coeffAt, ← Law.ex_mul_const]
        exact Law.ex_comm ..
    _ = ((unif X.Coeffs).ex fun A => ∏ φ, bitSign (sums φ ⬝ᵥ A φ)) * blockFourier w g z := by
        simp only [Cube.coeffAt_comp_add fun d => g (offset z d), exponent, bitSign_sum, Law.ex_mul_const, blockFourier]
    _ = _ := by
        rw [ex_unif_prod fun φ a => bitSign (sums φ ⬝ᵥ a)]
        simp only [Cube.ex_bitSign_dotProduct, prod_boole, mem_univ, forall_true_left, funext_iff, Passes, sums, Pi.zero_apply]
        congr

/-- A move that does not read `c` just moves the point at which the Fourier transform is taken. -/
theorem blockFourier_average_eq_mean (Y : Move n) {c : Finset (Fin n)} (apart : Disjoint Y.source c) (w : Fin t × c → ZMod 2)
    (g : Tuple n t → ℝ) : blockFourier w (average Y.group t *ᵥ g) = average Y.group t *ᵥ blockFourier w g := funext fun z => by
  have commutes (B) (d : Fin t × c → ZMod 2) : Y.perm B • offset z d = offset (Y.perm B • z) d := funext fun j => by
    change Y.perm B (z j + pad _) = Y.perm B (z j) + pad _
    rw [Y.perm_apply, Y.perm_apply, Y.shift_add_pad apart, add_right_comm]
  simp only [blockFourier, Y.average_mulVec, commutes, Cube.coeffAt, ← Law.ex_mul_const]
  exact Law.ex_comm ..

/-- Every squared cosine between the two moves is the fraction of some orbit of `Y` that passes the test. -/
theorem sq_cosine_eq_fraction {X Y : Move n} (apart : Disjoint Y.source X.target) {p : ℝ} {g : Tuple n t → ℝ} (nonzero : g ≠ 0)
    (fixed : average Y.group t *ᵥ g = g) (eigen : average Y.group t *ᵥ average X.group t *ᵥ g = p • g) :
    ∃ w, ∃ z : Tuple n t, p = (unif Y.Coeffs).pr fun B => Passes X w (Y.perm B • z) := by
  classical
  obtain ⟨w, z, hz⟩ := exists_blockFourier_ne_zero X.target nonzero
  have invariant : Y.group ≤ symmetries (blockFourier w g) :=
    average_eq_self_iff.1 (by rw [← blockFourier_average_eq_mean Y apart, fixed])
  have constant (B) : blockFourier w g (Y.perm B • z) = blockFourier w g z := mem_symmetries.1 (invariant ⟨.ofAdd B, rfl⟩) z
  refine ⟨w, z, mul_right_cancel₀ hz ?_⟩
  calc p * blockFourier w g z = blockFourier w (p • g) z := by
        simp only [blockFourier, Cube.coeffAt, Pi.smul_apply, smul_eq_mul, mul_assoc, Law.ex_const_mul]
    _ = _ := by
        rw [← eigen, blockFourier_average_eq_mean Y apart, Y.average_mulVec]
        simp only [blockFourier_average_eq_test, constant, Law.ex_mul_const, Law.pr_eq]

/-! ## In an orbit of `Y`, all points pass or few do -/

/-- A condition holds for all choices in the move `Y`, or for at most one in 16. -/
def AllOrFew (Y : Move n) (E : Y.Coeffs → Prop) : Prop := (∀ B, E B) ∨ (unif Y.Coeffs).pr E ≤ 1 / 16

variable {Y : Move n}

theorem AllOrFew.const (p : Prop) : AllOrFew Y fun _ => p := by
  by_cases h : p <;> simp [AllOrFew, h]

theorem AllOrFew.forall {ι : Sort*} {E : ι → Y.Coeffs → Prop} (h : ∀ i, AllOrFew Y (E i)) : AllOrFew Y fun B => ∀ i, E i B := by
  refine or_iff_not_imp_right.2 fun many B i => (h i).resolve_right (fun few => many ?_) B
  exact (Law.pr_mono _ fun _ all => all i).trans few

theorem AllOrFew.and {E E' : Y.Coeffs → Prop} (h : AllOrFew Y E) (h' : AllOrFew Y E') : AllOrFew Y fun B => E B ∧ E' B := by
  simpa [Fin.forall_fin_two] using AllOrFew.forall (E := ![E, E']) (Fin.forall_fin_two.2 ⟨h, h'⟩)

/-- The first sum in (2.2) is either the same on the whole orbit, or uniform on at least four bits. -/
theorem allOrFew_sum (wide : 4 ≤ #Y.target) (W : Fin t → ZMod 2) (z : Tuple n t) :
    AllOrFew Y fun B => ∑ j, W j • Y.target.restrict (Y.perm B (z j)) = 0 := by
  let weight (ψ : Y.terms) := ∑ j, W j * ψ.1 (z j)
  have change (B) :
      ∑ j, W j • Y.target.restrict (Y.perm B (z j)) = ∑ ψ, weight ψ • B ψ + ∑ j, W j • Y.target.restrict (z j) := by
    simp only [Y.restrict_perm, Move.shift, smul_add, sum_add_distrib, smul_sum, weight, sum_smul, mul_smul]
    rw [add_comm, sum_comm]
  simp only [change]
  by_cases zero : weight = 0
  · simpa only [zero, Pi.zero_apply, zero_smul] using AllOrFew.const _
  · right
    simp only [add_eq_zero_iff_eq_neg]
    rw [pr_eq_of_unif (law_sum_smul zero), Fintype.card_fun, ZMod.card, Fintype.card_coe]
    exact one_div_le_one_div_of_le (by norm_num) (mod_cast Nat.pow_le_pow_right two_pos wide)

/-- The Schwartz–Zippel lemma, as a probability. -/
theorem pr_root_le {σ F : Type} [Fintype σ] [Field F] [Fintype F] {p : (σ → F) → F} {d : ℕ} (degree : HasDegreeLE p d)
    (nonzero : p ≠ 0) : (unif (σ → F)).pr (p · = 0) ≤ d / Fintype.card F := by
  classical
  have roots := degree.card_eq_mul_card_le (HasDegreeLEIn.const 0) nonzero
  rw [pr_unif, div_le_div_iff₀ (mod_cast Fintype.card_pos) (mod_cast Fintype.card_pos), Fintype.card_fun]
  exact_mod_cast roots

/-- The second sum in (2.2) is a cubic polynomial over `𝔽₆₄` in the coefficients of the move. By the Schwartz–Zippel lemma it
vanishes always, or with probability at most `3/64`. -/
theorem allOrFew_sum_cubes (field : (Y.target → ZMod 2) ≃ₗ[ZMod 2] F64) (W : Fin t → ZMod 2) (z : Tuple n t) :
    AllOrFew Y fun B => ∑ j, W j • field (Y.target.restrict (Y.perm B (z j))) ^ 3 = 0 := by
  let cubic (c : Y.terms → F64) : F64 := ∑ j, W j • (field (Y.target.restrict (z j)) + ∑ ψ : Y.terms, ψ.1 (z j) • c ψ) ^ 3
  have degree : HasDegreeLE cubic 3 := by
    simp only [cubic, Algebra.smul_def]
    exact HasDegreeLEIn.sum fun j _ => .const_mul _ (.pow (d := 1) (.add (.const _) (.sum fun ψ _ => .const_mul _ (.coord ψ))) 3)
  let inField : Y.Coeffs ≃ (Y.terms → F64) := .piCongrRight fun _ => field.toEquiv
  have value (B) : ∑ j, W j • field (Y.target.restrict (Y.perm B (z j))) ^ 3 = cubic (inField B) := by
    simp only [Y.restrict_perm, Move.shift, map_add, map_sum, map_smul]
    rfl
  simp only [value]
  refine (eq_or_ne cubic 0).imp (fun zero B => congrFun zero _) fun nonzero => ?_
  refine ((pr_unif_equiv inField (cubic · = 0)).trans_le (pr_root_le degree nonzero)).trans ?_
  rw [GaloisField.fintype_card 2 6 (by omega)]
  norm_num

namespace WireRing
variable (R : WireRing n m) (i : ZMod m)

/-- The test as the paper writes it. For each wire of `c`, the strings whose frequency has a 1 there are even in number, their
blocks `b` sum to zero, and if `b` is `y₂` then so do the cubes. -/
theorem sum_terms_eq_zero_iff (W : Fin t → ZMod 2) (z : Tuple n t) :
    (∀ φ, R.IsTerm i φ → ∑ j, W j * φ (z j) = 0) ↔
      ∑ j, W j = 0 ∧ ∑ j, W j • (R.block i).restrict (z j) = 0 ∧
        (i = 2 → ∑ j, W j • R.field ((R.block 2).restrict (z j)) ^ 3 = 0) := by
  rw [← R.field.symm.map_eq_zero_iff]
  simp only [map_sum, map_smul, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine ⟨fun h => ⟨by simpa using h _ (.one i), fun v => h _ (.bit v), ?_⟩, fun ⟨even, bits, cubes⟩ φ hφ => ?_⟩
  · rintro rfl v
    exact h _ (.cube v)
  · cases hφ with
    | one => simpa using even
    | bit v => exact bits v
    | cube v => exact cubes rfl v

theorem allOrFew_terms (W : Fin t → ZMod 2) (z : Tuple n t) :
    AllOrFew (R.move i) fun B => ∀ φ, R.IsTerm i φ → ∑ j, W j * φ (((R.move i).perm B • z) j) = 0 := by
  simp only [sum_terms_eq_zero_iff]
  refine .and (.const _) (.and (allOrFew_sum (R.four_le i) W z) (.forall ?_))
  rintro rfl
  exact allOrFew_sum_cubes (Y := R.move 2) R.field W z

theorem allOrFew_passes (w : Fin t × (R.move i).target → ZMod 2) (z : Tuple n t) :
    AllOrFew (R.move (i + 1)) fun B => Passes (R.move i) w ((R.move (i + 1)).perm B • z) := by
  convert AllOrFew.forall fun u => R.allOrFew_terms (i + 1) (fun j => w (j, u)) z using 2
  exact ⟨fun h u φ hφ => h ⟨φ, R.mem_terms.2 hφ⟩ u, fun h φ u => h u φ (R.mem_terms.1 φ.2)⟩

/-- **Lemma 2.3.** On the functions of any number of strings, every non-zero eigenvalue of `hᵢ + hᵢ₊₁` is at least `3/4`. -/
theorem gap_of_pair (t : ℕ) :
    GapAboveZero ((1 - average (R.move i).group t) + (1 - average (R.move (i + 1)).group t)) (1 - 1 / 4) := by
  refine gap_of_cosine (isStarProjection_average ..) (isStarProjection_average ..) (by norm_num) fun p g nonzero fixed eigen => ?_
  have apart : Disjoint (R.block (i + 1 + 1)) (R.block i) := by
    simpa [add_assoc, one_add_one_eq_two] using R.disjoint (R.add_ne i 2 (.inr rfl))
  obtain ⟨w, z, rfl⟩ := sq_cosine_eq_fraction (X := R.move i) (Y := R.move (i + 1)) apart nonzero fixed eigen
  exact (R.allOrFew_passes i w z).imp (Law.pr_eq_one _) fun few => few.trans_eq (by norm_num)

end WireRing
end ReversibleCircuits
