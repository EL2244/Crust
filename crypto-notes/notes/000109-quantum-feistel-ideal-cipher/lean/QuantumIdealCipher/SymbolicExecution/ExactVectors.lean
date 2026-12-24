import QuantumIdealCipher.SymbolicExecution.Patterns

/-! # Vectors that pass tests with certainty

A vector passes a uniformity test with certainty if and only if it is unchanged when one word is added to all the
registers that the test names (`vanishing_fourier_iff`). A vector that passes all the tests of a pattern is therefore a
superposition of symbolic inputs, and a change of the unknown variables leaves it as it is (`Exact.apply_act`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {W : Type} {n : ℕ} {U : Submodule F2 (Form W)} {φ : Ket (W → Word n)} {y : Pattern W}

/-- At each of the `n` positions, the bits of the words form a vector in `U`. -/
def Along (U : Submodule F2 (Form W)) (d : W → Word n) : Prop := ∀ j, (fun i => d i j) ∈ U

theorem along_smul {u : Form W} (hu : u ∈ U) (g : Word n) : Along U fun i => u i • g := by
  intro j
  convert U.smul_mem (g j) hu using 1
  exact funext fun i => mul_comm _ _

/-- The vector is spread evenly in the directions of `U`. -/
def Spread (U : Submodule F2 (Form W)) (φ : Ket (W → Word n)) : Prop := ∀ d, Along U d → ∀ x, φ (x + d) = φ x

theorem spread_bot (φ : Ket (W → Word n)) : Spread ⊥ φ := by
  intro d along x
  have zero : d = 0 := funext fun i => funext fun j => congrFun ((Submodule.mem_bot F2).1 (along j)) i
  rw [zero, add_zero]

variable [Fintype W]

/-- The sums of words in `U` are zero wherever the vector has any amplitude. -/
def Vanishing (U : Submodule F2 (Form W)) (φ : Ket (W → Word n)) : Prop := ∀ x, φ x ≠ 0 → ∀ a ∈ U, combine x a = 0

theorem combine_apply (x : W → Word n) (a : Form W) (j : Fin n) : combine x a j = a ⬝ᵥ fun i => x i j := by
  simp [combine_eq_sum, dotProduct]

theorem add_combine {V : Type} [AddCommGroup V] [Module F2 V] (x d : W → V) (a : Form W) :
    combine (x + d) a = combine x a + combine d a := by
  simp [combine_eq_sum, Finset.sum_add_distrib]

theorem combine_smul_word (u a : Form W) (g : Word n) : combine (fun i => u i • g) a = (a ⬝ᵥ u) • g := by
  simp only [combine_eq_sum, dotProduct, Finset.sum_smul, mul_smul]

theorem Along.combine_eq_zero {d : W → Word n} (h : Along U d) {a : Form W} (ha : a ∈ U.perp) : combine d a = 0 :=
  funext fun j => (combine_apply d a j).trans (Submodule.mem_perp'.1 ha _ (h j))

variable [DecidableEq W]

/-! ## Shifts in the Hadamard basis -/

theorem fourier_symm (χ x : W → Word n) : fourier n χ x = fourier n x χ := by
  simp only [fourier_apply, dotProduct_comm]

theorem fourier_add (χ x d : W → Word n) : fourier n χ (x + d) = phase (∑ i, χ i ⬝ᵥ d i) * fourier n χ x := by
  simp only [fourier_apply, Pi.add_apply, dotProduct_add, Finset.sum_add_distrib, phase.map_add_eq_mul]
  ring

/-- In the Hadamard basis a shift is a change of signs. -/
theorem fourier_shift (φ : Ket (W → Word n)) (d χ : W → Word n) :
    (fourier n *ᵥ fun x => φ (x + d)) χ = phase (∑ i, χ i ⬝ᵥ d i) * (fourier n *ᵥ φ) χ := by
  change ∑ x, fourier n χ x * φ (x + d) = _ * ∑ x, fourier n χ x * φ x
  rw [← Equiv.sum_comp (Equiv.addRight d), Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_add_cancel_right, fourier_add, mul_assoc]

theorem Vanishing.spread (h : Vanishing U (fourier n *ᵥ φ)) : Spread U φ := by
  intro d along
  have same : (fourier n *ᵥ fun x => φ (x + d)) = fourier n *ᵥ φ := by
    funext χ
    rw [fourier_shift]
    by_cases amplitude : (fourier n *ᵥ φ) χ = 0
    · rw [amplitude, mul_zero]
    have column (j : Fin n) : (fun i => χ i j) ⬝ᵥ (fun i => d i j) = 0 := by
      rw [dotProduct_comm, ← combine_apply, h χ amplitude _ (along j), Pi.zero_apply]
    have sign : ∑ i, χ i ⬝ᵥ d i = 0 := Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => column j)
    rw [sign, phase.map_zero_eq_one, one_mul]
  simpa only [mulVec_mulVec, fourier_mul_self, one_mulVec, funext_iff] using congrArg (fourier n *ᵥ ·) same

theorem Spread.vanishing (h : Spread U φ) : Vanishing U (fourier n *ᵥ φ) := by
  intro χ amplitude u hu
  funext j
  -- Flipping bit `j` of the words in `u` fixes the vector, so it cannot change the sign of this amplitude.
  have shift := fourier_shift φ (fun i => u i • Pi.single j 1) χ
  have sign : ∑ i, χ i ⬝ᵥ u i • (Pi.single j 1 : Word n) = combine χ u j := by simp [combine_eq_sum]
  rw [funext (h _ (along_smul hu _)), sign] at shift
  refine (F2.eq_zero_or_one _).resolve_right fun one => amplitude ?_
  rw [one, phase_one] at shift
  linear_combination shift / 2

theorem vanishing_fourier_iff : Vanishing U (fourier n *ᵥ φ) ↔ Spread U φ := ⟨Vanishing.spread, Spread.vanishing⟩

/-! ## Exact vectors -/

/-- The vector passes every test of the pattern with certainty. -/
def Pattern.Exact (y : Pattern W) (φ : Ket (W → Word n)) : Prop := ∀ kind, Vanishing (y kind) (kind.basis n *ᵥ φ)

/-- Exactness, seen in the basis of one kind of test. -/
theorem Pattern.exact_iff (kind : TestKind) :
    y.Exact φ ↔ Vanishing (y kind) (kind.basis n *ᵥ φ) ∧ Spread (y kind.other) (kind.basis n *ᵥ φ) := by
  have other : fourier n *ᵥ kind.basis n *ᵥ φ = kind.other.basis n *ᵥ φ := by
    cases kind <;> simp [TestKind.basis, TestKind.other, fourier_mul_self]
  rw [← vanishing_fourier_iff, other]
  refine ⟨fun h => ⟨h _, h _⟩, fun ⟨this, that⟩ k => ?_⟩
  cases kind <;> cases k <;> assumption

theorem Pattern.Exact.standard (h : y.Exact φ) : Vanishing (y .equality) φ ∧ Spread (y .uniformity) φ := by
  simpa only [TestKind.basis, one_mulVec, TestKind.other] using (Pattern.exact_iff .equality).1 h

/-- Tests that do not commute cannot both pass with certainty. -/
theorem Pattern.Exact.commuting (h : y.Exact φ) (hn : 0 < n) (nonzero : φ ≠ 0) : y.Commuting := by
  obtain ⟨x, amplitude⟩ := Function.ne_iff.1 nonzero
  obtain ⟨vanishing, spread⟩ := h.standard
  refine fun a ha => Submodule.mem_perp'.2 fun u hu => ?_
  have shifted := vanishing (x + fun i => u i • 1) (by rwa [spread _ (along_smul hu _)]) a ha
  rw [add_combine, vanishing x amplitude a ha, zero_add, combine_smul_word] at shifted
  simpa using congrFun shifted ⟨0, hn⟩

/-- A permutation of a finite set that keeps the nonzero values of a function maps its support into itself, hence onto
itself. So it keeps all the values. -/
theorem comp_eq_of_support {ι : Type} [Finite ι] {π : ι → ι} (injective : π.Injective) {f : ι → ℂ}
    (support : ∀ x, f x ≠ 0 → f (π x) = f x) (x : ι) : f (π x) = f x := by
  by_cases zero : f (π x) = 0
  · exact by_contra fun different => different (support x fun zero' => different (zero.trans zero'.symm))
  have into : Set.MapsTo π f.support f.support := fun x nonzero => (support x nonzero).trans_ne nonzero
  obtain ⟨x', nonzero, same⟩ := ((f.support.toFinite.injOn_iff_bijOn_of_mapsTo into).1 injective.injOn).surjOn zero
  exact support x (injective same ▸ nonzero)

/-- A matrix that keeps the value of every known sum of words fixes an exact vector. -/
theorem Pattern.Exact.apply_act (h : y.Exact φ) {M : (Matrix W W F2)ˣ}
    (keeps : ∀ a ∈ (y .uniformity).perp, a + a ᵥ* M.val ∈ y .equality) (x : W → Word n) : φ (act M x) = φ x := by
  obtain ⟨vanishing, spread⟩ := h.standard
  refine comp_eq_of_support (Function.LeftInverse.injective (act_inv_act M)) (fun x amplitude => ?_) x
  have along : Along (y .uniformity) (x + act M x) := by
    intro j
    rw [← (y .uniformity).perp_perp, Submodule.mem_perp]
    intro a ha
    rw [← combine_apply, add_combine, combine_act, ← map_add, vanishing x amplitude _ (keeps a ha), Pi.zero_apply]
  rw [← spread _ along x, add_add_cancel_left]

end QuantumIdealCipher
