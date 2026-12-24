import ConcreteGap.Extraction.Field
import ConcreteGap.Extraction.Hash.DualUniversal
import Shared.Algebra.Fields.Trace

/-!
# Folding is almost dual universal

A parity `a` of the output is the parity `⟨a, x''⟩ + tr (P(ζ) x')` of the input, where `P` is a polynomial of low degree that
depends on `a`. So the parity of the input determines `a`, and leaves few values for `ζ`.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Polynomial

/-- Every additive function of a string is a parity. -/
theorem exists_parity {n : ℕ} (φ : (Fin n → F2) → F2) (add : ∀ x y, φ (x + y) = φ x + φ y) : ∃ w, ∀ x, φ x = w ⬝ᵥ x :=
  ((dotProductEquiv F2 (Fin n)).surjective ((AddMonoidHom.mk' φ add).toZModLinearMap 2)).imp fun _ same x =>
    (LinearMap.congr_fun same x).symm

/-- A nonzero parity of the string `(ζ u, ζ² u, …)`, as a function of `u`, is the same for only a few `ζ`. -/
theorem Modulus.card_same_parity_le {V : Modulus} (field : V.IsField) {ℓ : ℕ} {a : Fin ℓ → F2} (nonzero : a ≠ 0)
    (ζ₀ : V.Residue) {S : Finset V.Residue}
    (same : ∀ ζ ∈ S, ∀ u, ∑ i : Fin ℓ, a i * V.toBits (ζ ^ (i / V.degree + 1) * u) (i % V.degree) =
      ∑ i : Fin ℓ, a i * V.toBits (ζ₀ ^ (i / V.degree + 1) * u) (i % V.degree)) : #S ≤ (ℓ - 1) / V.degree + 1 := by
  have : Fact (Irreducible V.poly) := ⟨field⟩
  have dualBasis (b : ℕ) : ∃ t, ∀ x, V.toBits x b = Algebra.trace F2 V.Residue (t * x) :=
    FiniteField.exists_forall_eq_trace_mul ⟨⟨(V.toBits · b), (V.toBits_add · · b)⟩, (V.toBits_smul · · b)⟩
  choose t ht using dualBasis
  let P : V.Residue[X] := ∑ i : Fin ℓ, monomial (i / V.degree + 1) (a i • t (i % V.degree))
  have parity (ζ u : V.Residue) : Algebra.trace F2 V.Residue (P.eval ζ * u) =
      ∑ i : Fin ℓ, a i * V.toBits (ζ ^ (i / V.degree + 1) * u) (i % V.degree) := by
    simp only [P, eval_finsetSum, eval_monomial, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, ht, mul_assoc, smul_eq_mul]
  have nonconstant : P - C (P.eval ζ₀) ≠ 0 := fun zero => nonzero <| funext fun j => by
    have coefficient : P.coeff (j / V.degree + 1) = 0 := by rw [sub_eq_zero.1 zero, coeff_C, ite_eq_right (Nat.succ_ne_zero _)]
    have := congrArg (fun c => Algebra.trace F2 V.Residue (c * V.ofBits fun b => if b = j % V.degree then 1 else 0)) coefficient
    simp only [P, finsetSum_coeff, coeff_monomial, Finset.sum_mul, map_sum, zero_mul, map_zero] at this
    have term (i : Fin ℓ) :
        Algebra.trace F2 V.Residue (a i • t (i % V.degree) * V.ofBits fun b => if b = j % V.degree then 1 else 0) =
          a i * if (i : ℕ) % V.degree = j % V.degree then 1 else 0 := by
      rw [smul_mul_assoc, map_smul, ← ht, toBits_ofBits, ite_eq_left (Nat.mod_lt _ field.degree_pos), smul_eq_mul]
    rwa [Fintype.sum_eq_single j fun i ne => ?_, ite_eq_left rfl, term, ite_eq_left rfl, mul_one] at this
    split_ifs with quotient
    · rw [term, ite_eq_right fun rest => ne (Fin.ext ?_), mul_zero]
      rw [← Nat.div_add_mod i V.degree, rest, Nat.succ_injective quotient, Nat.div_add_mod]
    · rw [zero_mul, map_zero]
  refine (card_le_natDegree_of_eval_eq_zero nonconstant fun ζ hζ => ?_).trans ?_
  · rw [eval_sub, eval_C, sub_eq_zero]
    exact FiniteField.eq_of_forall_trace_mul_eq F2 fun u => by rw [parity, parity, same ζ hζ]
  · rw [natDegree_sub_C]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))

namespace Hash
variable (H : Hash) {n ℓ : ℕ}

/-- Folding, between strings of fixed lengths. -/
def folder (ℓ : ℕ) (ζ : H.V.Residue) (x : Fin n → F2) (i : Fin ℓ) : F2 := H.fold (H.V.toBits ζ) (pad x) i

theorem folder_add (ζ : H.V.Residue) (x y : Fin n → F2) : H.folder ℓ ζ (x + y) = H.folder ℓ ζ x + H.folder ℓ ζ y := by
  funext i
  simp only [folder, fold, pad_add, Modulus.ofBits_add, mul_add, Modulus.toBits_add, Pi.add_apply]
  ring

/-- The two parts of the input can be chosen freely. -/
theorem exists_folder_eq (room : H.V.degree + ℓ ≤ n) (u : H.V.Residue) (y : Fin ℓ → F2) : ∃ x : Fin n → F2, ∀ ζ,
    H.folder ℓ ζ x = fun i => y i + H.V.toBits (ζ ^ (i / H.V.degree + 1) * u) (i % H.V.degree) := by
  refine ⟨fun j => if j < H.V.degree then H.V.toBits u j else pad y (j - H.V.degree), fun ζ => funext fun i => ?_⟩
  rw [folder, fold, Modulus.ofBits_toBits, pad_of_lt _ (by omega),
    (H.V.ofBits_eq_iff (a := u)).2 fun j hj => by rw [pad_of_lt _ (by omega), ite_eq_left hj]]
  simp

variable {H}

/-- **Folding makes a source with little excess nearly uniform.** -/
theorem ex_excess_folder (field : H.V.IsField) (room : H.V.degree + ℓ ≤ n) (μ : Law (Fin n → F2)) {s ι : ℝ} (s0 : 0 < s)
    (ι0 : 0 < ι) (small : ((ℓ - 1) / H.V.degree + 1 : ℕ) * 2 ^ n * s ≤ 2 * ι * 2 ^ H.V.degree) (levels : ℕ) :
    (unif H.V.Residue).ex (fun ζ => excess (μ.map (H.folder ℓ ζ)) ((1 + ι) / 2 ^ ℓ)) ≤
      ∑ k ∈ range levels, excess μ (s / 2 ^ (k + 1)) / 2 ^ (k + 1) + 1 / 2 ^ levels := by
  classical
  choose h' transpose using fun (ζ : H.V.Residue) (a : Fin ℓ → F2) =>
    exists_parity (fun x : Fin n → F2 => a ⬝ᵥ H.folder ℓ ζ x) fun x y => by simp only [folder_add, dotProduct_add]
  refine ex_excess_le_of_dualUniversal transpose (d := (ℓ - 1) / H.V.degree + 1) (fun w => ?_) μ s0 ι0
    (by rw [H.V.card_residue]; exact_mod_cast small) levels
  generalize hS : ({c | c.2 ≠ 0 ∧ h' c.1 c.2 = w} : Finset (H.V.Residue × (Fin ℓ → F2))) = S
  have member {c} (hc : c ∈ S) : c.2 ≠ 0 ∧ h' c.1 c.2 = w := by simpa [← hS] using hc
  rcases S.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simp
  have same {c} (hc : c ∈ S) (x : Fin n → F2) : c.2 ⬝ᵥ H.folder ℓ c.1 x = c₀.2 ⬝ᵥ H.folder ℓ c₀.1 x := by
    rw [transpose, transpose, (member hc).2, (member hc₀).2]
  have sameParity {c} (hc : c ∈ S) : c.2 = c₀.2 := funext fun i => by
    obtain ⟨x, hx⟩ := H.exists_folder_eq room 0 (Pi.single i 1)
    simpa [hx, dotProduct, Pi.single_apply] using same hc x
  rw [← card_image_of_injOn (f := Prod.fst) fun c hc c' hc' eq => Prod.ext eq ((sameParity hc).trans (sameParity hc').symm)]
  refine H.V.card_same_parity_le field (member hc₀).1 c₀.1 fun ζ hζ u => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hζ
  obtain ⟨x, hx⟩ := H.exists_folder_eq room u 0
  simpa [hx, dotProduct, sameParity hc] using same hc x

end Hash
end ConcreteGap
