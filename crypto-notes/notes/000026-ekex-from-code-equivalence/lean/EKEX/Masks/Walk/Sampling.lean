import EKEX.Masks.Walk.WrongCoordinate
import EKEX.Masks.GateCounts

/-! # A small circuit takes a random number of steps -/

noncomputable section
namespace EKEX.Masks
open Geometry Complexity Matrix
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {t : ℕ}

/-- Of `n` stages, the first `i` take a step. -/
def walked (i : Fin t) : ℕ → Code p I → Law (Code p I)
  | 0, U => .pure U
  | n + 1, U => (law fun x => if n < i.val then step x U else U).bind (walked i n)

theorem ex_walked (i : Fin t) (n : ℕ) (U : Code p I) (ψ : Code p I → ℝ) : (walked i n U).ex ψ = walk^[min n i] ψ U := by
  induction n generalizing U with
  | zero => simp [walked]
  | succ n ih =>
    simp only [walked, Law.ex_bind, ex_law, ih]
    split_ifs with moves
    · rw [show min (n + 1) i.val = min n i.val + 1 by omega, Function.iterate_succ_apply', walk]
    · rw [show min (n + 1) i.val = min n i.val by omega, Law.ex_const]

/-- A step by linear algebra: solve for the coefficients of the basis and of `x`. -/
theorem step_eq (x : I → ZMod p) (U : Code p I) : step x U = .ofGenerator
    (echelon (.ofParityCheck (of fun _ : Fin 1 => Sum.elim (fun _ : Fin 1 => x ⬝ᵥ x) fun i => 2 * (echelon U *ᵥ x) i)) *
      of (Sum.elim (fun _ : Fin 1 => x) (echelon U))) := by
  have combination (c : Fin 1 ⊕ I → ZMod p) :
      c ᵥ* of (Sum.elim (fun _ : Fin 1 => x) (echelon U)) = (c ∘ Sum.inr) ᵥ* echelon U + c (.inl 0) • x := by
    funext j; simp [vecMul, dotProduct, Fintype.sum_sum_type, add_comm]; rfl
  have condition (c : Fin 1 ⊕ I → ZMod p) :
      c ∈ LinearCode.ofParityCheck (of fun _ : Fin 1 => Sum.elim (fun _ : Fin 1 => x ⬝ᵥ x) fun i => 2 * (echelon U *ᵥ x) i) ↔
        2 * (x ⬝ᵥ (c ∘ Sum.inr) ᵥ* echelon U) + c (.inl 0) * (x ⬝ᵥ x) = 0 := by
    refine (funext_iff.trans Fin.forall_fin_one).trans (Eq.congr_left ?_)
    rw [dotProduct_comm x (_ ᵥ* _), ← dotProduct_mulVec]
    show ∑ k, _ = 2 * (∑ i, _) + _
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, of_apply, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Function.comp]
    rw [add_comm, mul_comm (x ⬝ᵥ x)]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)
  generalize LinearCode.ofParityCheck (of fun _ : Fin 1 => Sum.elim (fun _ : Fin 1 => x ⬝ᵥ x) fun i => 2 * (echelon U *ᵥ x) i) = K at condition
  refine Eq.trans (Submodule.ext fun y => ⟨?_, ?_⟩) (Circuit.map_code K (vecMulLinear (of (Sum.elim (fun _ : Fin 1 => x) (echelon U)))))
  · rintro ⟨z, m, α, zero, rfl⟩
    have same := mem_iff_vecMul_echelon.1 m
    exact ⟨Sum.elim (fun _ => α) z, (condition _).2 (by simpa [same] using zero), (combination _).trans (by simp [same])⟩
  · rintro ⟨c, m, rfl⟩
    exact ⟨_, mem_iff_vecMul_echelon.2 (by rw [vecMul_vecMul, echelon_mul_self]), _, (condition c).1 m, combination c⟩

theorem cheap_walking [NeZero t] (short : Fintype.card I ≤ 2 ^ 14) (few : t ≤ 2 ^ 14) :
    Cheap fun x : Code p (Fin 2 ⊕ I) × Code p (Fin 2 ⊕ I) =>
      (unif (Fin t)).bind fun i => (walked i t (reduced x.2)).map fun V => (reduced x.1, V) := by
  have stage (n : ℕ) : Samples (fun y : Fin t × Code p I => law fun x => (y.1, if n < y.1.val then step x y.2 else y.2)) (2 ^ 70) := by
    circuit [step_eq]
  have stages (n : ℕ) : Samples (fun y : Fin t × Code p I => walked y.1 n y.2) ((n + 1) * 2 ^ 70) := by
    induction n with
    | zero => circuit [walked]
    | succ n ih =>
      have later : Samples (fun z : (Fin t × Code p I) × Fin t × Code p I => walked z.2.1 n z.2.2) ((n + 1) * 2 ^ 70 + 0) :=
        ih.after Prod.snd Circuit.snd
      have both := (stage n).bind (L := fun _ y => walked y.1 n y.2) later
      exact both.mono (by omega)
  have all := (stages t).mono (t := 2 ^ 85) (by omega)
  clear stage stages
  cheap [reduced, minor]

theorem cheap_shuffling (short : Fintype.card I ≤ 2 ^ 14) :
    Cheap fun x : Code p I × Code p I => (shuffle (∅ : Finset I)).bind fun π => (shuffle (∅ : Finset I)).map fun π' =>
      (x.1.restrict π, x.2.restrict π') := by
  cheap

end EKEX.Masks
