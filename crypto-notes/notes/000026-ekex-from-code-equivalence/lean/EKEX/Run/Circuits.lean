import EKEX.Cost
import EKEX.Run.Lengthening
import EKEX.Run.Chart
import EKEX.Run.Interpolation

/-! # Gate counts for the moves, the chart and the polynomials -/

noncomputable section
namespace EKEX.Run
open Complexity Matrix LinearCode Chart
set_option synthInstance.maxSize 4000
variable {p : ℕ} [Modulus p] {I J : Type} [Coordinates I] [Coordinates J] {n m e g R : ℕ}

@[circuit] theorem push_eq (L : (I → ZMod p) →ₗ[ZMod p] J → ZMod p) (C : Code p I) :
    push L C = ofParityCheck (of fun i => L (echelon C.dual i)) := by rw [push, Circuit.map_code, dual_ofGenerator]

@[circuit] theorem push_mask (g : Mask n) (C : Code p (I ⊕ Fin n)) :
    push (signed (after I g)) C = ofParityCheck (of fun i => g.apply (echelon C.dual i)) := by simp only [push_eq, mask_eq]

attribute [circuit] flip ofHull shorten

@[circuit] theorem circuit_lengthen (size : Fintype.card I ≤ n) (count : e ≤ m) (small : n + m ≤ 11000) :
    HasCirc (fun x : Code p I × (Fin e → I → ZMod p) => lengthen x.1 x.2) (2 ^ 62) := by
  have : Fintype.card I ≤ 11000 := by omega
  have : e ≤ 11000 := by omega
  have this (b : Fin e → I → ZMod p) (z) : extend b z = Sum.elim (fun i => -b i ⬝ᵥ z) z := rfl
  clear size count
  circuit [lengthen, push_eq, this]

@[circuit] theorem circuit_vec (size : Fintype.card I ≤ n) (count : g ≤ m) (small : n + m ≤ 20000) :
    HasCirc (fun x : (I → ZMod p) × (Fin g → ZMod p) × (Fin g → ZMod p) => vec x.1 x.2.1 x.2.2) (2 ^ 33) := by
  have : Fintype.card I ≤ 20000 := by omega
  have : g ≤ 20000 := by omega
  clear size count
  circuit [vec]

theorem lift_eq (Z : Code p I) (t : Shear p I (Fin g)) : lift Z t = ofGenerator (of <|
    Sum.elim (fun i => vec (t.1 i) (t.2 i) (Pi.single i 1)) fun k => vec (echelon Z k) (-(t.1 *ᵥ echelon Z k)) 0) := by
  refine le_antisymm (Rows.lift_le (fun i => Submodule.subset_span ⟨.inl i, rfl⟩) fun u hu => ?_)
    (LinearCode.ofGenerator_le.2 (Sum.rec rows_lift fun k => lift_mem (echelon_row_mem Z k)))
  rw [← ofGenerator_echelon Z] at hu
  induction hu using Submodule.span_induction with
  | mem _ h => obtain ⟨k, rfl⟩ := h; exact Submodule.subset_span ⟨.inr k, rfl⟩
  | zero => simp
  | add _ _ _ _ h h' => simpa only [vec_add, mulVec_add, neg_add, add_zero] using Submodule.add_mem _ h h'
  | smul c _ _ h => simpa only [vec_smul, mulVec_smul, smul_neg, smul_zero] using Submodule.smul_mem _ c h

@[circuit] theorem circuit_lift (size : Fintype.card ((Fin g × Bool) ⊕ I) ≤ n) (small : n ≤ 11000) :
    HasCirc (fun x : Code p I × Shear p I (Fin g) => lift x.1 x.2) (2 ^ 60) := by
  replace size := size.trans small
  have : Fintype.card I ≤ 11000 := by simp at size; omega
  have : g ≤ 5500 := by simp at size; omega
  circuit [lift_eq]

attribute [circuit] unpuncture unreduce shearFor

section chart
variable (hR : R ≤ 10000) (hg : g ≤ 5000)
include hR

theorem circuit_selection : HasCirc (fun Z : Code p (Fin R) => selection Z) (2 ^ 64) := by
  circuit [selection, Chart.rank]

include hg

/-- The two matrices, from the header and any body that is given by wires. -/
theorem circuit_matrices {β : Type} [Bits β] (entry : β → ℕ → ZMod p) (wired : ∀ k, HasCirc (fun b => entry b k) 100) :
    HasCirc (fun x : Code p (Fin R) × β => matrices x.1 (entry x.2) g) (2 ^ 64) := by
  have rows : HasCirc (fun (x : Code p (Fin R) × β) (i : Fin g) k => y x.1 (entry x.2) i k) (2 ^ 63) := by circuit [y]
  have rest : HasCirc (fun w : (Code p (Fin R) × β) × (Fin g → Fin R → ZMod p) => ((of w.2, of fun i j : Fin g =>
      if j.1 < i.1 then entry w.1.2 (start R i + (R - 24) + j) else if j.1 = i.1 then -(w.2 i ⬝ᵥ w.2 i) / 2
      else -(w.2 i ⬝ᵥ w.2 j) - entry w.1.2 (start R j + (R - 24) + i)) : Shear p (Fin R) (Fin g))) (2 ^ 63) := by circuit
  exact Circuit.share _ _ rows rest

omit hR hg in
theorem reduce_eq (Y : Code p ((Fin g × Bool) ⊕ Fin R)) : reduce Y = (shorten (Submodule.comap rebase Y)).restrict Sum.inl := by
  ext u
  simp only [mem_reduce, mem_restrict, mem_shorten]
  exact ⟨fun ⟨a, h⟩ => ⟨Sum.elim u a, h, rfl⟩, by rintro ⟨c, h, rfl⟩; exact ⟨c ∘ Sum.inr, h⟩⟩

end chart

/-! ## The polynomials

For each entry of the bodies, the conditions are a small system of linear equations over the prime field. -/

variable {V L D : ℕ}

def toPairs (v : Fin V × Bool → ZMod p) (i : Fin V) : ZMod p × ZMod p := (v (i, false), v (i, true))

def ofPairs (f : Fin V → ZMod p × ZMod p) (j : Fin V × Bool) : ZMod p := if j.2 then (f j.1).2 else (f j.1).1

theorem ofPairs_toPairs (v : Fin V × Bool → ZMod p) : ofPairs (toPairs v) = v := by ext ⟨i, _ | _⟩ <;> rfl

/-- The values of a polynomial at the evaluation points, each as two elements of the prime field. -/
def evaluations (p V : ℕ) : Polynomial (Quadratic p) →ₗ[ZMod p] Fin V × Bool → ZMod p := LinearMap.pi fun j =>
  (if j.2 then QuadraticAlgebra.imₗ 2 0 else QuadraticAlgebra.reₗ 2 0) ∘ₗ (Polynomial.leval (evaluationPoint p j.1)).restrictScalars (ZMod p)

/-- The Reed–Solomon code of Alice's polynomials. -/
def polynomials (p : ℕ) [Modulus p] (V D : ℕ) : Code p (Fin V × Bool) :=
  ((Polynomial.degreeLT (Quadratic p) D).restrictScalars (ZMod p)).map (evaluations p V)

theorem mem_polynomials {v : Fin V × Bool → ZMod p} : v ∈ polynomials p V D ↔ OnPolynomial D (toPairs v) :=
  exists_congr fun P => and_congr Polynomial.mem_degreeLT (by simp [evaluations, toPairs, funext_iff, QuadraticAlgebra.ext_iff])

theorem dim_polynomials_le : (polynomials p V D).dim ≤ 2 * D := by
  let coefficients : (Polynomial.degreeLT (Quadratic p) D).restrictScalars (ZMod p) ≃ₗ[ZMod p] Fin D → Quadratic p :=
    (Polynomial.degreeLTEquiv (Quadratic p) D).restrictScalars (ZMod p)
  have := Module.Finite.equiv coefficients.symm
  refine (Submodule.finrank_map_le ..).trans (coefficients.finrank_eq.trans_le ?_)
  simp [Module.finrank_pi_fintype, QuadraticAlgebra.finrank_eq_two, mul_comm]

theorem samples_interpolate (hV : V ≤ 400) (hL : L ≤ 2 ^ 24) :
    Samples (fun x : Fin V → Option (Fin L → ZMod p × ZMod p) => interpolate D x) (21 * 2 ^ 70) := by
  let A (x : Fin V → Option (Fin L → ZMod p × ZMod p)) : Matrix ((Fin V × Bool) ⊕ (Fin V × Bool)) (Fin V × Bool) (ZMod p) :=
    of (Sum.elim (1 - echelon (polynomials p V D))ᵀ fun j => if (x j.1).isSome then Pi.single j 1 else 0)
  let b (x : Fin V → Option (Fin L → ZMod p × ZMod p)) (k : Fin L) : (Fin V × Bool) ⊕ (Fin V × Bool) → ZMod p :=
    Sum.elim 0 (ofPairs fun i => (x i).getD 0 k)
  have system (x k v) : A x *ᵥ v = b x k ↔ OnPolynomial D (toPairs v) ∧ ∀ i β, x i = some β → toPairs v i = β k := by
    rw [funext_iff, Sum.forall]
    refine and_congr (funext_iff.symm.trans ((Circuit.mem_iff_check _).symm.trans mem_polynomials)) (Prod.forall.trans (forall_congr' fun i => ?_))
    have row (j) : (A x *ᵥ v) (.inr j) = (if (x j.1).isSome then Pi.single j 1 else 0 : Fin V × Bool → ZMod p) ⬝ᵥ v := rfl
    simp only [row]
    obtain h | ⟨β, h⟩ := (x i).eq_none_or_eq_some <;> simp [b, ofPairs, toPairs, h, Prod.ext_iff]
  have fits (x body) : Fits D x body ↔ ∀ k, A x *ᵥ (ofPairs fun i => body i k) = b x k := by
    simp only [system, forall_and]
    exact and_congr_right' ⟨fun h k i β e => congrFun (h i β e) k, fun h i β e => funext fun k => h k i β e⟩
  have draw : Samples (fun x => (Law.pi fun k => uniformOn fun v => A x *ᵥ v = b x k).map fun v i k => toPairs (v k) i) (41 * 2 ^ 69) := by
    circuit [A, b, ofPairs.eq_unfold, toPairs]
  have check : HasCirc (fun y : _ × (Fin V → Fin L → ZMod p × ZMod p) => Fits D y.1 y.2) (2 ^ 68) := by
    circuit [fits, A, b, ofPairs.eq_unfold]
  refine (Samples.when_possible draw check (l := 2 ^ 50) (by circuit) fun x ⟨body, h⟩ => ?_).mono (by norm_num)
  have some : ∃ v : Fin L → _, ∀ k, A x *ᵥ v k = b x k := ⟨_, (fits x body).1 h⟩
  have each (k) : ∃ v, A x *ᵥ v = b x k := ⟨_, some.choose_spec k⟩
  simp only [fun k => uniformOn_eq_cond (each k)]
  rw [← Law.pi_cond fun k => pr_unif_pos (each k), ← unif_pi, ← uniformOn_eq_cond some]
  refine uniformOn_map some (fun body => (fits x body).trans ⟨fun h => ⟨_, h, rfl⟩, ?_⟩) fun v v' _ _ e => funext fun k => ?_
  · rintro ⟨v, h, rfl⟩; simpa only [ofPairs_toPairs] using h
  · simpa only [ofPairs_toPairs] using congrArg (fun body => ofPairs fun i => body i k) e

end EKEX.Run
