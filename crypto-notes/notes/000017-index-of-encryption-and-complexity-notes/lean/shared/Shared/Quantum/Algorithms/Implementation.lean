import Shared.Quantum.Algorithms.Conversion
import Shared.Quantum.Queries.Basic

/-! # Operators that are implemented with a given number of queries

`QueryImplements O V q` says that the operator `V k` can be applied with exactly `q` queries to the oracle `O k`, by one
procedure for all `k`, which returns its ancillas to their initial state. The rules below build such operators from fixed
isometries and queries. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {K J Q R α ι κ μ ν : Type} [Fintype Q] [Fintype R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Exactly `q` queries to `O k` apply `V k`, to any family of inputs. -/
def QueryImplements (O : K → Op Q) (V : K → Matrix κ ι ℂ) (q : ℕ) : Prop :=
  ∀ (J : Type) (f : J → K) (φ : J → Ket ι), Converts (fun j => O (f j)) q φ fun j => V (f j) *ᵥ φ j

namespace QueryImplements
variable {O : K → Op Q} {V : K → Matrix κ ι ℂ} {q r : ℕ}

theorem converts (h : QueryImplements O V q) (φ : K → Ket ι) : Converts O q φ fun k => V k *ᵥ φ k := h K id φ

theorem cast (h : QueryImplements O V q) (e : q = r) : QueryImplements O V r := e ▸ h

theorem congr {V' : K → Matrix κ ι ℂ} (h : QueryImplements O V q) (e : ∀ k, V k = V' k) : QueryImplements O V' q :=
  funext e ▸ h

/-- The family of oracles may be restricted or renamed. -/
theorem comp (h : QueryImplements O V q) (f : J → K) : QueryImplements (fun j => O (f j)) (fun j => V (f j)) q :=
  fun I g φ => h I (fun i => f (g i)) φ

theorem oracle (O : K → Op Q) : QueryImplements O O 1 := fun _ _ φ => Converts.query _ φ

/-- An isometry that does not depend on the oracle is free. -/
theorem const [DecidableEq ι] {U : Matrix κ ι ℂ} (hU : IsIsometry U) : QueryImplements O (fun _ => U) 0 :=
  fun _ _ _ => Converts.of_braket_eq fun _ _ => (hU.braket_mulVec _ _).symm

/-- First `V`, then `U`. -/
theorem mul {U : K → Matrix μ κ ℂ} (hU : QueryImplements O U r) (hV : QueryImplements O V q) :
    QueryImplements O (fun k => U k * V k) (r + q) := fun J f φ => by
  simpa only [mulVec_mulVec, add_comm] using (hV J f φ).trans (hU J f _)

theorem const_mul [DecidableEq κ] (h : QueryImplements O V q) {U : Matrix μ κ ℂ} (hU : IsIsometry U) :
    QueryImplements O (fun k => U * V k) q := ((const hU).mul h).cast (zero_add q)

theorem mul_const [DecidableEq μ] (h : QueryImplements O V q) {U : Matrix ι μ ℂ} (hU : IsIsometry U) :
    QueryImplements O (fun k => V k * U) q := h.mul (const hU)

/-- Clean ancillas can be dropped: `A` adds them before `V`, and `B` says how they come out. -/
theorem of_ancillas [DecidableEq μ] [DecidableEq ν] (h : QueryImplements O V q) {U : K → Matrix ν μ ℂ} {A : Matrix ι μ ℂ}
    {B : Matrix κ ν ℂ} (hA : IsIsometry A) (hB : IsIsometry B) (e : ∀ k, V k * A = B * U k) : QueryImplements O U q :=
  fun J f φ => (h.mul_const hA J f φ).congr (fun _ _ => rfl) fun _ _ => by simp only [e, ← mulVec_mulVec, hB.braket_mulVec]

/-- The registers may be renamed. -/
theorem submatrix (h : QueryImplements O V q) (e : ν ≃ κ) (e' : μ ≃ ι) : QueryImplements O (fun k => (V k).submatrix e e') q :=
  fun J f φ => (h J f fun j => φ j ∘ e'.symm).congr
    (fun i j => (e'.symm.sum_comp fun m => star (φ i m) * φ j m).symm) fun i j => by
      simp only [submatrix_mulVec_equiv]
      exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- A register may choose, in superposition, among operators with the same number of queries. -/
theorem controlled [Fintype α] [DecidableEq α] {V : K → α → Matrix κ ι ℂ} (h : ∀ a, QueryImplements O (fun k => V k a) q) :
    QueryImplements O (fun k => Quantum.controlled (V k)) q :=
  fun J f φ => Converts.of_parts (fun a => h a J f fun j i => φ j (a, i)) (fun _ _ => braket_eq_sum_fst _ _) fun _ _ => by
    rw [braket_eq_sum_fst]; simp only [controlled_mulVec]

theorem one_kronecker (h : QueryImplements O V q) (μ : Type) [Fintype μ] [DecidableEq μ] :
    QueryImplements O (fun k => (1 : Op μ) ⊗ₖ V k) q :=
  (controlled (V := fun k (_ : μ) => V k) fun _ => h).congr fun _ => controlled_const _

theorem kronecker_one (h : QueryImplements O V q) (μ : Type) [Fintype μ] [DecidableEq μ] :
    QueryImplements O (fun k => V k ⊗ₖ (1 : Op μ)) q :=
  fun J f φ => Converts.of_parts (fun m => h J f fun j i => φ j (i, m)) (fun _ _ => braket_eq_sum_snd _ _) fun _ _ => by
    rw [braket_eq_sum_snd]; simp only [kronecker_one_mulVec]

theorem kronecker {U : K → Matrix ν μ ℂ} (hV : QueryImplements O V q) (hU : QueryImplements O U r) :
    QueryImplements O (fun k => V k ⊗ₖ U k) (q + r) := by
  classical
  exact ((hV.kronecker_one ν).mul (hU.one_kronecker ι)).congr fun k => by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem either {U : K → Op ι} {U' : K → Op κ} (h : QueryImplements O U q) (h' : QueryImplements O U' q) :
    QueryImplements O (fun k => Quantum.either (U k) (U' k)) q := fun J f φ => by
  have both := QuerySteps.sum (O := fun j => O (f j)) (q := q)
    (G := fun b => cond b (gram fun j => φ j ∘ Sum.inl) (gram fun j => φ j ∘ Sum.inr))
    (G' := fun b => cond b (gram fun j => U (f j) *ᵥ (φ j ∘ Sum.inl)) (gram fun j => U' (f j) *ᵥ (φ j ∘ Sum.inr)))
    (Bool.rec (h' J f _) (h J f _))
  refine both.congr (fun i j => ?_) fun i j => ?_ <;>
    simp [gram, braket_def, Fintype.sum_sum_type, Quantum.either, fromBlocks_mulVec]

theorem evolve [DecidableEq ι] {U : K → ℕ → Op ι} {c : ℕ → ℕ} (h : ∀ s, QueryImplements O (fun k => U k s) (c s)) :
    ∀ t, QueryImplements O (fun k => Quantum.evolve (U k) t) (∑ s ∈ range t, c s)
  | 0 => const isUnitary_one
  | t + 1 => ((h t).mul (evolve h t)).cast (by rw [sum_range_succ, add_comm])

theorem pow [DecidableEq ι] {U : K → Op ι} (h : QueryImplements O U q) (n : ℕ) : QueryImplements O (fun k => U k ^ n) (n * q) :=
  ((evolve (U := fun k _ => U k) (fun _ => h) n).congr fun _ => evolve_const _ _).cast (by simp)

/-- Parallel queries can be made one after another. -/
theorem parallel [DecidableEq ι] {U : K → Op ι} (h : QueryImplements O U q) :
    ∀ p, QueryImplements O (fun k => Quantum.parallel p (U k)) (p * q)
  | 0 => ((const isUnitary_one).congr fun k =>
      tensorPi_one.symm.trans (congrArg tensorPi (funext fun i => i.elim0))).cast (zero_mul q).symm
  | p + 1 => (((h.kronecker (parallel h p)).submatrix (Fin.consEquiv fun _ => ι).symm (Fin.consEquiv fun _ => ι).symm).congr
      fun k => by ext y x; exact (Fin.prod_univ_succ fun i => U k (y i) (x i)).symm).cast (by ring)

/-- Each query to `O` is replaced by `c` queries to `P`. -/
theorem substitute {P : K → Op R} {c : ℕ} (h : QueryImplements O V q) (hO : QueryImplements P O c) :
    QueryImplements P V (c * q) := fun J f φ => (h J f φ).substitute (hO J f)

/-- The inverse of a unitary takes as many queries, to the inverse oracle. -/
theorem conjTranspose [DecidableEq Q] [DecidableEq ι] {U : K → Op ι} (h : QueryImplements O U q) (hO : ∀ k, IsUnitary (O k))
    (hU : ∀ k, IsUnitary (U k)) : QueryImplements (fun k => (O k)ᴴ) (fun k => (U k)ᴴ) q := fun J f φ => by
  simpa only [mulVec_mulVec, (hU _).mul_conjTranspose, one_mulVec] using
    (h J f fun j => (U (f j))ᴴ *ᵥ φ j).symm fun _ => hO _

/-- What is built from unitary oracles is an isometry. -/
theorem isIsometry [DecidableEq Q] [DecidableEq ι] (h : QueryImplements O V q) {k : K} (hO : IsUnitary (O k)) :
    IsIsometry (V k) := by
  have kept (q : ℕ) (G G' : K → K → ℂ) (h : QuerySteps O q G G') : G' k k = G k k := by
    induction q generalizing G' with
    | zero => rw [show G = G' from h]
    | succ q ih =>
      obtain ⟨M, before, W, _, X, e, e'⟩ := h
      simp only [← ih M before, e, e', hO.braket_mulVec]
  refine isIsometry_of_normSq fun ψ => ?_
  rw [normSq_eq_re, normSq_eq_re]
  exact congrArg _ (kept _ _ _ (h.converts fun _ => ψ))

/-- If a query can be wasted, then more queries do no harm. -/
theorem mono_of_idle (h : QueryImplements O V q) {v : Ket Q} (hv : IsState v) (idle : ∀ k, O k *ᵥ v = v) (hqr : q ≤ r) :
    QueryImplements O V r := by
  induction hqr with
  | refl => exact h
  | step _ ih =>
    refine fun J f φ => (ih J f φ).trans (r := 1) ?_
    refine ((Converts.query _ fun _ => v).tensor_left fun j => V (f j) *ᵥ φ j).congr (fun i j => ?_) fun i j => ?_ <;>
      simp only [idle, braket_tensor, hv.braket_self, mul_one]

end QueryImplements

/-- An algorithm reaches its state number `t` with `t` queries. -/
theorem QueryAlgorithm.converts [DecidableEq Q] {Out : Type} (A : QueryAlgorithm Q Out) (O : K → Op Q) (t : ℕ) :
    Converts O t (fun _ => A.start) fun k => A.state (O k) t :=
  ((QueryImplements.evolve (U := fun k s => A.step s * O k ⊗ₖ (1 : Op A.Work))
    (fun s => ((QueryImplements.oracle O).kronecker_one A.Work).const_mul (A.step_isUnitary s)) t).converts _).cast (by simp)

end Shared.Quantum
