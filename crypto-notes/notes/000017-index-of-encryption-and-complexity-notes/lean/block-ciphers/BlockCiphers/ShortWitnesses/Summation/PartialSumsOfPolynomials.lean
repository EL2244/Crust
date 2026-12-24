import Mathlib
import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation

/-! The operator `sumOut` sums a function on a binary field over all assignments of bits to its last variables, and
it preserves degree bounds. The polynomial at a gate of a circuit extends to such a field, where one bit of the
partial sum gives the corresponding sum over F2 (`exists_extension`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

variable {h : ℕ} (K : BinField h) {σ : Type}

/-- The sum over all assignments of bits to the last v variables. -/
def sumOut (v : ℕ) (P : (σ ⊕ Fin v → K) → K) (y : σ → K) : K := ∑ j : Fin v → F2, P (Sum.elim y (embed K j))

/-- Among the last a + b variables, the first a are put in the group of the other variables. -/
def regroup {a b : ℕ} (z : (σ ⊕ Fin a) ⊕ Fin b → K) : σ ⊕ Fin (a + b) → K :=
  Sum.elim (fun i => z (.inl (.inl i))) (Fin.append (fun i => z (.inl (.inr i))) fun i => z (.inr i))

variable {K}

/-- Regrouping is a renaming of variables. -/
theorem exists_regroup_eq {a b : ℕ} (i : σ ⊕ Fin (a + b)) : ∃ j, ∀ z, regroup K z i = z j := by
  rcases i with i | i
  · exact ⟨_, fun _ => rfl⟩
  · induction i using Fin.addCases with
    | left i => exact ⟨.inl (.inr i), fun _ => by simp [regroup]⟩
    | right i => exact ⟨.inr i, fun _ => by simp [regroup]⟩

theorem sumOut_add {a b : ℕ} (P : (σ ⊕ Fin (a + b) → K) → K) :
    sumOut K (a + b) P = sumOut K a (sumOut K b fun z => P (regroup K z)) := by
  funext y
  simp only [sumOut]
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => congrArg (fun z => P (Sum.elim y z)) (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [embed]

theorem _root_.Pke.DegLT.sumOut {v d : ℕ} {P : (σ ⊕ Fin v → K) → K} (hP : DegLT P d) : DegLT (sumOut K v P) d := by
  refine .sum _ fun j _ => hP.comp ?_
  rintro (i | i)
  exacts [.var i, .const _]

theorem _root_.Pke.DegLT.regroup {a b d : ℕ} {P : (σ ⊕ Fin (a + b) → K) → K} (hP : DegLT P d) :
    DegLT (fun z => P (regroup K z)) d := hP.comp fun i => by
  obtain ⟨j, e⟩ := exists_regroup_eq (K := K) i
  simpa only [e] using DegLT.var j

theorem isProj_regroup [Finite σ] {a b : ℕ} : IsProj (regroup K : ((σ ⊕ Fin a) ⊕ Fin b → K) → _) :=
  .pi fun i => by
    obtain ⟨j, e⟩ := exists_regroup_eq (K := K) i
    simpa only [e] using IsProj.apply j

theorem hasCirc_sumOut [Finite σ] {v T : ℕ} {P : (σ ⊕ Fin v → K) → K} (hP : HasCirc P T) :
    HasCirc (sumOut K v P) (2 ^ v * (T + h)) := by
  have := HasCirc.sum univ fun (j : Fin v → F2) _ =>
    hP.comp_proj (f := fun y : σ → K => Sum.elim y (embed K j)) (by fun_prop)
  exact this.mono (by simp [K.len_eq])

/-- Over a ring whose binary operations have circuits of size c, an arithmetic circuit is evaluated one gate
at a time. -/
theorem hasCirc_aeval_polys {ι R : Type} [Finite ι] [CommRing R] [Algebra F2 R] [Bits R] {c T : ℕ}
    (binary : ∀ φ : R × R → R, HasCirc φ c) (C : Notions.Circuit ι T) :
    HasCirc (fun (x : ι → R) g => MvPolynomial.aeval x (C.polys g)) (T * c) := by
  induction C with
  | nil => exact IsProj.hasCirc (.pi fun g => g.elim0)
  | @gate s C op a b ih =>
    let val (w : Notions.Wire ι s) (p : (ι → R) × (Fin s → R)) : R := w.elim p.1 (Sum.elim (algebraMap F2 R) p.2)
    have read (w : Notions.Wire ι s) : IsProj (val w) := by
      rcases w with i | u | g
      exacts [(IsProj.apply i).comp IsProj.id.fst, .const _, (IsProj.apply g).comp IsProj.id.snd]
    have value (w : Notions.Wire ι s) (x : ι → R) :
        MvPolynomial.aeval x (w.elim MvPolynomial.X (Sum.elim MvPolynomial.C C.polys)) =
          val w (x, fun g => MvPolynomial.aeval x (C.polys g)) := by
      rcases w with i | u | g <;> simp [val]
    have extend : IsProj fun p : (Fin s → R) × R => (Fin.snoc p.1 p.2 : Fin (s + 1) → R) := by fun_prop
    have last := (binary fun q => ∑ u, ∑ w, algebraMap F2 R (op u w) * (q.1 + algebraMap F2 R (u + 1)) *
      (q.2 + algebraMap F2 R (w + 1))).comp_proj ((read a).prodMk (read b))
    refine ((ih.share (extend.comp_circ ((IsProj.id.snd.hasCirc (s := 0)).prodMk last))).congr fun x => ?_).mono
      (by rw [Nat.succ_mul, zero_add])
    funext g
    induction g using Fin.lastCases with
    | last => simp only [Notions.Circuit.polys, Fin.snoc_last, map_sum, map_mul, MvPolynomial.aeval_C,
        map_add (MvPolynomial.aeval x), value]
    | cast g => simp only [Notions.Circuit.polys, Fin.snoc_castSucc]

/-- The polynomial computed at a gate, seen as a function over K; a single bit gives the sums over bits. -/
theorem exists_extension (K : BinField h) {k v T d : ℕ} (C : Notions.Circuit (Fin k ⊕ Fin v) T) (o : Fin T)
    (hd : (C.polys o).totalDegree < d) : ∃ P : (Fin k ⊕ Fin v → K) → K, DegLT P d ∧ HasCirc P (T * (4 ^ h * (4 * h))) ∧
      ∀ i : Idx K, bit i (1 : K) = 1 → ∀ y : Fin k → F2,
        bit i (sumOut K v P (embed K y)) = ∑ ι : Fin v → F2, MvPolynomial.eval (Sum.elim y ι) (C.polys o) := by
  let := ZMod.algebra K 2
  refine ⟨fun x => MvPolynomial.aeval x (C.polys o), degLT_aeval hd,
    (IsProj.apply o).comp_circ (hasCirc_aeval_polys (fun φ => (HasCirc.table φ).mono (le_of_eq ?_)) C),
    fun i one y => ?_⟩
  · rw [Fintype.card_prod, K.card, ← mul_pow, len_prod, K.len_eq]
    ring
  · rw [sumOut, bit_sum]
    refine sum_congr rfl fun ι _ => ?_
    have scalars : Sum.elim (embed K y) (embed K ι) = algebraMap F2 K ∘ Sum.elim y ι := by
      have scalar (b : F2) : (if b = 1 then 1 else 0) = algebraMap F2 K b := by
        rcases F2.eq_zero_or_one b with rfl | rfl <;> simp
      funext j
      cases j <;> exact scalar _
    rw [scalars, MvPolynomial.aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one, bit_smul, one, mul_one,
      MvPolynomial.aeval_eq_eval]

/-- The sum, computed one term at a time. -/
theorem hasCirc_sum_polys {k v T : ℕ} (C : Notions.Circuit (Fin k ⊕ Fin v) T) (o : Fin T) :
    HasCirc (fun y : Fin k → F2 => ∑ ι : Fin v → F2, MvPolynomial.eval (Sum.elim y ι) (C.polys o))
      (2 ^ v * (T + 1)) := by
  have term := (IsProj.apply o).comp_circ
    (hasCirc_aeval_polys (fun φ : F2 × F2 → F2 => IsProj.op (fun a b => φ (a, b)) IsProj.id.fst IsProj.id.snd) C)
  have := HasCirc.sum univ fun (ι : Fin v → F2) _ =>
    term.comp_proj (f := fun y : Fin k → F2 => Sum.elim y ι) (by fun_prop)
  simpa [MvPolynomial.aeval_eq_eval] using this

end Pke.Kdm
