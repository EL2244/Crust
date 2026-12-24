import EitherKEM.Specified.Elimination
import ShannonKEM.Specification.Fields.MinimumDistance
/-!
# Interpolation, as a circuit

The values of a polynomial depend linearly on the bits of its coefficients. So one Gaussian elimination finds the
polynomial through `k` given points, whichever blocks these lie in.
-/
noncomputable section
namespace EitherKEM.Specified
open Complexity Circuits Finset
open ShannonKEM.ReedSolomon (Symbol Whole)
variable {F : ShannonKEM.ReedSolomon.Level} {n : ℕ}

theorem codeword_add (c c' : Fin F.k → Symbol F.h) (i : Fin n) :
    F.codeword (c + c') i = F.codeword c i + F.codeword c' i := ShannonKEM.ReedSolomon.ev_add _ c c'

/-- Over a field, exactly one polynomial takes given values at `k` distinct points. -/
theorem bijective_values (field : Whole F.h F.poly) (points : F.Apart n) {K : Finset (Fin n)} (size : K.card = F.k) :
    Function.Bijective fun c (i : K) => F.codeword c i.val := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun c c' same => ?_, by simp [size]⟩
  refine LinearBits.add_eq_zero.1 (ShannonKEM.ReedSolomon.roots field points (c + c') (· ∈ K) ?_ fun i hi => ?_)
  · exact ((Nat.card_eq_finsetCard K).trans size).ge
  · exact (codeword_add c c' i).trans (LinearBits.add_eq_zero.2 (congrFun same ⟨i, hi⟩))

/-- **The polynomial through the marked values**, if `k` blocks are marked. -/
theorem finds_interpolant (field : Whole F.h F.poly) (points : F.Apart n) (small : F.h ≤ 16 ∧ F.k ≤ 13 ∧ n ≤ 20) :
    Finds (fun (x : Fin n → Bool × Symbol F.h) c => #{i | (x i).1} = F.k →
      ∀ c', (∀ i, (x i).1 → F.codeword c' i = (x i).2) ↔ c' = c) (2 ^ 26) := by
  let marked (x : Fin n → Bool × Symbol F.h) (v : Fin n → Symbol F.h) (p : Fin n × Idx (Symbol F.h)) : F2 :=
    bit p.2 (v p.1) * F2.ofBool (x p.1).1
  have agree (x) (v w : Fin n → Symbol F.h) : marked x v = marked x w ↔ ∀ i, (x i).1 → v i = w i := by
    rw [funext_iff, Prod.forall]
    refine forall_congr' fun i => ?_
    rw [← Faithful.inj.eq_iff (a := v i), funext_iff]
    cases mark : (x i).1 <;> simp [marked, mark, bits, F2.ofBool]
  let values (x) : (Fin F.k → Symbol F.h) →+ _ := .mk' (fun c => marked x (F.codeword c)) fun c c' =>
    funext fun p => by simp only [marked, codeword_add, LinearBits.bit_add, add_mul, Pi.add_apply]
  have entry := isProj_at (IsProj.id (α := Fin n → Bool × Symbol F.h))
  have equations : Fintype.card (Fin n × Idx (Symbol F.h)) ≤ 20 * 16 := by
    rw [Fintype.card_prod, card_idx]
    exact Nat.mul_le_mul (by simpa using small.2.2) (by simpa using small.1)
  have unknowns : len (Fin F.k → Symbol F.h) ≤ 13 * 16 := by
    rw [len_fun]
    exact Nat.mul_le_mul (by simpa using small.2.1) (by simpa using small.1)
  have given := hasCirc_table (v := fun x => marked x fun i => (x i).2)
    (fun p => IsProj.op (· * ·) ((entry p.1).snd.bit p.2) (entry p.1).fst.ofBool) equations
  refine (Finds.store (t := eliminationGates (13 * 16) (20 * 16)) given fun X _ e input stored => ?_).mono (by decide)
  refine (finds_preimage equations (f := fun x => values (e x))
    (fun _ => .pi fun p => ((entry p.1).comp input).fst.ofBool.const_mul _) stored).weaken
    (by unfold eliminationGates; gcongr) fun x c solves size c' => ?_
  have unique := bijective_values field points size
  obtain ⟨w, through⟩ := unique.2 fun i => (e x i).2
  have solved := (agree (e x) (F.codeword c) fun i => (e x i).2).1
    (solves w ((agree (e x) (F.codeword w) fun i => (e x i).2).2 fun i mark => congrFun through ⟨i, by simpa⟩))
  exact ⟨fun fits => unique.1 (funext fun i =>
    (fits i (mem_filter.1 i.2).2).trans (solved i (mem_filter.1 i.2).2).symm), fun same => same ▸ solved⟩

end EitherKEM.Specified
