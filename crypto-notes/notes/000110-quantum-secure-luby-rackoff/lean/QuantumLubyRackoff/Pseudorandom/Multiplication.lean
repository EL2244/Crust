import QuantumLubyRackoff.Pseudorandom.Efficient
import QuantumLubyRackoff.Examples
import Shared.Complexity.Circuit.Boolean
import Shared.LinearAlgebra.Growth

/-! # Field multiplications as outer rounds

The remark after Corollary 13.1 takes multiplications by secret field elements for the first and the last round. Here we
check that `UniversalOuterRounds` applies to them, and that the resulting cipher takes polynomial time. -/

noncomputable section
namespace QuantumLubyRackoff
open Finset Function
open Complexity (Coded)
open Cryptography (Efficient)
open Shared.Quantum (bothWays)

/-! ## Security -/

/-- An additive map is a matrix of bits, so it has a small circuit. -/
theorem SmallCircuits.of_additive {H : ∀ n, Law (Word n → Word n)}
    (additive : ∀ n, ∀ h ∈ (H n).support, ∀ x y, h (x + y) = h x + h y) : SmallCircuits H := by
  obtain ⟨c, le⟩ : Shared.PolyBounded fun n => n * (n + 1) := by fun_prop
  exact ⟨c, fun n h mem => (Complexity.IsAffine.of_additive (additive n h mem)).hasCirc.mono (by simpa using le n)⟩

/-- The coordinates of an element of the field of order 2ⁿ, in some basis. -/
def coordinates {n : ℕ} (pos : n ≠ 0) : GaloisField 2 n ≃+ Word n :=
  (Module.finBasisOfFinrankEq (ZMod 2) _ (GaloisField.finrank 2 pos)).equivFun.toAddEquiv

/-- Multiplication by a uniform element of that field. For n = 0 there is no such field, and only one function. -/
def secretMultiplier (n : ℕ) : Law (Word n → Word n) :=
  if pos : n ≠ 0 then (unif (GaloisField 2 n)).map fun s w => coordinates pos (s * (coordinates pos).symm w) else random

/-- It meets the hypotheses of `UniversalOuterRounds`. -/
theorem secretMultiplier_qualifies : SmallCircuits secretMultiplier ∧ ∀ n, XorUniversal (secretMultiplier n) := by
  unfold secretMultiplier
  refine ⟨.of_additive fun n h mem x y => ?_, fun n => ?_⟩
  · split_ifs at mem with pos
    · obtain ⟨s, -, rfl⟩ := Law.mem_support_map.1 mem
      simp only [map_add, mul_add]
    · exact funext fun i => absurd i.pos.ne' pos
  · split_ifs
    exacts [xorUniversal_mul _, xorUniversal_random]

/-! ## Efficiency

The machine is told which field to use by a public table of the n² products of its basis vectors. -/

def multiply {n : ℕ} (table : Fin n → Fin n → Word n) (s w : Word n) : Word n :=
  fun k => ∑ i, s i * ∑ j, w j * table i j k

/-- Every field of order 2ⁿ has such a table, in any basis. -/
theorem exists_table {n : ℕ} {F : Type} [Field F] (e : F ≃+ Word n) :
    ∃ table, ∀ s w, e (e.symm s * e.symm w) = multiply table s w := by
  let basis (j : Fin n) : Word n := fun i => if j = i then 1 else 0
  have expand (φ : Word n → Word n) (additive : ∀ x y, φ (x + y) = φ x + φ y) (w : Word n) (k : Fin n) :
      φ w k = ∑ j, w j * φ (basis j) k := by
    simpa using congrFun (((AddMonoidHom.mk' φ additive).toZModLinearMap 2).pi_apply_eq_sum_univ w) k
  refine ⟨fun i j => e (e.symm (basis i) * e.symm (basis j)), fun s w => funext fun k => ?_⟩
  refine (expand (fun s => e (e.symm s * e.symm w)) (fun _ _ => by simp only [map_add, add_mul]) s k).trans ?_
  exact sum_congr rfl fun i _ => congrArg (s i * ·)
    (expand (fun w => e (e.symm (basis i) * e.symm w)) (fun _ _ => by simp only [map_add, mul_add]) w k)

/-- One machine computes the cipher and its inverse from the table, the two field elements and the key of `F`. -/
theorem multiplications_efficient {Key : ℕ → Type} [∀ n, Coded (Key n)] {F : ∀ n, Key n → Fin 3 × Word n → Word n}
    (h : Efficient fun n => uncurry (F n)) :
    Efficient fun n => uncurry fun ((table, s, s', k) : _ × Word n × Word n × Key n) =>
      bothWays (feistel ![multiply table s, (F n k).curry 0, (F n k).curry 1, (F n k).curry 2, multiply table s']) := by
  refine Reduction.efficient_bothWays (f := fun n (k : _ × Word n × Word n × Key n) =>
    ![multiply k.1 k.2.1, (F n k.2.2.2).curry 0, (F n k.2.2.2).curry 1, (F n k.2.2.2).curry 2, multiply k.1 k.2.2.1]) ?_
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  unfold multiply curry
  refine ⟨?_, ?_, ?_, ?_, ?_, (·.elim0)⟩ <;> efficient [h.call₂]

end QuantumLubyRackoff
