import Bridges.ThreeXors.Assumption
import ThreeXors.Statements.InFull

/-! # The positions as tuples and as one string

The proof gives the inverter the positions as one string, whose bits are those of the tuples in another order. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography Bridges
variable {k u M : ℕ}

theorem two_pow_log2 (u : ℕ) : 2 ^ (2 ^ u).log2 = 2 ^ u := by rw [Nat.log2_two_pow]

/-- The tuples and the outputs, as the string that the inverter reads. -/
def asString (p : Tuples (2 ^ u) M k × Str M) : Fin (M * (k * (2 ^ u).log2)) ⊕ Fin M → F2 := Sum.elim (tupleString p.1) p.2

theorem isProj_asString : IsProj (asString (k := k) (u := u) (M := M)) :=
  IsProj.pi (f := asString) fun
    | .inl z => (IsProj.apply z).comp ((isProj_tupleString (two_pow_log2 u)).comp IsProj.id.fst)
    | .inr i => (IsProj.apply i).comp IsProj.id.snd

/-- An inverter succeeds on the string just as often as on the tuples. -/
theorem inverts_rarely (P : Str k → F2) (A : (Fin (M * (k * (2 ^ u).log2)) ⊕ Fin M → F2) → Str (2 ^ u))
    (h : ((unif (Tuples (2 ^ u) M k)).ex fun T => (unif (Str (2 ^ u))).pr fun x =>
      localFunction P T (A (asString (T, localFunction P T x))) = localFunction P T x) ≤ 1 / 2) :
    prob (pairs (ThreeXors.bits _) (ThreeXors.bits (2 ^ u))) (fun (z, K) =>
      InFull.goldreich P u M z (A (Sum.elim z (InFull.goldreich P u M z K))) = InFull.goldreich P u M z K) ≤ 1 / 2 := by
  refine (((describes_bits _).pairs (describes_bits _)).prob_le_iff _ _).2 ?_
  rw [← law_bijective (tupleString_bijective (two_pow_log2 u)), show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
  refine le_of_eq_of_le (congrArg (unif (Tuples _ _ k)).ex (funext fun T => Law.pr_congr (unif (Str _)) fun x => ?_)) h
  exact iff_of_eq (congrArg (fun f : Str _ → Str _ => f (A (Sum.elim (tupleString T) (f x))) = f x)
    (funext (listOutputs_tupleString (two_pow_log2 u) P T)))

end ThreeXors.Paper
