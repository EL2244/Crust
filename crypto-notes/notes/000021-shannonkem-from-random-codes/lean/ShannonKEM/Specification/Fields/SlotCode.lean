import ShannonKEM.DecryptionFailures.Steps.BlockModel
import ShannonKEM.Specification.DecoderCircuit.SortingSymbols
import ShannonKEM.Specification.Fields.MinimumDistance
/-! This file proves the facts about finite fields that the message code needs. If the arithmetic
has no zero divisors, then few pairs of symbols select the same slots in a given set of components
(`mds`), and the product of a nonzero symbol and a random multiplier is nearly uniform (`mult`). -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon
variable {h u b p G : ℕ}
namespace Fields
theorem cn_into {α β : Type} [Finite β] {P : α → Prop} (f : α → β) (i : ∀ a a', P a → P a' → f a = f a' → a = a') : cn P ≤ Nat.card β :=
  Rat.natCast_le_natCast.1 (cast_card_le (α := Subtype P) (fun a => f a.1) fun a a' e => Subtype.ext (i _ _ a.2 a'.2 e))
/-- Leading coefficients that are zero may be dropped. -/
theorem ev_cut (x : ℕ) : ∀ (k m : ℕ) (f : ℕ → Symbol b), m ≤ k → (∀ d, m ≤ d → f d = 0) → (ReedSolomon.evalAt p x fun j : Fin k => f j) = ReedSolomon.evalAt p x fun j : Fin m => f j := fun k m f le zero => element_injective p <| by
  rw [element_evalAt, element_evalAt,
    ← Finset.sum_range fun j => element p (f j) * element p (symbolOf x) ^ j,
    ← Finset.sum_range fun j => element p (f j) * element p (symbolOf x) ^ j]
  exact Finset.eventually_constant_sum (fun d hd => by simp [zero d hd]) le
/-- This is bit `i` of the pair of symbols `r`, where the `u` bits of the second symbol come
first. -/
def nth (r : Num h u) (i : ℕ) : Bit := if i < u then bitAt r.2 i else bitAt r.1 (i - u)
theorem nth_out (r : Num h u) {i : ℕ} (l : h + u ≤ i) : nth r i = 0 := by rw [nth, ite_eq_right (by omega), bitAt, dite_eq_right (by omega)]
/-- The function `evN` evaluates a polynomial, and `pointN` below computes the evaluation points.
Both represent symbols by natural numbers. -/
def evN (h p x : ℕ) : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, c => NoiseLaw.force (evN h p x fun j => c j.succ) fun z => c 0 ^^^ mulN h p h x z
theorem of_ev (x : ℕ) : ∀ {k : ℕ} (c : Fin k → ℕ), (symbolOf (evN h p x c) : Symbol h) = ReedSolomon.evalAt p x fun j => symbolOf (c j)
  | 0, _ => of_nil.trans (evalAt_zero ..).symm
  | k + 1, c => by rw [evN, NoiseLaw.force_eq, of_xor, of_mul, of_ev x, evalAt_succ]
def pointN (L : Level) (i : ℕ) : ℕ := evN L.h L.poly L.w (fun j : Fin 5 => if i.testBit j then 1 else 0) % 2 ^ L.h
/-- The evaluation points can be computed on numbers, as the kernel does. -/
theorem point_eq (L : Level) : L.point = pointN L := funext fun i => (Numerals.eq_val (Nat.mod_lt _ (Nat.two_pow_pos _)) ((of_mod _).trans ((of_ev ..).trans (congrArg _ (funext fun j => funext fun x => by
  cases i.testBit j <;> simp [symbolOf, Nat.testBit_one_eq_true_iff_self_eq_zero]))))).symm
end Fields
open Fields
/-- The slots of an inner block are values of one quadratic polynomial, so each component in which the
pair has to select slot 0 takes away `b` bits of its freedom. -/
theorem mds (q : Whole b p) (hG : G < 2 ^ b) (l : h + u ≤ 3 * b) : Mds fun (c : Fin G) (r : Num h u) => slot b p r.1 r.2 c where
  add c r r' := by
    simp only [slot, ← ReedSolomon.ev_add, bit_add]
    exact congrArg _ (funext fun d => funext fun x => by simp only [Pi.add_apply]; split <;> rfl)
  few Z := by
    refine Nat.le_trans (cn_into (β := Symbol (h + u - b * cn Z)) (fun r i => nth r (b * cn Z + i)) fun r r' z z' e => ?_) (by simp)
    have hi (i) (w : b * min (cn Z) 3 ≤ i) : nth r i = nth r' i := by
      rw [← Nat.mul_min_mul_left] at w
      by_cases o : h + u ≤ i
      · rw [nth_out r o, nth_out r' o]
      · simpa only [show b * cn Z + (i - b * cn Z) = i by omega] using congrFun e ⟨i - b * cn Z, by omega⟩
    let f (d : ℕ) : Symbol b :=
      (fun x : Fin b => nth r (b * d + x)) + fun x : Fin b => nth r' (b * d + x)
    have cut (x) := ev_cut (p := p) x 3 (min (cn Z) 3) f (by omega) fun d w => funext fun x =>
      (congrArg (· + _) (hi (b * d + x) (Nat.le_add_right_of_le (Nat.mul_le_mul_left b w)))).trans (CharTwo.add_self_eq_zero _)
    have lo := ReedSolomon.roots (x := fun i : Fin (G + 1) => i) q ⟨fun i => Nat.lt_of_lt_of_le i.2 hG, fun _ _ => Fin.ext⟩ (fun j : Fin (min (cn Z) 3) => f j) (Fin.cases False Z) (by rw [cn_succ]; exact Nat.le_add_right_of_le (Nat.min_le_left ..))
      (Fin.cases False.elim fun c w => (cut _).symm.trans ((ReedSolomon.ev_add _ _ _).trans ((congrArg₂ (· + ·) (z c w) (z' c w)).trans (add_self _))))
    have all (i) : nth r i = nth r' i := (Nat.lt_or_ge i _).elim (fun w => by
      simpa only [Nat.div_add_mod] using congrFun (eq_of (congrFun lo ⟨i / b, Nat.div_lt_of_lt_mul w⟩)) ⟨i % b, Nat.mod_lt _ (Nat.pos_of_lt_mul_right w)⟩) (hi i)
    exact Prod.ext (funext fun i => by simpa [nth, bitAt, show ¬ u + i < u by omega] using all (u + i)) (funext fun i => by simpa [nth, bitAt] using all i)
/-- A multiplier chosen by 32 uniform bits maps a nonzero symbol to a nearly uniform nonzero one. -/
theorem mult (L : Level) (l : 5 ≤ L.h) (_ : L.h ≤ 32) (w : Whole L.h L.poly) : Mult fun g => times L (ReedSolomon.val g) := by
  have lt (g : ℕ) : 1 + g % (2 ^ L.h - 1) < 2 ^ L.h := by
    have := @Nat.lt_two_pow_self L.h
    have := Nat.mod_lt g (show 0 < 2 ^ L.h - 1 by omega); omega
  refine ⟨fun _ _ _ => by simp only [times, mul_eq_shiftAndAdd, mul_ad],
    fun _ a zero => w _ a (by omega) (lt _) ((mul_eq_shiftAndAdd ..).symm.trans zero),
    fun a a' n => Nat.le_trans (cn_into (β := Fin (2 ^ 32 / (2 ^ L.h - 1) + 1))
    (fun g => ⟨ReedSolomon.val g / (2 ^ L.h - 1), Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (Numerals.val_lt g)))⟩) fun g g' e e' d => ?_) (Nat.le_of_eq (Nat.card_fin _))⟩
  have := AdjoinRoot.isDomain_of_prime (w.prime (by omega))
  have same := congrArg (element L.poly) (e.trans e'.symm)
  simp only [times, element_mul] at same
  have m := Nat.add_left_cancel <| Numerals.of_inj (lt _) (lt _) <| element_injective _ <|
    mul_right_cancel₀ ((map_ne_zero_iff _ (element_injective _)).2 n) same
  rw [← Numerals.of_val g, ← Nat.div_add_mod (ReedSolomon.val g) (2 ^ L.h - 1), m, Fin.mk.inj d, Nat.div_add_mod, Numerals.of_val]
/-- The sizes of a message code are in range, its evaluation points are distinct, and its three moduli
give fields. -/
def MessageCode.Fit (C : MessageCode) : Prop := (C.G < 2 ^ C.b ∧ C.l ≤ 128 ∧ 5 ≤ C.first.h ∧ 5 ≤ C.second.h ∧ C.first.h + C.second.h ≤ 32 ∧ C.first.h + C.second.h ≤ 3 * C.b) ∧
  (C.first.Apart C.n ∧ C.second.Apart C.n) ∧ Whole C.first.h C.first.poly ∧ Whole C.second.h C.second.poly ∧ Whole C.b C.p
end ShannonKEM.Slots
