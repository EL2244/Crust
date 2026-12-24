import WorstCaseEquivalence.Definitions
import WorstCaseEquivalence.Background.PolyTime

/-! The prime field of the codes, and the rational numbers. Both are written in binary. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity

/-- The integers modulo the prime `q`. Unlike those of `ZMod q`, its elements are written in binary. -/
def 𝔽 (q : ℕ) : Type := ZMod q

namespace 𝔽
variable {q : ℕ} [Fact q.Prime]

instance : Field (𝔽 q) := inferInstanceAs (Field (ZMod q))
instance : Fintype (𝔽 q) := inferInstanceAs (Fintype (ZMod q))
instance : DecidableEq (𝔽 q) := inferInstanceAs (DecidableEq (ZMod q))
instance : CharP (𝔽 q) q := inferInstanceAs (CharP (ZMod q) q)
instance : Coded (𝔽 q) := Binary.code (ZMod q)

/-- The representative in `{0, …, q - 1}`. -/
def val (x : 𝔽 q) : ℕ := ZMod.val (n := q) x

theorem val_lt (x : 𝔽 q) : x.val < q := ZMod.val_lt (n := q) x
@[simp] theorem cast_val (x : 𝔽 q) : (x.val : 𝔽 q) = x := ZMod.natCast_zmod_val (n := q) x
@[simp] theorem card : Fintype.card (𝔽 q) = q := ZMod.card q

end 𝔽

instance (K : GivenField) : Algebra (𝔽 K.q) K := inferInstanceAs (Algebra (ZMod K.q) (AdjoinRoot K.modulus))

scoped instance : Coded ℚ := Binary.code ℚ

variable {α : Type} {e : α → Tree} {q : α → ℕ} [∀ a, Fact (q a).Prime]

theorem pfield_primeField (hq : BTime e q) : PField e fun a => 𝔽 (q a) := PField.binaryCode hq

@[ptime] theorem btime_val {x : ∀ a, 𝔽 (q a)} (hx : PTime e x) : BTime e fun a => (x a).val := hx

theorem ptime_intCast_primeField {z : α → ℤ} (hq : BTime e q) (hz : BTime e z) : PTime e fun a => (z a : 𝔽 (q a)) :=
  BTime.intCastZMod hq hz

end WorstCaseEquivalence
