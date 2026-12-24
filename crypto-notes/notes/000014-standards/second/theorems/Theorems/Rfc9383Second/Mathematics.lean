import Theorems.Rfc9382Second.Mathematics
import Standards.Rfc9383Second

/-! SPAKE2+ in Mathlib's groups. -/
namespace Standards.Rfc9383Second
open Rfc9382Second Rfc9382Second.Process
variable {G R : Type}

theorem leastOutput_eq (p k : ℕ) : leastOutput p k = 2 * (⌈Real.logb 2 p⌉₊ + k) := by rw [leastOutput, Sec1.clog2_eq]

theorem leastOutput_P256 : leastOutput Sp800186.P256.n 64 = 640 := by decide +kernel

/-- For halves of whole bytes. -/
theorem scalars_append (S : Setting G) {n : ℕ} (w0s w1s : Vector Byte n) (h) :
    scalars S (w0s ++ w1s) h = (natOfBytesBE w0s mod S.p, natOfBytesBE w1s mod S.p) := by
  have base : 16 ^ (n + n) = 2 ^ (8 * n) := by rw [show 16 = 2 ^ 4 from rfl, ← pow_mul]; ring_nf
  have e : natOfBytesBE (w0s.toList ++ w1s) = natOfBytesBE w1s + 2 ^ (8 * n) * natOfBytesBE w0s := by
    simp [natOfBytesBE, Rfc8032.natOfBytesLE_append]
  have lt : natOfBytesBE w1s < 2 ^ (8 * n) := Sec1.octetsToInteger_lt w1s
  simp only [scalars, Vector.toList_append, base, e, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt lt),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, zero_add]
  rfl

section
variable [AddCommGroup G] [DecidableEq G] {S : Setting G} (s : Shared S) {n k : ℕ} (F : Primitives n k)

/-- The elements that are accepted are those of order `p`. -/
theorem accept_iff (h : S.Lawful) (cofactor : ¬S.p ∣ S.h) {m X} :
    accept S m = some X ↔ S.encode X = m ∧ addOrderOf X = S.p := by
  have := Fact.mk h.prime
  simp only [accept, Option.filter_eq_some_iff, h.decode_iff, decide_eq_true_eq, and_congr_right_iff]
  refine fun _ => ⟨fun ⟨a, b⟩ => addOrderOf_eq_prime a (by rintro rfl; simp at b), fun e => ?_⟩
  rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, ← addOrderOf_dvd_iff_nsmul_eq_zero, e]
  exact ⟨dvd_rfl, cofactor⟩

omit [DecidableEq G]

theorem Shared.proverValues_eq (w1 x Y) : s.proverValues w1 x Y =
    ((S.h * x.val) • (Y - s.w0.val • s.element Verifier), (S.h * w1.val) • (Y - s.w0.val • s.element Verifier)) := by
  simp only [proverValues, unmasked, smul_smul, mul_comm]

theorem Shared.verifierValues_eq (L y X) :
    s.verifierValues L y X = ((S.h * y.val) • (X - s.w0.val • s.element Prover), (S.h * y.val) • L) := by
  simp only [verifierValues, unmasked, smul_smul, mul_comm]

theorem Shared.proverValues_share (w1 x y) : s.proverValues w1 x (s.share Verifier y) =
    ((S.h * x.val * y.val) • S.P, (S.h * w1.val * y.val) • S.P) := by
  simp only [proverValues_eq, share, add_sub_cancel_right, smul_smul]

theorem Shared.verifierValues_share (w1 x y) :
    s.verifierValues (L S w1) y (s.share Prover x) = s.proverValues w1 x (s.share Verifier y) := by
  rw [proverValues_share]; simp only [verifierValues_eq, share, L, add_sub_cancel_right, smul_smul, mul_right_comm]

variable [DecidableEq G]

theorem Shared.exchange (h : S.Lawful) (cofactor : ¬S.p ∣ S.h) {w1 x y cP cV K}
    (hX : addOrderOf (s.share Prover x) = S.p) (hY : addOrderOf (s.share Verifier y) = S.p)
    (e : s.secrets F (s.share Prover x) (s.share Verifier y) (s.proverValues w1 x (s.share Verifier y)) =
      some (cP, cV, K)) :
    Exchange (s.prover F w1 x) (s.verifier F (L S w1) y) K K := by
  simp only [prover, verifier]; steps
  refine .right ?_; simp only [(accept_iff h cofactor).2 ⟨rfl, hX⟩]; steps
  refine .left ?_; simp only [(accept_iff h cofactor).2 ⟨rfl, hY⟩]; steps
  simp only [s.verifierValues_share, e]; steps
  refine .left ?_; steps
  refine .right ?_; steps
  exact .complete

end

/-! ## Coordinates -/

variable [AddCommGroup G] [DecidableEq G] [Zero R] [Add R] [Sub R] [SMul ℕ R] [DecidableEq R]
  {S : Setting R} {f : G → R} {P : G}

abbrev Shared.push (s : Shared (S.pull f P)) : Shared S := {s with element := fun r => f (s.element r)}

variable (c : S.Coordinates f P) (s : Shared (S.pull f P)) {n k : ℕ} (F : Primitives n k)
include c

theorem accept_push (m) : accept S m = (accept (S.pull f P) m).map f := by
  rw [accept, accept, c.decode]
  cases (S.pull f P).decode m <;>
    simp [Option.filter_some, ← c.smul, ← c.zero, c.injective.eq_iff, apply_ite (Option.map f)]

omit [DecidableEq G] [DecidableEq R] in
theorem Shared.share_push (r x) : s.push.share r x = f (s.share r x) := by simp [share, c.add, c.smul, c.base]

/-- Parties that compute with coordinates behave as those that compute in the group. -/
theorem Shared.prover_push (w1 x) : s.push.prover F w1 x = s.prover F w1 x := by
  simp only [prover, bind, accept_push c, orAbort_map, share_push c, proverValues, unmasked, ← c.smul, ← c.sub]; rfl

theorem Shared.verifier_push (L y) : s.push.verifier F (f L) y = s.verifier F L y := by
  simp only [verifier, bind, accept_push c, orAbort_map, share_push c, verifierValues, unmasked, ← c.smul, ← c.sub]; rfl

end Standards.Rfc9383Second
