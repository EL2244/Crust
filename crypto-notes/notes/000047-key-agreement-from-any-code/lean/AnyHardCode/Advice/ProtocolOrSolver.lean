import AnyHardCode.Advice.Monomial.Reduction
import AnyHardCode.Statements
import Shared.Cryptography.Pseudorandom.OracleCircuits

/-! # A secure protocol or a solver

`exists_descent` is Theorem 11.2 for groups of permutations, and `exists_reduction` reduces every efficient action of the masks
to that case. It remains to check the solver's answer, in case the two objects are not equivalent, and to add up the sizes. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Filter
open scoped RightActions

namespace Advice
variable {G X Q : Type} [Group G] [MulAction Gᵐᵒᵖ X]

open Classical in
/-- A proposed answer for the pair `p` is kept if it is right. -/
def checked (p : X × X) (g : G) : Option G := if p.1 <• g = p.2 then some g else none

theorem answers_checked {x : X} (f : X → G) (solves : ∀ g : G, x <• f (x <• g) = x <• g) (y : X) :
    Answers ⊤ x y (checked (x, y) (f y)) := by
  unfold checked
  split_ifs with right
  · exact ⟨trivial, right⟩
  · rintro g - rfl
    exact right (solves g)

variable [Bits G] [Bits X] [Faithful X] [Bits Q] {k s t w T : ℕ}

theorem hasCirc_checked (hX : EfficientAction G X k t) :
    HasCirc (fun p : (X × X) × G => checked p.1 p.2) (t + 3 * (k + len G + 2)) := by
  classical
  have present : IsProj (some : G → Option G) := fun | .inl _ => .inr ⟨1, rfl⟩ | .inr j => .inl ⟨j, rfl⟩
  have test := (hX.act.comp_proj (f := fun p : (X × X) × G => (p.1.1, p.2)) (by fun_prop)).decideEq
    (IsProj.id.fst.snd.hasCirc (s := 0))
  refine (test.ifThenElse ((present.comp IsProj.id.snd).hasCirc (s := 0)) ((IsProj.const none).hasCirc (s := 0))).mono ?_
  linarith [hX.short, len_option (X := G)]

/-- An oracle circuit that solves all short instances gives one that answers the search problem for all pairs. -/
theorem Reduction.exists_answers (R : Reduction G X w T) (hX : EfficientAction G X k t) {A : (Q → F2) → Str w → Str w}
    {D : Q → F2} (size : HasOracleCirc A s) (solved : ∀ i, Short Instance.setting i w → SolvedBy Instance.setting i (A D)) :
    ∃ B : (Q → F2) → X × X → Option G, (∀ x y, Answers ⊤ x y (B D (x, y))) ∧
      HasOracleCirc B (s + (2 * T + t + 3 * (k + len G + 2))) :=
  have propose := R.size_read.hasOracleCirc.comp (size.comp R.size_ask.hasOracleCirc)
  ⟨fun D p => checked p (R.read (A D (R.ask p))),
    fun x => answers_checked (fun y => R.read (A D (R.ask (x, y)))) (R.solves x _ (solved _ (R.short x))),
    (propose.share (hasCirc_checked hX).hasOracleCirc).mono (by omega)⟩

/-- A larger exponent pays for `ℓ` more gates, and for an eavesdropper of size `S` in place of each gate. -/
theorem size_le_pow {S ℓ C C' added : ℕ} (two : 2 ≤ S) (pos : 0 < ℓ) (few : added ≤ ℓ) (larger : C + 3 ≤ C') :
    ((S * ℓ) ^ C + added) * (S + 1) ≤ (S * ℓ) ^ C' := by
  have power : 0 < (S * ℓ) ^ C := by positivity
  have product : ℓ + 1 ≤ S * ℓ := by nlinarith
  calc _ ≤ (S * ℓ) ^ C * (S * ℓ) * (S * ℓ) ^ 2 := Nat.mul_le_mul (by nlinarith) (by nlinarith [Nat.le_mul_of_pos_right S pos])
    _ = (S * ℓ) ^ (C + 3) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) larger

end Advice

open Advice in
/-- **Theorem 11.2.** -/
theorem secure_protocol_or_solver : Statements.SecureProtocolOrSolver := by
  intro maroti babai
  obtain ⟨P, C₀, uniform, descent⟩ := exists_descent maroti babai Instance.efficient_setting
  refine ⟨P, uniform, fun F _ _ _ _ b => ?_⟩
  obtain ⟨q, quasi, reduction⟩ := exists_reduction F b
  have masks (n) : len (Mon F n) = n * (n * len F) := len_matrix.trans (by simp)
  -- The length `ℓ` exceeds the number of gates that we add, and is long enough for the descent.
  obtain ⟨C, larger, absorbs, longer⟩ := ((eventually_ge_atTop (C₀ + 3)).and <|
    (eventually_le_quasiPoly fun n => 2 * q n + quasiPoly b n + 3 * (n ^ b + n * (n * len F) + 2)).and
      (eventually_le_quasiPoly fun n => quasiPoly C₀ (q n))).exists
  use C
  filter_upwards [eventually_ge_atTop 4] with n four X _ _ _ hX S two ℓ long
  obtain ⟨w, wide, narrow, ⟨R⟩⟩ := reduction n X hX
  have log_pos : 0 < Nat.log 2 S := Nat.log_pos one_lt_two two
  have least : quasiPoly C n ≤ ℓ := (Nat.le_mul_of_pos_right _ (by positivity)).trans long
  have enough : quasiPoly C₀ w ≤ quasiPoly C n := le_trans (by unfold quasiPoly; gcongr) (longer n four)
  obtain ⟨everyPair, onePoint⟩ := descent w wide S two ℓ (le_trans (by gcongr; omega) long)
  have withEve := size_le_pow two ((quasiPoly_pos C n).trans_le least) ((absorbs n four).trans least) larger
  have alone := (Nat.le_mul_of_pos_right _ S.succ_pos).trans withEve
  refine ⟨fun m r _ D breaks => ?_, fun x => (onePoint _ (R.short x)).imp_right fun ⟨f, size, solved⟩ => ?_⟩
  · obtain ⟨A, size, solved⟩ := everyPair m r D breaks
    obtain ⟨B, answers, size⟩ := R.exists_answers hX size solved
    rw [masks] at size
    exact ⟨B, answers, size.mono alone, fun small => (size.hasCirc_fixed small).mono withEve⟩
  · have ask := R.size_ask.comp_proj ((IsProj.const x).prodMk IsProj.id)
    exact ⟨_, (R.size_read.comp (size.comp ask)).mono (by omega), R.solves x f solved⟩

end AnyHardCode
