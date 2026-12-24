import Proof.Field.Products
import Proof.Field.Tactic
import NistP.Cert.Field.Cores521
/-! # P-521: the routines of code/c/field/portable.c -/
namespace HashToGroup.Field.P521
open NistP Isa NistP.Arith NistP.Shell NistP.Shell.P521

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

theorem p_eq : C.p = 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 := rfl
theorem castP {a b : Nat} (h : Cong 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 a b) : (a : C.F) = (b : C.F) := h.cast
theorem fe_add_of {r a b : List W} (h : Cong 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 (lv r) (lv a + lv b)) : fe r = fe a + fe b := by
  rw [fe, castP h, Nat.cast_add]; rfl
theorem fe_sub_of {r a b : List W} (h : Cong 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 (lv r + lv b) (lv a)) : fe r = fe a - fe b := by
  rw [eq_sub_iff_add_eq, fe, fe, ← Nat.cast_add, castP h]; rfl

/-- Unfolds formats and values down to words. -/
local macro "words" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [
  Below, bound, Can,
  Cls, p_eq, lv, wv, val, seg, bn, List.foldl, IsBytes, Mask, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
  Nat.reduceSub, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add, and_true, and_imp, BitVec.toNat_ofNat,
  Nat.reduceMod] $[$loc]?)

local macro "lin" : tactic => `(tactic| first | fn_mod | fn_le | lia | omega)

theorem fe_add_ok (F : Calls) (x i j) (ha : Cls i (sub x 0 9)) (hb : Cls j (sub x 9 9)) (h : i + j ≤ 63) :
    Cls (i + j) (sub (code.fastp521_fe_add_portable.eval F x) 0 9) ∧ fe (sub (code.fastp521_fe_add_portable.eval F x) 0 9) = fe (sub x 0 9) + fe (sub x 9 9) := by
  revert ha hb
  fn_intro
  intro ha hb
  fn_nat
  words at ha hb
  simp (disch := omega) only [Nat.mod_eq_of_lt] at *
  exact ⟨by words; omega, fe_add_of ⟨0, by words; omega⟩⟩

theorem fe_sub_ok (F : Calls) (x i) (ha : Cls i (sub x 0 9)) (hb : Cls 1 (sub x 9 9)) (h : i + 2 ≤ 63) :
    Cls (i + 2) (sub (code.fastp521_fe_sub_portable.eval F x) 0 9) ∧ fe (sub (code.fastp521_fe_sub_portable.eval F x) 0 9) = fe (sub x 0 9) - fe (sub x 9 9) := by
  have la := ha.mono (j := 61) (by omega)
  revert ha hb la
  fn_intro
  intro ha lb la
  words at la lb
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := la; obtain ⟨_, _, _, _, _, _, _, _, _⟩ := lb
  fn_nat
  exact ⟨by words at ha ⊢; omega, fe_sub_of (by clear ha; words; fn_mod)⟩

theorem fe_from_words_ok (F : Calls) (x) : Cls 1 (sub (code.fastp521_fe_from_words_portable.eval F x) 0 9) ∧
    lv (sub (code.fastp521_fe_from_words_portable.eval F x) 0 9) = wv (sub x 0 9) % 2 ^ 521 := by
  fn_intro
  fn_nat
  exact ⟨by words; omega, Cong.mod (by fn_mod) (by fn_le)⟩

theorem fe_tighten_ok (F : Calls) : FeTighten (code.fastp521_fe_tighten_portable.eval F) := by
  intro x
  fn_intro
  intro la
  words at la
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := la
  fn_nat
  refine ⟨?_, castP ?_⟩
  · words; omega
  · words; lin

theorem fe_to_words_ok (F : Calls) : FeToWords (code.fastp521_fe_to_words_portable.eval F) := by
  intro x
  fn_intro
  intro la
  words at la
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := la
  fn_nat
  all_goals refine ⟨?_, castP ?_⟩
  all_goals words
  all_goals first | fn_mod | lia

theorem words_from_bytes_ok (F : Calls) : WordsFromBytes (code.fastp521_words_from_bytes_portable.eval F) := by
  intro x hb
  rw [beNat_bytes, bn_eq hb]
  revert hb
  fn_intro
  intro hb
  byte_bounds hb
  fn_nat
  exact Lin.eq_of_dvd_zero (by fn_mod)

theorem words_to_bytes_ok (F : Calls) : WordsToBytes (code.fastp521_words_to_bytes_portable.eval F) := by
  intro x p h
  suffices h' : IsBytes (sub (code.fastp521_words_to_bytes_portable.eval F x) 0 66) ∧
      (p → bn' (sub (code.fastp521_words_to_bytes_portable.eval F x) 0 66) 0 = wv (sub x 0 9) % 256 ^ 66) ∧
      (¬ p → bn' (sub (code.fastp521_words_to_bytes_portable.eval F x) 0 66) 0 ≤ 0) from
    ⟨h'.1, fun w => bytes_eq (length_sub _ _ _) (by rw [bn_eq h'.1, h'.2.1 w]),
      fun w => by
        rw [← beBytes_zero]
        exact bytes_eq (length_sub _ _ _) (by rw [bn_eq h'.1, Nat.le_zero.1 (h'.2.2 w)])⟩
  rcases zero_of_mask h with ⟨w, h'⟩ | ⟨w, h'⟩
  all_goals
    clear h
    revert h'
    fn_intro
    intro h
    fn_nat
    refine ⟨?_, fun v => ?_, fun v => ?_⟩
  any_goals contradiction
  · words; bounds
  · exact Cong.mod (by fn_mod) (by fn_le)
  · words; bounds
  · fn_le

theorem fe_is_zero_ok (F : Calls)
    (h1 : FeToWords (F.fn code.fastp521_fe_to_words_portable.id)) :
    FeIsZero (code.fastp521_fe_is_zero_portable.eval F) := by
  intro x
  fn_intro
  intro ha
  fn_app h1
  obtain ⟨c1, c2⟩ := c ha
  rw [← c2, fw]
  refine Mask.congr ?_ ((ZMod.natCast_eq_zero_iff _ _).trans ⟨fun h => Nat.eq_zero_of_dvd_of_lt h c1, fun h => h ▸ Nat.dvd_zero _⟩).symm
  clear c c1 c2 ha
  fn_nat
  all_goals words
  all_goals lin

theorem fe_mul_ok (F : Calls) : FeMul (code.fastp521_fe_mul_portable.eval F) := by
  intro x ha hb
  obtain ⟨-, h1, h2⟩ := mul521 F x ⟨Side.words_of_upTo [(0, mag 8), (9, mag 8)]
    (by simpa using ⟨(cls_iff ..).1 ha, (cls_iff ..).1 hb⟩) (by decide +kernel), nothing, nothing, nothing⟩
  rw [Side.res_runs [(58, 0, 9)] (by decide +kernel), Side.res_runs [(58, 0, 9), (58, 9, 9)] (by decide +kernel)] at h2
  exact ⟨(cls_iff ..).2 (h1.upTo _ _ (by decide +kernel)), (List.cons.inj h2).1⟩

theorem fe_sqr_ok (F : Calls) : FeSqr (code.fastp521_fe_sqr_portable.eval F) := by
  intro x ha
  obtain ⟨-, h1, h2⟩ := sqr521 F x ⟨Side.words_of_upTo [(0, mag 8)]
    (by simpa using (cls_iff ..).1 ha) (by decide +kernel), nothing, nothing, nothing⟩
  rw [Side.res_runs [(58, 0, 9)] (by decide +kernel), Side.res_runs [(58, 0, 9)] (by decide +kernel)] at h2
  exact ⟨(cls_iff ..).2 (h1.upTo _ _ (by decide +kernel)), (List.cons.inj h2).1.trans (sq _).symm⟩

end HashToGroup.Field.P521
