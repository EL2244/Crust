import Proof.Field.Products
import Proof.Field.Tactic
import NistP.Cert.Field.Cores384
/-! # P-384: the routines of code/c/field/portable.c -/
namespace HashToGroup.Field.P384
open NistP Isa NistP.Arith NistP.Shell NistP.Shell.P384

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

theorem p_eq : C.p = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 := rfl
theorem castP {a b : Nat} (h : Cong 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 a b) : (a : C.F) = (b : C.F) := h.cast
theorem fe_add_of {r a b : List W} (h : Cong 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 (lv r) (lv a + lv b)) : fe r = fe a + fe b := by
  rw [fe, castP h, Nat.cast_add]; rfl
theorem fe_sub_of {r a b : List W} (h : Cong 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 (lv r + lv b) (lv a)) : fe r = fe a - fe b := by
  rw [eq_sub_iff_add_eq, fe, fe, ← Nat.cast_add, castP h]; rfl

/-- Unfolds formats and values down to words. -/
local macro "words" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [
  Can, Nat.le_refl, Nat.reduceLeDiff, forall_const, IsEmpty.forall_iff,
  Cls, p_eq, lv, wv, val, seg, bn, List.foldl, IsBytes, Mask, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
  Nat.reduceSub, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add, and_true, and_imp, BitVec.toNat_ofNat,
  Nat.reduceMod] $[$loc]?)

local macro "lin" : tactic => `(tactic| first | fn_mod | fn_le | lia | omega)

theorem fe_add_ok (F : Calls) : FeAdd (code.fastp384_fe_add_portable.eval F) := by
  intro x
  fn_intro
  intro ha hb
  words at ha hb
  fn_nat
  · have c : (σ 35).toNat ≤ (σ 23).toNat := by clear * - n36 s36 b23 b35; omega
    clear n36
    have d : (σ 23).toNat < (σ 35).toNat + 1 := by linarith
    have e : (σ 23).toNat = (σ 35).toNat := by clear * - c d; omega
    exact ⟨by words; linarith, fe_add_of ⟨-1, by words; push_cast; zify at *; linarith⟩⟩
  · have c : (σ 23).toNat = 0 ∧ (σ 35).toNat = 1 := by clear * - n36 s36 b23 b35; omega
    clear n36
    exact ⟨by words; linarith, fe_add_of ⟨0, by words; push_cast; zify at *; linarith⟩⟩

theorem fe_sub_ok (F : Calls) : FeSub (code.fastp384_fe_sub_portable.eval F) := by
  intro x
  fn_intro
  intro ha hb
  words at ha hb
  fn_nat
  · fn_carries [ha, hb]
    exact ⟨by words; fn_le [ha, hb], fe_sub_of (by words; fn_mod [ha, hb])⟩
  · obtain ⟨q, c, d⟩ : ∃ q, (σ 38).toNat + 2 ^ 64 * q = (σ 22).toNat + (σ 24).toNat + (σ 37).toNat ∧ q ≤ 1 :=
      ⟨((σ 22).toNat + (σ 24).toNat + (σ 37).toNat) / 2 ^ 64, by clear * - n38 b22 b24 b37; omega⟩
    clear n38
    obtain rfl : 1 = q := d.antisymm' (show 0 < q by linarith)
    exact ⟨by words; linarith, fe_sub_of ⟨1, by words; push_cast; zify at *; linarith⟩⟩

theorem fe_tighten_words (F : Calls) : FeToWords (code.fastp384_fe_tighten_portable.eval F) := by
  intro x
  fn_intro
  intro _
  fn_nat
  all_goals refine ⟨?_, castP ?_⟩
  all_goals words
  all_goals lin

theorem fe_tighten_ok (F : Calls) : FeTightenWords (code.fastp384_fe_tighten_portable.eval F) := fun x h =>
  ⟨fun _ => (fe_tighten_words F x h).1, (fe_tighten_words F x h).2, fe_tighten_words F x h⟩

theorem fe_from_words_ok (F : Calls) : FeFromWords (code.fastp384_fe_from_words_portable.eval F) := by
  intro x
  fn_intro
  exact ⟨fun h => absurd h (by decide), fun h => ⟨h, rfl⟩⟩

theorem words_from_bytes_ok (F : Calls) : WordsFromBytes (code.fastp384_words_from_bytes_portable.eval F) := by
  intro x hb
  rw [beNat_bytes, bn_eq hb]
  revert hb
  fn_intro
  intro hb
  byte_bounds hb
  fn_nat
  exact Lin.eq_of_dvd_zero (by fn_mod)

theorem words_to_bytes_ok (F : Calls) : WordsToBytes (code.fastp384_words_to_bytes_portable.eval F) := by
  intro x p h
  suffices h' : IsBytes (sub (code.fastp384_words_to_bytes_portable.eval F x) 0 48) ∧
      (p → bn' (sub (code.fastp384_words_to_bytes_portable.eval F x) 0 48) 0 = wv (sub x 0 6) % 256 ^ 48) ∧
      (¬ p → bn' (sub (code.fastp384_words_to_bytes_portable.eval F x) 0 48) 0 ≤ 0) from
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
    (h1 : FeTightenWords (F.fn code.fastp384_fe_tighten_portable.id)) :
    FeIsZero (code.fastp384_fe_is_zero_portable.eval F) := by
  intro x
  fn_intro
  intro ha
  fn_app h1
  obtain ⟨-, -, c1, c2⟩ := c ha
  rw [← c2, fw]
  refine Mask.congr ?_ ((ZMod.natCast_eq_zero_iff _ _).trans ⟨fun h => Nat.eq_zero_of_dvd_of_lt h c1, fun h => h ▸ Nat.dvd_zero _⟩).symm
  clear c c1 c2 ha
  fn_nat
  all_goals words
  all_goals lin

theorem cls_of_sum {rs : Ranges} {l : List (Fe × Rng)} {y : List W}
    (h : ∀ e ∈ l, e.2.lo ≤ e.1.val rs y ∧ e.1.val rs y ≤ e.2.hi)
    (hc : sumRuns rs l [(64, 0, 6, ⟨0, C.p - 1⟩)] = true) : Cls 1 (sub y 0 6) := by
  have := ((sum_runs _ hc).1 h _ (List.mem_singleton_self _)).2
  intro _; unfold lv; simp only at this; omega

theorem fe_mul_ok (F : Calls) : FeMul (code.fastp384_fe_mul_portable.eval F) := by
  intro x _ _
  obtain ⟨-, h1, h2⟩ := mul384 F x ⟨nothing, nothing, nothing, nothing⟩
  rw [Side.res_runs [(64, 0, 6)] (by decide +kernel), Side.res_runs [(64, 0, 6), (64, 6, 6)] (by decide +kernel)] at h2
  exact ⟨cls_of_sum h1.2.1 (by decide +kernel), (List.cons.inj h2).1⟩

theorem fe_sqr_ok (F : Calls) : FeSqr (code.fastp384_fe_sqr_portable.eval F) := by
  intro x _
  obtain ⟨-, h1, h2⟩ := sqr384 F x ⟨nothing, nothing, nothing, nothing⟩
  rw [Side.res_runs [(64, 0, 6)] (by decide +kernel), Side.res_runs [(64, 0, 6)] (by decide +kernel)] at h2
  exact ⟨cls_of_sum h1.2.1 (by decide +kernel), (List.cons.inj h2).1.trans (sq _).symm⟩

end HashToGroup.Field.P384
