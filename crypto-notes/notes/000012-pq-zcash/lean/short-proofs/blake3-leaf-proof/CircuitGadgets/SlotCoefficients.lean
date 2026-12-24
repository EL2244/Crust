import CircuitGadgets.GadgetConstants
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Glue
open TowerField GadgetData
variable {w : Nat → K}
noncomputable def pk (a b c : K) : FF := uu a + (yF * uu b + yF ^ 2 * uu c)
theorem pk1 (a b c) : uu a + (yF * uu b + yF ^ 2 * uu c) = pk a b c := rfl
theorem pk2 (a b c r) : uu a + (yF * uu b + (yF ^ 2 * uu c + r)) = pk a b c + r := by unfold pk; ring
theorem pk3 (d a b c) : uu d * uu a + (iF ⟨0#64, d, 0#64⟩ * uu b + iF ⟨0#64, 0#64, d⟩ * uu c) = uu d * pk a b c := by
  simp only [pk, iF, uu, iK_zero, map_zero]; ring
/-- eq(r_0..r_{n-1}, x), bit b of x against r_b -/
noncomputable def eqF (r : Nat → FF) (n x : Nat) : FF := ∏ b ∈ Finset.range n, if x / 2 ^ b % 2 = 1 then r b else 1 + r b
macro "erows" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" l:Lean.Parser.Tactic.location : tactic =>
  `(tactic| frows [$ts,*, eqF, pk1, pk2, pk3, Finset.prod_range_succ, Finset.prod_range_zero, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false, reduceIte, zero_ne_one, Nat.zero_div, Nat.zero_mod, Nat.div_one] $l)
theorem eqt_ok (h : Valid eqt_g w) : eqt_o.length = 5 ∧ ∀ x ∈ [0, 1, 2, 3, 4], ff w eqt_o x = eqF (ff w eqt_i) 3 x := by
  obtain ⟨h1, -, hm, -, -⟩ := h
  unfold one at h1
  refine ⟨rfl, ?_⟩
  erows [eqt_g, eqt_i, eqt_o, h1] at hm ⊢
  grind
theorem fld_ok (h : Valid fld_g w) : ff w fld_o 0 = ∑ x ∈ Finset.range 3, eqF (ff w fld_i) 3 x * ff w fld_i (3 + x) := by
  obtain ⟨h1, -, hm, -, -⟩ := h
  erows [fld_g, fld_i, fld_o] at hm ⊢
  grind
theorem eqp_ok (h : Valid eqp_g w) : ff w eqp_o 0 = ∏ b ∈ Finset.range 3, (1 + ff w eqp_i b + ff w eqp_i (3 + b)) ∧ ff w eqp_o 1 = eqF (ff w eqp_i) 3 5 ∧
    ∀ k ∈ [0, 1, 2, 3, 4], ff w eqp_o (2 + k) = ff w eqp_i 0 ^ k := by
  obtain ⟨h1, -, hm, -, -⟩ := h
  unfold one at h1
  erows [eqp_g, eqp_i, eqp_o, h1] at hm ⊢
  grind
theorem sol {a b c : FF} (h : a = b + c) : c = a + b := by grind
theorem mle_ok (h : Valid mle_g w) : ff w mle_o 0 = ∑ x ∈ Finset.range 11, eqF (ff w mle_i) 5 x * ff w mle_i (5 + x) := by
  obtain ⟨h1, -, hm, -, hd⟩ := h
  unfold one at h1
  erows [mle_g, mle_i, mle_o, h1] at hm hd ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hm
  obtain ⟨d1, d2⟩ := hd
  rw [sol a8, sol a7, ← d1, ← d2, ← a6, ← a5, ← a4, ← a3, ← a2, ← a1]
  clear a1 a2 a3 a4 a5 a6 a7 a8 d1 d2; grind
/-- slot coefficients for one plain lane: inputs alpha^0..8, mu^0..2, x_3..x_5 -/
theorem slot_ok (h : Valid slot_g w) : let i := ff w slot_i; let o := ff w slot_o; let e := eqF (fun b => i (12 + b)) 3
    o 0 = i 3 ∧ o 1 = i 4 ∧ o 2 = i 10 ∧ o 3 = i 5 ∧ o 8 = uu (kd dotW 0) * (i 11 * e 0) ∧
    ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7], o (16 + k) = uu (kd dotW k) * (i 6 * e k) ∧ o (24 + k) = i 7 * e k := by
  obtain ⟨h1, -, hm, -, -⟩ := h
  unfold one at h1
  erows [slot_g, slot_i, slot_o, h1, kd, dotW, true_and] at hm ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, hm⟩ := hm
  simp only [← a6, ← a5, ← a4, ← a3, ← a2, ← a1] at hm
  simp only [← hm]
  clear a1 a2 a3 a4 a5 a6 hm
  repeat' apply And.intro
  all_goals grind
attribute [local irreducible] IsH in
/-- with both selector bits set, all three children equal cur -/
theorem node_both (h : Valid node_g w) (b1 : kv w node_i 5 = 1#64) (b2 : kv w node_i 6 = 1#64) :
    IsH (kv w node_i 4) (kvs w node_i 0 4) (kvs w node_i 0 4 ++ kvs w node_i 0 4) (kvs w node_o 0 4) := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  rows [node_i, node_o, List.cons_append, List.nil_append] at b1 b2 ⊢
  rows [node_g, h1, b1, b2] at hg
  obtain ⟨a, s1, s2, s3, s4, s5, s6⟩ := blkH 0x7f00001b00000040#64 (hb 65 (by decide) (by decide)) (by grind) (by decide)
  have := s1 (by decide); have := s2 (by decide); have := s3 (by decide); have := s4 (by decide); have := s5 (by decide); have := s6 (by decide)
  clear s1 s2 s3 s4 s5 s6; grind
/-- iK is onto: every field element is the image of a word -/
theorem iK_surj : Function.Surjective iK := by
  intro a
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C c => fin_cases c
             · exact ⟨0#64, by rw [iK_zero]; exact (map_zero _).symm.trans (congrArg _ Polynomial.C_0.symm)⟩
             · exact ⟨1#64, by rw [iK_one]; exact (map_one _).symm.trans (congrArg _ Polynomial.C_1.symm)⟩
    | add p q hp hq => obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; exact ⟨a ^^^ b, by rw [iK_xor, ha, hb, map_add]⟩
    | monomial n c h =>
      obtain ⟨a, ha⟩ := h
      exact ⟨kmul a 2#64, by rw [iK_mul, ha, pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, AdjoinRoot.mk_X]; congr 1; exact io_two _⟩
theorem publish_eq : publish_g.mul = pop_g.mul ∧ publish_g.lin = pop_g.lin ∧ publish_g.dot = pop_g.dot ∧ publish_i = pop_i := ⟨rfl, rfl, rfl, rfl⟩
end Glue
