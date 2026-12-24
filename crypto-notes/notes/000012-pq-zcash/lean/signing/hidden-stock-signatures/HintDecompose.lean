import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.SplitIfs
import Words.Rounding
namespace HiddenSigRelation
open Words.Rounding
export Words.Rounding (modpm decompose useHint)
notation "qq" => (8380417 : Int)
notation "g2" => (261888 : Int)
theorem consts : g2 = (qq - 1) / 32 ∧ (qq - 1) / (2 * g2) = 16 ∧ 2 * g2 = 523776 := by decide

theorem dec_spec (r : Int) :
    0 ≤ (decompose r).1 ∧ (decompose r).1 < 16 ∧ (decompose r).2 ≤ g2 ∧
    ((r % qq = 523776 * (decompose r).1 + (decompose r).2 ∧ -g2 < (decompose r).2) ∨
     ((decompose r).1 = 0 ∧ r % qq = (decompose r).2 + qq ∧ -g2 ≤ (decompose r).2)) := by
  have h0 : 0 ≤ r % qq := Int.emod_nonneg _ (by decide)
  have h1 : r % qq < qq := Int.emod_lt_of_pos _ (by decide)
  rw [decompose_eq_fast]
  unfold Fast.decompose Fast.modpm
  generalize r % qq = s at *
  split_ifs <;> dsimp only <;> omega

/-- the centred residue of 16 r modulo q is 16 r0 - r1, where (r1, r0) = Decompose r. -/
theorem hint_reduction (r : Int) : modpm (16 * r) 8380417 = 16 * (decompose r).2 - (decompose r).1 := by
  have h := dec_spec r
  generalize (decompose r).1 = a at *
  generalize (decompose r).2 = b at *
  rw [modpm_eq, Fast.modpm]
  split_ifs <;> omega

theorem hint_reduction_formula (h : Bool) (r : Int) :
    useHint h r = (-(modpm (16 * r) 8380417) +
      (if h = true then (if modpm (16 * r) 8380417 > 0 then 1 else -1) else 0)) % 16 := by
  rw [hint_reduction]
  have hs := dec_spec r
  rw [useHint_eq_fast]
  unfold Fast.useHint
  generalize (decompose r).1 = a at *
  generalize (decompose r).2 = b at *
  cases h <;> simp only [Bool.false_eq_true, false_and, true_and, ite_false, ite_true] <;> (try split_ifs) <;> omega

def ia (w : Int) : Int := if w = 0 then 1 else 0
def ib (w : Int) : Int := if w = 15 then 1 else 0
def Wide (w e : Int) : Prop := -(2 * g2) + 1 - ia w ≤ e ∧ e ≤ 2 * g2 + ib w
def Narrow (w e : Int) : Prop := -g2 + 1 - ia w ≤ e ∧ e ≤ g2
instance (w e : Int) : Decidable (Narrow w e) := by unfold Narrow; infer_instance
/-- (w,e) represents r. -/
def Rep (r w e : Int) : Prop :=
  0 ≤ w ∧ w < 16 ∧ -4190208 ≤ e ∧ e ≤ 4190208 ∧ (r - (2 * g2 * w + e)) % qq = 0

theorem rep_cases {r w e : Int} (H : Rep r w e) :
    r % qq = 523776 * w + e ∨ r % qq = 523776 * w + e + qq ∨ r % qq = 523776 * w + e - qq := by
  unfold Rep at H; omega

theorem hint_reduction_false {r w e : Int} (H : Rep r w e) : useHint false r = w ↔ Narrow w e := by
  have hs := dec_spec r
  have hc := rep_cases H
  have h0 : 0 ≤ r % qq := Int.emod_nonneg _ (by decide)
  have h1 : r % qq < qq := Int.emod_lt_of_pos _ (by decide)
  obtain ⟨w0, w1, e0, e1, -⟩ := H
  rw [useHint_eq_fast]
  unfold Fast.useHint Narrow ia
  generalize (decompose r).1 = a at *
  generalize (decompose r).2 = b at *
  generalize r % qq = s at *
  simp only [Bool.false_eq_true, false_and, ite_false]
  split_ifs <;> omega

theorem hint_reduction_true {r w e : Int} (H : Rep r w e) :
    useHint true r = w ↔ (Wide w e ∧ ¬ Narrow w e) := by
  have hs := dec_spec r
  have hc := rep_cases H
  have h0 : 0 ≤ r % qq := Int.emod_nonneg _ (by decide)
  have h1 : r % qq < qq := Int.emod_lt_of_pos _ (by decide)
  obtain ⟨w0, w1, e0, e1, -⟩ := H
  rw [useHint_eq_fast]
  unfold Fast.useHint Wide Narrow ia ib
  generalize (decompose r).1 = a at *
  generalize (decompose r).2 = b at *
  generalize r % qq = s at *
  simp only [ite_true]
  split_ifs <;> omega

theorem narrow_wide {w e : Int} (h : Narrow w e) : Wide w e := by
  unfold Wide Narrow ia ib at *; split_ifs at * <;> omega

theorem hint_reduction_wide_iff {r w e : Int} (H : Rep r w e) : (∃ h, useHint h r = w) ↔ Wide w e := by
  constructor
  · rintro ⟨h, hh⟩
    cases h
    · exact narrow_wide ((hint_reduction_false H).1 hh)
    · exact ((hint_reduction_true H).1 hh).1
  · intro hw
    by_cases hn : Narrow w e
    · exact ⟨false, (hint_reduction_false H).2 hn⟩
    · exact ⟨true, (hint_reduction_true H).2 ⟨hw, hn⟩⟩

theorem hint_unique {r w e : Int} (H : Rep r w e) {h : Bool} (hh : useHint h r = w) :
    h = decide (¬ Narrow w e) := by
  cases h
  · simp [(hint_reduction_false H).1 hh]
  · simp [((hint_reduction_true H).1 hh).2]

/-- Wide alone gives |e| < q/2: a circuit needs no other range check on e. -/
theorem rep_of_wide {r w e : Int} (w0 : 0 ≤ w) (w1 : w < 16) (hw : Wide w e)
    (hc : (r - (2 * g2 * w + e)) % qq = 0) : Rep r w e := by
  refine ⟨w0, w1, ?_, ?_, hc⟩ <;> (unfold Wide ia ib at hw; split_ifs at hw <;> omega)

/-- corner-free intervals are inside the exact ones. -/
theorem cornerfree (w e : Int) :
    ((-(2 * g2) < e ∧ e ≤ 2 * g2) → Wide w e) ∧ ((-g2 < e ∧ e ≤ g2) → Narrow w e) := by
  unfold Wide Narrow ia ib; split_ifs <;> omega

/-- The integer E of a pair (r, h). -/
def toE (h : Bool) (r : Int) : Int :=
  modpm (16 * r) 8380417 + if h = true then (if modpm (16 * r) 8380417 > 0 then -qq else qq) else 0
/-- Lemma 3(a): E lies in (-q, q], is congruent to 16 r and is large exactly if h = 1, it is the only such integer, and it gives UseHint. -/
theorem toE_spec (h : Bool) (r E : Int) :
    (E = toE h r ↔ -qq < E ∧ E ≤ qq ∧ (16 * r - E) % qq = 0 ∧ (h = true ↔ (E > 4190208 ∨ E < -4190208))) ∧
    useHint h r = (-toE h r) % 16 := by
  rw [hint_reduction_formula, toE]
  have hv : -4190208 ≤ modpm (16 * r) 8380417 ∧ modpm (16 * r) 8380417 ≤ 4190208 ∧
      (16 * r - modpm (16 * r) 8380417) % qq = 0 := by rw [modpm_eq, Fast.modpm]; split_ifs <;> omega
  generalize modpm (16 * r) 8380417 = v at *
  have key : -qq < E → E ≤ qq → (16 * r - E) % qq = 0 → E = v ∨ E = v - qq ∨ E = v + qq := by omega
  refine ⟨⟨fun e => ?_, fun ⟨a, b, c, d⟩ => ?_⟩, ?_⟩
  · clear key
    cases h <;> simp only [Bool.false_eq_true, ite_false, ite_true, false_iff, true_iff] at * <;> (try split_ifs at e) <;> omega
  · have := key a b c
    obtain ⟨v0, v1, -⟩ := hv
    clear key c
    cases h <;> simp only [Bool.false_eq_true, ite_false, ite_true, false_iff, true_iff] at * <;> (try split_ifs) <;> omega
  · clear key hv
    cases h <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (try split_ifs) <;> omega
/-- Every E in (-q, q] comes from some pair. -/
theorem toE_onto {E : Int} (a : -qq < E) (b : E ≤ qq) : ∃ h r, E = toE h r :=
  ⟨decide (E > 4190208 ∨ E < -4190208), -523776 * E, (toE_spec _ _ E).1.2 ⟨a, b, by omega, decide_eq_true_iff⟩⟩

/-- E = 16 e - w translates the intervals. -/
theorem E_intervals {w e : Int} (w0 : 0 ≤ w) (w1 : w < 16) :
    (Wide w e ↔ (-qq < 16 * e - w ∧ 16 * e - w ≤ qq)) ∧
    (Narrow w e ↔ (-4190208 ≤ 16 * e - w ∧ 16 * e - w ≤ 4190208)) := by
  unfold Wide Narrow ia ib; split_ifs <;> omega

def bi (b : Bool) : Int := if b = true then 1 else 0
/-- AND-free sub-relation. -/
def Sub (e : Int) (f : Bool) : Prop :=
  ∃ (u : Int) (p n : Bool), -g2 < u ∧ u ≤ g2 ∧ e = u + g2 * (bi p - bi n) ∧ f = xor p n
theorem sub_sound {e : Int} {f : Bool} (w : Int) (H : Sub e f) :
    Wide w e ∧ (f = false → Narrow w e) := by
  obtain ⟨u, p, n, u0, u1, rfl, rfl⟩ := H
  refine ⟨(cornerfree w _).1 ?_, fun hf => (cornerfree w _).2 ?_⟩ <;>
    cases p <;> cases n <;> simp [bi] at * <;> omega
/-- every Wide (w,e) satisfies Sub with flag decide (¬ Narrow w e), except at three corners; at the first corner Sub holds with the true flag. -/
theorem sub_complete {w e : Int} (H : Wide w e) :
    Sub e (decide (¬ Narrow w e)) ∨ (w = 0 ∧ e = -g2 ∧ Sub e true) ∨
    (w = 0 ∧ e = -(2 * g2)) ∨ (w = 15 ∧ e = 2 * g2 + 1) := by
  by_cases hn : Narrow w e
  · by_cases c : e = -g2
    · refine Or.inr (Or.inl ⟨?_, c, 0, false, true, by omega, by omega, by simp [bi]; omega, rfl⟩)
      unfold Narrow ia at hn; split_ifs at hn <;> omega
    · refine Or.inl ⟨e, false, false, ?_, hn.2, by simp [bi], by simp [hn]⟩
      unfold Narrow ia at hn; split_ifs at hn <;> omega
  · by_cases c1 : e = -(2 * g2)
    · refine Or.inr (Or.inr (Or.inl ⟨?_, c1⟩)); unfold Wide ia at H; split_ifs at H <;> omega
    by_cases c2 : e = 2 * g2 + 1
    · refine Or.inr (Or.inr (Or.inr ⟨?_, c2⟩)); unfold Wide ib at H; split_ifs at H <;> omega
    have : -(2 * g2) < e ∧ e ≤ 2 * g2 := by unfold Wide ia ib at H; split_ifs at H <;> omega
    by_cases s : e > 0
    · exact Or.inl ⟨e - g2, true, false, by omega, by omega, by simp [bi], by simp [hn]⟩
    · exact Or.inl ⟨e + g2, false, true, by omega, by omega, by simp [bi], by simp [hn]⟩

/-- Lemma 3(b). -/
theorem two_flags {r w u : Int} {p n : Bool} (w0 : 0 ≤ w) (w1 : w < 16) (u0 : -g2 < u) (u1 : u ≤ g2)
    (hc : (r - (2 * g2 * w + (u + g2 * (bi p - bi n)))) % qq = 0) : ∃ h, useHint h r = w ∧ bi h ≤ bi p + bi n := by
  obtain ⟨a, b⟩ := sub_sound w ⟨u, p, n, u0, u1, rfl, rfl⟩
  have R := rep_of_wide w0 w1 a hc
  obtain ⟨h, hh⟩ := (hint_reduction_wide_iff R).2 a
  refine ⟨h, hh, ?_⟩
  cases h
  · unfold bi; cases p <;> cases n <;> decide
  · have n1 := ((hint_reduction_true R).1 hh).2
    cases p <;> cases n
    exacts [absurd (b rfl) n1, by decide, by decide, by decide]

/-- exact range by weights: low bits span [0,L), L = 2^k, top weight N - L. -/
theorem weights {L N x : Int} (h1 : L ≤ N) (h2 : N ≤ 2 * L) :
    (∃ (lo : Int) (b : Bool), 0 ≤ lo ∧ lo < L ∧ x = lo + (if b = true then N - L else 0)) ↔
    (0 ≤ x ∧ x < N) := by
  constructor
  · rintro ⟨lo, b, a, c, rfl⟩; split_ifs <;> omega
  · intro h
    by_cases c : x < L
    · exact ⟨x, false, h.1, c, by simp⟩
    · exact ⟨x - (N - L), true, by omega, by omega, by simp⟩
end HiddenSigRelation
#print axioms HiddenSigRelation.toE_spec
#print axioms HiddenSigRelation.two_flags
#print axioms HiddenSigRelation.E_intervals
#print axioms HiddenSigRelation.sub_sound
#print axioms HiddenSigRelation.sub_complete
#print axioms HiddenSigRelation.weights
#print axioms HiddenSigRelation.hint_reduction
#print axioms HiddenSigRelation.hint_reduction_formula
#print axioms HiddenSigRelation.hint_reduction_wide_iff
#print axioms HiddenSigRelation.hint_unique
