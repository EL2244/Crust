import RegistryEnd
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
/-! Rows of the stand-alone tables. A row is a function from columns to ZMod p; constraints are lists. The permutation is any function. -/
set_option linter.unusedVariables false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows
abbrev Z := ZMod p
instance : Fact p.Prime := ⟨Nat.prime_def_le_sqrt.2 ⟨by decide, fun m a b d => by
  have h : ∀ x < 216, ∀ y < 216, 216 * x + y < 2 ∨ p % (216 * x + y) ≠ 0 := by decide +kernel
  have : m < 46656 := Nat.lt_of_le_of_lt b (Nat.sqrt_lt.2 (by decide))
  have := h (m / 216) (by omega) (m % 216) (by omega); rw [Nat.div_add_mod] at this; exact this.elim (by omega) fun n => n (Nat.mod_eq_zero_of_dvd d)⟩⟩
abbrev Rw' := ℕ → Z
def toF (x : Z) : F := x
def toZ (x : F) : Z := x
def w (f : ℕ → Z) : Wd := fun i => if i.1 < 9 then toF (f i.1) else 0
theorem w_congr {f g} (h : ∀ i < 9, f i = g i) : w f = w g := funext fun i => by unfold w; split; rw [h _ ‹_›]; rfl
def ind (b : Prop) [Decidable b] : Z := if b then 1 else 0
def inp (a b : Wd) (t : T4) (j : Fin 24) : Z := toZ <|
  if j.1 < 10 then a (.ofNat 10 j) else if j.1 < 20 then b (.ofNat 10 j) else if j.1 = 20 then t.1 else if j.1 = 21 then t.2.1 else if j.1 = 22 then t.2.2.1 else t.2.2.2
variable (Pm : (Fin 24 → Z) → ℕ → Z)
/-- Tr_9(P(x) + x), and the left input's tenth element -/
def Cp (a b : Wd) (t : T4) : Wd := fun i => if i.1 < 9 then toF (Pm (inp a b t) i.1 + toZ (a i)) else a i
/-- what the permutation row gives -/
def P2 (c : Rw') : Prop := ∀ i < 9, c (215 + i) = Pm (fun j => c j) i
def outW (c : Rw') : Wd := w fun i => c (215 + i) + c i
def wA (c : Rw') (o : ℕ) : Wd := w fun i => c (o + i)
def t4 (a b c d : Z) : T4 := (toF a, toF b, toF c, toF d)
def tagOf (c : Rw') : T4 := t4 (c 20) (c 21) (c 22) (c 23)
variable {Pm}
theorem row_C {c} (h : P2 Pm c) (a : c 9 = 0) (b : c 19 = 0) : outW c = Cp Pm (w c) (wA c 10) (tagOf c) := by
  have e : inp (w c) (wA c 10) (tagOf c) = fun j : Fin 24 => c j := funext fun ⟨j, l⟩ => by
    have z : toZ 0 = 0 := rfl
    have y : ∀ x, toZ (toF x) = x := fun _ => rfl
    interval_cases j <;> simp [inp, w, wA, tagOf, t4, Fin.ofNat, a, b, y, z]
  funext i; unfold Cp outW; rw [e]; unfold w; split
  · exact congrArg (fun x => toF (x + c i)) (h _ ‹_›)
  · rfl
theorem bool {x : Z} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := (mul_eq_zero.1 h).imp_right sub_eq_zero.1
/-! The walk table -/
def walkK (tag pv : ℕ → Z) (s first last tr : Z) (c n : Rw') : List Z :=
  [c 9, c 19] ++ (range 4).map (fun i => c (20 + i) - tag i) ++
  (range 3).flatMap (fun k => let g := c (266 + k); [g * (g - 1), if k < 2 then (1 - s) * g else s * g] ++ (range 9).flatMap fun i => let r := c (239 + 9 * k + i); let y := (c i - r) * g + r
    [(c (215 + i) + c i - r) * g, tr * (y - n (239 + 9 * k + i)), first * (r - pv (10 * k + i)), last * (y - pv (30 + 10 * k + i))]) ++
  (range 9).map (fun i => s * (n (10 + i) - c (10 + i))) ++ [n 268 * (c 266 + c 267 - 1)]
/-- rows satisfied => n pops lead from the first three public words to the last three -/
theorem walk_rows {o : Ops Wd} {tag pv} (hL : ∀ a b, ls o a b = Cp Pm a b (t4 (tag 0) (tag 1) (tag 2) (tag 3))) {n} (n0 : 0 < n) {T : ℕ → Rw'} (hp : ∀ r < 2 * n, P2 Pm (T r))
    (h : ∀ r < 2 * n, ∀ x ∈ walkK tag pv (ind (r % 2 = 0)) (ind (r = 0)) (ind (r + 1 = 2 * n)) (ind (r + 1 ≠ 2 * n)) (T r) (T ((r + 1) % (2 * n))), x = 0) :
    ∃ l, l.length = n ∧ Pops o l (wA pv 0, wA pv 10, wA pv 20) (wA pv 30, wA pv 40, wA pv 50) := by
  simp only [walkK, forall_mem_append, forall_mem_cons, forall_mem_flatMap, forall_mem_map, mem_range, not_mem_nil, false_imp_iff, implies_true, and_true] at h
  let S (r k : ℕ) : Wd := if r < 2 * n then wA (T r) (239 + 9 * k) else wA pv (30 + 10 * k)
  have R : ∀ r < 2 * n, ∀ k < 3, (T r (266 + k) = 0 ∨ T r (266 + k) = 1) ∧ (T r (266 + k) = 1 → S r k = ls o (w (T r)) (wA (T r) 10)) ∧ S (r + 1) k = if T r (266 + k) = 1 then w (T r) else S r k := fun r l k lk => by
    obtain ⟨⟨⟨⟨⟨a, b⟩, t⟩, q⟩, -⟩, -⟩ := h r l; obtain ⟨⟨g, -⟩, q⟩ := q k lk
    refine ⟨bool g, fun e => ?_, ?_⟩
    · have : tagOf (T r) = (t4 (tag 0) (tag 1) (tag 2) (tag 3)) := by rw [← sub_eq_zero.1 (t 0 (by omega)), ← sub_eq_zero.1 (t 1 (by omega)), ← sub_eq_zero.1 (t 2 (by omega)), ← sub_eq_zero.1 (t 3 (by omega))]; rfl
      rw [hL, ← this, ← row_C (hp r l) a b]; simp only [S, l, ite_true]; exact w_congr fun i u => by have := (q i u).1; rw [e] at this; linear_combination -this
    · have y : S (r + 1) k = w fun i => (T r i - T r (239 + 9 * k + i)) * T r (266 + k) + T r (239 + 9 * k + i) := by
        simp only [S]; split
        · exact w_congr fun i u => by have := (q i u).2.1; rw [Nat.mod_eq_of_lt ‹_›, ind, if_pos (by omega)] at this; linear_combination -this
        · exact w_congr fun i u => by have := (q i u).2.2.2; rw [ind, if_pos (by omega)] at this; linear_combination -this
      rw [y]; simp only [S, l, ite_true]; obtain e | e := bool g <;> simp only [e, zero_ne_one, ite_true, ite_false] <;> exact w_congr fun i u => by ring
  have I : ∀ j ≤ n, ∃ l, l.length = j ∧ Pops o l (S 0 0, S 0 1, S 0 2) (S (2 * j) 0, S (2 * j) 1, S (2 * j) 2) := fun j => by
    induction j with
    | zero => exact fun _ => ⟨[], rfl, rfl⟩
    | succ j ih =>
      intro u; obtain ⟨l, e, q⟩ := ih (by omega)
      have a := R (2 * j) (by omega); have b := R (2 * j + 1) (by omega)
      obtain ⟨⟨⟨-, s0⟩, v⟩, p7⟩ := h (2 * j) (by omega); obtain ⟨⟨⟨-, s1⟩, -⟩, -⟩ := h (2 * j + 1) (by omega)
      rw [Nat.mod_eq_of_lt (by omega : 2 * j + 1 < 2 * n)] at v p7
      have z2 := (s0 2 (by omega)).1.2; have z0 := (s1 0 (by omega)).1.2; have z1 := (s1 1 (by omega)).1.2
      simp only [ind, show 2 * j % 2 = 0 by omega, show ¬ (2 * j + 1) % 2 = 0 by omega, ite_true, ite_false, Nat.lt_irrefl, Nat.ofNat_pos, Nat.one_lt_ofNat, one_mul, sub_zero] at z0 z1 z2 v
      have v : wA (T (2 * j + 1)) 10 = wA (T (2 * j)) 10 := w_congr fun i u => sub_eq_zero.1 (v i u)
      obtain ⟨a0, a1, a2⟩ := a 0 (by omega); obtain ⟨a3, a4, a5⟩ := a 1 (by omega); obtain ⟨-, -, a6⟩ := a 2 (by omega)
      obtain ⟨-, -, b0⟩ := b 0 (by omega); obtain ⟨-, -, b1⟩ := b 1 (by omega); obtain ⟨-, b2, b3⟩ := b 2 (by omega)
      simp only [z0, z1, z2, zero_ne_one, ite_false] at a6 b0 b1
      refine ⟨l ++ [⟨T (2 * j) (266 + 0) = 1, T (2 * j) (266 + 1) = 1, T (2 * j + 1) (266 + 2) = 1, w (T (2 * j)), wA (T (2 * j)) 10, w (T (2 * j + 1))⟩], by simp [e], q.app ?_⟩
      simp only [Pops, decide_eq_true_eq]
      refine ⟨a1, a4, fun e => ⟨a6 ▸ v ▸ b2 e, ?_⟩, by rw [show 2 * (j + 1) = 2 * j + 1 + 1 from rfl, b0, b1, b3, a2, a5, a6]⟩
      rw [show T (2 * j + 1) 268 = 1 from e, one_mul] at p7
      obtain x | x := a0 <;> obtain y | y := a3 <;> simp only [Nat.add_zero, Nat.reduceAdd] at x y ⊢ <;> simp [x, y] at p7 ⊢
  obtain ⟨l, e, q⟩ := I n (Nat.le_refl _)
  have f : ∀ k < 3, S 0 k = wA pv (10 * k) := fun k u => by
    simp only [S, show 0 < 2 * n by omega, ite_true]; exact w_congr fun i v => by have := (((h 0 (by omega)).1.1.2 k u).2 i v).2.2.1; rw [ind, if_pos rfl] at this; linear_combination this
  rw [f 0 (by omega), f 1 (by omega), f 2 (by omega)] at q; simp only [S, Nat.lt_irrefl, ite_false] at q; exact ⟨l, e, q⟩
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.walk_rows
