import EKEM.Straight.Matrices

/-! # Filtering a list in a straight line

One pass from the back gives each place a pointer past the next element that is kept. Element number `j` of the result
is found by following `j` pointers, for all `j` at once, by repeated squaring. -/

noncomputable section
namespace EKEM
open Complexity

variable {α β : Type} [Bits α] [Bits β] {s t m k e : ℕ}

theorem straight_orbit (hm : m < 2 ^ e) (hk : k ≤ 2 ^ e) (he : e ≤ 1024) :
    Straight (fun (f : Fin (m + 1) → Fin (m + 1)) (j : Fin k) => f^[j] 0) (e * (6 * e * 2 ^ e)) := by
  have short : len (Fin (m + 1)) ≤ e := len_fin_le hm
  refine ((Straight.loop (s := 0) (t := 6 * e * 2 ^ e)
    (fun i (f : Fin (m + 1) → Fin (m + 1)) => (f^[2 ^ i], fun j : Fin k => f^[j % 2 ^ i] 0))
    (fun i r => (fun p => r.2.1 (r.2.1 p), fun j => if j.val / 2 ^ i % 2 = 1 then r.2.1 (r.2.2 j) else r.2.2 j)) e
    ((Straight.free fun f => (f, fun _ => 0)).congr (by simp [Nat.mod_one])) (fun i _ => ?_)
    fun i _ f => ?_).then_free (·.2) |>.congr fun f => funext fun j => ?_).mono (by omega)
  · have state := Straight.free fun r : (Fin (m + 1) → Fin (m + 1)) × (Fin (m + 1) → Fin (m + 1)) ×
      (Fin k → Fin (m + 1)) =>
      r.2
    have := (((Straight.gather (short.trans he)).comp (state.then_free fun r => (r.1, r.1))).pair
      (((Straight.gather (short.trans he)).comp state).pair state)).then_free
      fun r => (r.1, fun j : Fin k => if j.val / 2 ^ i % 2 = 1 then r.2.1 j else r.2.2.2 j)
    refine this.mono ?_
    simp only [Fintype.card_fin, Nat.zero_add, Nat.add_zero]
    calc _ ≤ 2 ^ e * e + 2 ^ e * (e + e) + (2 ^ e * e + 2 ^ e * (e + e)) := by gcongr <;> omega
      _ = _ := by ring
  · refine Prod.ext (funext fun p => by simp only [pow_succ, mul_two, Function.iterate_add_apply]) (funext fun j => ?_)
    rcases Nat.mod_two_eq_zero_or_one (j.val / 2 ^ i) with h | h <;>
      simp only [Nat.mod_pow_succ, h, ← Function.iterate_add_apply] <;> simp [add_comm]
  · exact congrArg (f^[·] 0) (Nat.mod_eq_of_lt (j.2.trans_le hk))

/-- The cost of filtering fewer than `2 ^ e` elements of `b` bits. -/
def filterCost (e b : ℕ) : ℕ := 2 ^ e * (6 * e * e + 4 * e + 5 * b + 7)

namespace Filtering
open Classical

/-- The elements that are kept, from the place `i` on. -/
def rest (r : (Fin m → Prop) × (Fin m → β)) (i : ℕ) : List β := (((List.finRange m).drop i).filter (r.1 ·)).map r.2

/-- The first element kept among the last `i`, and the place after it. -/
def back (d : β) : ℕ → (Fin m → Prop) × (Fin m → β) → Fin (m + 1) × β
  | 0, _ => (.last m, d)
  | i + 1, r =>
    if h : i < m then if r.1 (.rev ⟨i, h⟩) then (.succ (.rev ⟨i, h⟩), r.2 (.rev ⟨i, h⟩)) else back d i r else back d i r

omit [Bits β] in
theorem back_spec (d : β) (r : (Fin m → Prop) × (Fin m → β)) (i : ℕ) (hi : i ≤ m) :
    rest r (back d i r).1 = (rest r (m - i)).tail ∧ (back d i r).2 = (rest r (m - i)).headD d := by
  induction i with
  | zero => simp [back, rest, List.drop_of_length_le]
  | succ i ih =>
    have split : (List.finRange m).drop (m - (i + 1)) = .rev ⟨i, hi⟩ :: (List.finRange m).drop (m - i) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), show m - (i + 1) + 1 = m - i by omega]
      simp [Fin.rev]
    rw [back, dite_eq_left (show i < m from hi)]
    split_ifs with keep
    · simp [rest, split, keep, show m - (i + 1) + 1 = m - i by omega]
    · simpa only [rest, split, List.filter_cons, keep, decide_false, Bool.false_eq_true, ite_false] using ih (by omega)

theorem straight_back (d : β) :
    Straight (fun r (i : Fin (m + 1)) => back (m := m) d i r) (0 + m * (3 * len (Fin (m + 1) × β) + 7)) := by
  refine Straight.scan (back d) (fun i r => if h : i < m then
    if r.1.1 (.rev ⟨i, h⟩) then (.succ (.rev ⟨i, h⟩), r.1.2 (.rev ⟨i, h⟩)) else r.2 else r.2) m (.const (Fin.last m, d))
    (fun i h => ?_) fun _ _ _ => rfl
  have all := Straight.free fun r : ((Fin m → Prop) × (Fin m → β)) × Fin (m + 1) × β => r
  have := (all.then_free (·.1.1 (.rev ⟨i, h⟩))).ite
    (all.then_free fun r => (Fin.succ (.rev ⟨i, h⟩), r.1.2 (.rev ⟨i, h⟩))) (all.then_free (·.2))
  simpa only [dite_eq_left h, Nat.zero_add] using this

end Filtering

open Filtering in
/-- The first `k` of the values whose condition holds, continued with `d`. -/
theorem Straight.filter {p : α → Fin m → Prop} [∀ x, DecidablePred (p x)] {v : α → Fin m → β} (hp : Straight p s)
    (hv : Straight v t) (d : β) (k e : ℕ) (hm : m < 2 ^ e) (hk : k ≤ 2 ^ e) (he : e ≤ 1024 := by omega) :
    Straight (fun x (j : Fin k) => (((List.finRange m).filter (p x ·)).map (v x)).getD j d)
      (s + t + filterCost e (len β)) := by
  have short : len (Fin (m + 1)) ≤ e := len_fin_le hm
  have table := free fun (b : Fin (m + 1) → Fin (m + 1) × β) => b
  have follow := (gather (short.trans he)).comp ((table.then_free fun b (i : Fin (m + 1)) => (b i.rev).2).pair
    ((straight_orbit hm hk he).comp (table.then_free fun b (i : Fin (m + 1)) => (b i.rev).1)))
  refine (((follow.comp (straight_back d)).comp (hp.pair hv)).congr fun x => funext fun j => ?_).mono ?_
  · have spec (i : Fin (m + 1)) := back_spec d (p x, v x) i.rev i.rev.is_le
    simp only [show ∀ i : Fin (m + 1), m - i.rev.val = i by intro i; rw [Fin.val_rev]; omega] at spec
    have after (j : ℕ) : rest (p x, v x) ((fun i : Fin (m + 1) => (back d i.rev (p x, v x)).1)^[j] 0) =
        (rest (p x, v x) 0).drop j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', (spec _).1, ih, List.tail_drop]
    refine (spec _).2.trans ?_
    rw [after, List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD, rest, List.drop_zero]
    congr!
  · simp only [len_prod, Fintype.card_fin, Nat.zero_add, filterCost]
    calc _ ≤ s + t + (2 ^ e * (3 * (e + len β) + 7) +
        (e * (6 * e * 2 ^ e) + (2 ^ e * len β + 2 ^ e * (e + len β)))) := by
          gcongr <;> omega
      _ = _ := by ring

end EKEM
