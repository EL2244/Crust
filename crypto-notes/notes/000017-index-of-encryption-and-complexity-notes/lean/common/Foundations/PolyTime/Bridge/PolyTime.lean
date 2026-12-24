import Foundations.Notions.Kdm
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.PolyTime.Calculus.Types
import Foundations.PolyTime.Machine.Turing

noncomputable section

/-! The calculus and the final statements have the same notion of polynomial time. -/

namespace Pke.Unif

open Crypto Complexity
open Notions (Algorithm PolyTime toVec)

universe u

variable {α : Type u} {e : α → Tree}

/-- Evaluating a length expression takes polynomial time. -/
theorem PTime.lenExpr (l : LenExpr) {n : α → ℕ} (hn : PTime e n) : PTime e fun a => l.eval (n a) := by
  induction l with
  | const k => exact .const k
  | var => exact hn
  | add _ _ h h' => exact h.addNat h'
  | mul _ _ h h' => exact h.mulNat h'
  | sub _ _ h h' => exact h.subNat h'
  | div _ k h => exact h.divNat (.const k)
  | pow _ k h => exact h.powConst k
  | log2 _ h => exact h.log2
  | nextPow2 l h =>
    refine (PTime.const 2).powNat h.log2.succ ((((PBound.const 2).mul h.pbound).add (.const 2)).of_le fun a => ?_)
    rcases eq_or_ne (l.eval (n a)) 0 with zero | pos
    · simp [zero, bitLen]
    · have := Nat.log2_self_le pos
      rw [bitLen, Nat.pow_succ]; omega

theorem ptime_lenExpr (l : LenExpr) : PTime (enc : ℕ → Tree) l.eval := .lenExpr l .self

/-! ## Bit strings -/

/-- The vector of the first `n` bits of a string, with zeros where the string is too short. -/
def ofString (n : ℕ) (y : List Bool) : V n := fun i => if y.getD i false = true then 1 else 0

theorem PTime.ofString {n : α → ℕ} {y : α → List Bool} (hn : PTime e n) (hy : PTime e y) :
    PTime e fun a => ofString (n a) (y a) :=
  .lam (.fin hn) (.ite (.eq (.getD hy.weaken (.finVal .var) (.const false)) (.const true))
    (.const 1) (.const 0))

/-- Reading a string at a computed place. -/
theorem PTime.nth {n p : α → ℕ} {x : ∀ a, V (n a)} (hx : PTime e x) (hp : PTime e p) :
    PTime e fun a => Notions.Bits.nth (x a) (p a) := .orZero (.const 0) hx hp

theorem bitList_toVec {n : ℕ} (x : V n) : bitList (toVec x) = List.ofFn fun i => decide (x i = 1) :=
  List.ext_getElem (by simp [bitList]) fun i _ hi => by
    have : i < n := by simpa using hi
    simp [bitList, toVec, this]

theorem PTime.bitList_toVec {n : α → ℕ} {x : ∀ a, V (n a)} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => bitList (toVec (x a)) :=
  (PTime.ofFn hn (.decide (.eq hx.unlam (.const 1)))).congr fun _ =>
    Unif.bitList_toVec _

theorem ofString_bitList_setWidth {n N : ℕ} (le : n ≤ N) (x : V n) :
    ofString n (bitList ((toVec x).setWidth N)) = x := funext fun i => by
  have : i < N := i.2.trans_le le
  simpa [ofString, bitList, toVec, this] using (F2.eq_ite (x i)).symm

theorem ofString_bitList {n : ℕ} (x : V n) : ofString n (bitList (toVec x)) = x := by
  simpa using ofString_bitList_setWidth le_rfl x

theorem toVec_ofString_bitList {n : ℕ} (N : ℕ) (x : BitVec n) : toVec (ofString N (bitList x)) = x.setWidth N := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  by_cases small : i < n
  · simp [bitList, toVec, ofString, hi, small]
  · simpa [bitList, toVec, ofString, hi, small] using BitVec.getLsbD_of_ge _ _ (not_lt.1 small)

/-! ## Relating the calculus to the word machine -/

/-- If `2 ^ k > a + t`, then `a` bits fit into the length `2 ^ k + t`, and this length reveals the level `t`. -/
theorem exists_padding (la : LenExpr) :
    ∃ N G : LenExpr, ∀ t, G.eval (N.eval t) = t ∧ la.eval t ≤ N.eval t := by
  refine ⟨.add (.nextPow2 (.add la .var)) .var, .sub .var (.div (.nextPow2 .var) 2), fun t => ?_⟩
  have h : la.eval t + t < nextPow2 (la.eval t + t) := Nat.lt_log2_self
  simp only [LenExpr.eval, nextPow2] at h ⊢
  generalize bitLen (la.eval t + t) = K at *
  have : bitLen (2 ^ K + t) = K + 1 := by
    rw [bitLen, Nat.add_right_cancel_iff, Nat.log2_eq_iff (by positivity)]
    constructor <;> omega
  rw [this, Nat.pow_succ]
  omega

/-- The level is recovered from the length of the padded input. -/
theorem polyTime_of_ptime {la lb : LenExpr} {f : Algorithm la.eval lb.eval}
    (h : PTime (enc : (Σ t, V (la.eval t)) → Tree) fun p => f p.1 p.2) : PolyTime f := by
  let inp (p : Σ t, V (la.eval t)) : List Bool := levelInput p.1 (bitList (toVec p.2))
  have input : PTime (fun p => .ofBits (inp p)) inp := PTree.self
  have level : PTime (fun p => .ofBits (inp p)) fun p => p.1 :=
    (PTime.idxOf (.const false) input).congr fun p => (idxOf_levelInput ..).symm
  have arg : PTime (fun p => .ofBits (inp p)) fun p => p.2 :=
    ((level.lenExpr la).ofString (level.succ.drop input)).congr fun p => by
      rw [drop_levelInput, ofString_bitList]
  obtain ⟨A, time, bd, runs⟩ :=
    PTree.tm2PolyOn ((level.lenExpr lb).bitList_toVec (h.substAlong (f := f) _ level arg))
  obtain ⟨c, hc⟩ := (bd.comp (PolyBd.var.add (la.polyBd.add (.const 1)))).le_canon
  refine ⟨la, lb, ⟨A⟩, c, rfl, rfl, trivial, Prog.solves_one_iff.2 fun t x => Outputs.mono (runs ⟨t, x⟩) ?_⟩
  rw [length_levelInput, length_bitList]
  exact hc t

/-- Calling a polynomial-time algorithm on computed arguments. -/
theorem PTime.call {a b : ℕ → ℕ} {f : Algorithm a b} (h : PolyTime f) {n : α → ℕ}
    {x : ∀ c, V (a (n c))} (hn : PTime e n) (hx : PTime e x) : PTime e fun c => f (n c) (x c) := by
  obtain ⟨la, lb, P, c, rfl, rfl, cl, solves⟩ := h
  have machine : TM2PolyOn (fun a => levelInput (n a) (bitList (toVec (x a)))) fun a =>
      bitList (toVec (f (n a) (x a))) :=
    ⟨P.machine, poly c, .canon c, fun a => (Prog.solves_one_iff.1 solves (n a) (x a)).mono
      (Nat.add_le_add_right (Nat.pow_le_pow_left (by rw [length_levelInput]; omega) c) c)⟩
  have input : PTime e fun a => levelInput (n a) (bitList (toVec (x a))) :=
    (hn.replicate (.const true)).append (.cons (.const false) ((hn.lenExpr la).bitList_toVec hx))
  exact ((hn.lenExpr lb).ofString (y := fun a => bitList (toVec (f (n a) (x a))))
    (machine.ptree.pull (fun a => a) input)).congr fun c => (ofString_bitList _).symm

/-- The input length and the output length of a polynomial-time algorithm are computed. -/
theorem ptime_lengths {a b : ℕ → ℕ} {f : Algorithm a b} (h : PolyTime f) :
    PTime (enc : ℕ → Tree) a ∧ PTime (enc : ℕ → Tree) b :=
  let ⟨la, lb, _, _, ea, eb, _⟩ := h
  ⟨ea ▸ ptime_lenExpr la, eb ▸ ptime_lenExpr lb⟩

theorem ptime_of_polyTime {b : ℕ → ℕ} {f : Algorithm 0 b} (h : PolyTime f) :
    PTime (enc : ℕ → Tree) b ∧ PTime (enc : ℕ → Tree) fun t => f t 0 :=
  ⟨(ptime_lengths h).2, .call h .self (.const (0 : V 0))⟩

/-- Swapping the two parts of the input preserves polynomial time. -/
theorem polyTime_swap {a b c : LenExpr}
    {f : ∀ t, V (a.eval t) → V (b.eval t) → V (c.eval t)}
    (h : PolyTime (a := fun t => a.eval t + b.eval t) fun t z => f t (left z) (right z)) :
    PolyTime (a := fun t => b.eval t + a.eval t) fun t z => f t (right z) (left z) := by
  refine polyTime_of_ptime (la := b.add a) ?_
  let e := ext enc fun t => V (b.eval t + a.eval t)
  have level : PTime e fun p => p.1 := PTime.self.weaken
  have := level.lenExpr a
  have := level.lenExpr b
  have input : PTime e fun p => Fin.append (right p.2) (left p.2) := by unfold right left; ptime
  simpa only [left_append, right_append] using! PTime.call h level input

/-- Every computed number has a length expression as an upper bound. -/
theorem PTime.exists_lenExpr_ge {n : ℕ → ℕ} (h : PTime enc n) : ∃ P : LenExpr, ∀ t, n t ≤ P.eval t :=
  let ⟨a, ha⟩ := h.pbound
  ⟨.pow (.add (.add (.mul (.const 2) .var) (.const 1)) (.const 1)) a, fun t =>
    (ha t).trans_eq (by rw [size_enc_nat]; rfl)⟩

end Pke.Unif
