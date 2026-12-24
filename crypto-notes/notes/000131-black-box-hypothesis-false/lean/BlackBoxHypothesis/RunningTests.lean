import BlackBoxHypothesis.Tests
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Machines.Time

/-!
# Running the tests

Given the sets up to a size `s ≥ 3 / θ`, membership in `Z_θ` of any function of circuit size at most `s` is decided in time `poly(s)`
by evaluating the function. These sets are short enough to serve as advice, and if the sequence is explicit they can be computed.

The notation for running times is explained in `Circuits`.
-/

noncomputable section

namespace BlackBoxHypothesis.DiscrepancySets

open Complexity

variable {A : DiscrepancySets} {α : Type} {e : α → Tree} {g : α → BoolFun} {q s : α → ℕ}

/-! ## The sets up to a given size -/

/-- The first test that circuits of size `s` are too small to cheat on. -/
def lastTest (s : ℕ) : ℕ := Nat.clog 2 s

@[ptime] theorem ptime_lastTest (hs : PTime e s) : PTime e fun a => lastTest (s a) := .clog (.const 2) hs

theorem le_two_pow_lastTest (s : ℕ) : s ≤ 2 ^ lastTest s := Nat.le_pow_clog one_lt_two s

theorem two_pow_le_of_le_lastTest {j s : ℕ} (le : j ≤ lastTest s) : 2 ^ j ≤ 2 * s + 1 := by
  obtain _ | j := j
  · simp
  · have : 2 ^ j < s := (Nat.lt_clog_iff_pow_lt one_lt_two).1 le
    omega

/-- The sets that circuits of size `s` are tested on. -/
def upTo (A : DiscrepancySets) (s : ℕ) : List (List (List F2)) := List.ofFn fun j : Fin (lastTest s + 1) => A.set j

theorem getElem?_upTo {j s : ℕ} (le : j ≤ lastTest s) : (A.upTo s)[j]? = some (A.set j) := by
  rw [upTo, List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_le le)]

theorem pbound_two_pow (hs : PTime e s) : PBound (ext e fun a => Fin (lastTest (s a) + 1)) fun p => 2 ^ p.2.val :=
  PBound.of_le (n := fun p => 2 * s p.1 + 1) (by ptime) fun p => two_pow_le_of_le_lastTest (Nat.le_of_lt_succ p.2.2)

/-- Explicit sets can be computed. -/
theorem IsExplicit.ptime_upTo (explicit : A.IsExplicit) (hs : PTime e s) : PTime e fun a => A.upTo (s a) := by
  have set : PTime (ext e fun a => Fin (lastTest (s a) + 1)) fun p => A.set p.2.val :=
    PolyTimeIn.ptime explicit (by ptime) (pbound_two_pow hs)
  unfold upTo
  ptime

/-- Any sets can be given as advice. -/
theorem psize_upTo (A : DiscrepancySets) : PSize enc A.upTo := by
  obtain ⟨c, few⟩ := A.small
  have small : SmallIf (enc : ℕ → Tree) fun s (sets : List (List (List F2))) => sets.length ≤ lastTest s + 1 ∧
      ∀ set ∈ sets, set.length ≤ (2 * (2 * s + 1)) ^ c ∧ ∀ x ∈ set, x.length ≤ 2 * s + 1 :=
    .list (by ptime) (.list (by ptime) (.length_le (by ptime) (by ptime)))
  obtain ⟨b, bound, le⟩ := small
  refine bound.of_le fun s => le s _ ⟨by simp [upTo], fun set mem => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 mem
  have short := two_pow_le_of_le_lastTest (Nat.le_of_lt_succ j.2)
  refine ⟨(few j).trans ?_, fun x hx => (A.length_eq j x hx).trans_le short⟩
  rw [pow_mul', pow_succ']
  gcongr

theorem ptime_set_lastTest (hs : PTime e s) (sets : PTime e fun a => A.upTo (s a)) :
    PTime e fun a => A.set (lastTest (s a)) :=
  PTime.congr (f := fun a => (A.upTo (s a))[lastTest (s a)]?.getD []) (by ptime) fun a => by rw [getElem?_upTo le_rfl]; rfl

/-! ## The verdict -/

/-- The verdict for `θ = 1 / q` on a function with `N` inputs, from its values on the sets up to size `s`. The denominators have
been cleared. -/
def verdict (N q s : ℕ) (values : List (List F2)) : Prop :=
  ∀ j : Fin (lastTest s + 1), N ≤ 2 ^ j.val ∧ 3 * q ≤ 2 ^ j.val →
    q * (2 ^ j.val * (values[j.val]?.getD []).countP (· = 1) + 3 * (values[j.val]?.getD []).length) ≤
      2 ^ j.val * (values[j.val]?.getD []).length

theorem applies_iff {g : BoolFun} {q j : ℕ} : Applies (1 / q) g j ↔ g.inputs ≤ 2 ^ j ∧ 3 * q ≤ 2 ^ j := by
  rw [Applies, one_div, div_inv_eq_mul]
  exact and_congr_right' (by norm_cast)

theorem passes_iff {g : BoolFun} {q j : ℕ} (pos : 0 < q) : A.Passes (1 / q) g j ↔
    q * (2 ^ j * (A.set j).countP (g.onString · = 1) + 3 * (A.set j).length) ≤ 2 ^ j * (A.set j).length := by
  have nonempty : (0 : ℝ) < (A.set j).length := Nat.cast_pos.2 (List.length_pos_iff.2 (A.nonempty j))
  rw [Passes, BoolFun.averageOn, le_sub_iff_add_le, div_add_div _ _ nonempty.ne' (by positivity),
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 pos), ← Nat.cast_le (α := ℝ)]
  push_cast
  constructor <;> intro le <;> linarith

theorem mem_nearlyZero_iff_verdict {g : BoolFun} {q s : ℕ} (pos : 0 < q) (large : 3 * q ≤ s) (small : g.HasSize s) :
    g ∈ A.nearlyZero (1 / q) ↔ verdict g.inputs q s ((A.upTo s).map (List.map g.onString)) := by
  have small := small.mono (le_two_pow_lastTest s)
  rw [mem_nearlyZero_iff (applies_iff.2 ⟨small.inputs_lt.le, large.trans (le_two_pow_lastTest s)⟩) small, verdict,
    Fin.forall_iff]
  simp only [Nat.lt_succ_iff]
  refine forall_congr' fun j => forall_congr' fun le => ?_
  simp only [applies_iff, passes_iff pos, List.getElem?_map, getElem?_upTo le, Option.map_some, Option.getD_some,
    List.countP_map, List.length_map, Function.comp_def]

open Classical in
/-- Whoever can evaluate `g`, knows a bound `s ≥ 3 / θ` on its circuit size, and has the sets up to that size, can decide whether `g`
passes all the tests. -/
theorem oTime_mem_nearlyZero {Q R : Type} [Coded Q] [Coded R] {O : α → Q → R} (hq : PTime e q) (hs : PTime e s)
    (sets : PTime e fun a => A.upTo (s a)) (inputs : PTime e fun a => (g a).inputs)
    (eval : OTime (ext e fun _ => List F2) (fun p => (g p.1).onString p.2) fun p => O p.1)
    (pos : ∀ a, 0 < q a) (large : ∀ a, 3 * q a ≤ s a) (small : ∀ a, (g a).HasSize (s a)) :
    OTime e (fun a => decide (g a ∈ A.nearlyZero (1 / q a))) O := by
  have values : OTime e (fun a => (A.upTo (s a)).map (List.map (g a).onString)) O :=
    .map sets (.map (f := fun (p : Σ _ : α, List (List F2)) => (g p.1).onString) .var
      (eval.pull (fun p : Σ _ : Σ _ : α, List (List F2), List F2 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map fun _ => List F2)))
  refine (values.apply (fun a v => decide (verdict (g a).inputs (q a) (s a) v)) ?_).congr fun a =>
    decide_eq_decide.2 (mem_nearlyZero_iff_verdict (pos a) (large a) (small a))
  have lengths := pbound_two_pow (e := ext e fun _ => List (List F2)) hs.weaken
  unfold verdict
  polytime

/-- With explicit sets, this gives one oracle algorithm for all functions, sizes and thresholds. -/
theorem IsExplicit.exists_algorithm (explicit : A.IsExplicit) :
    ∃ S : OracleAlgorithm (ℕ × ℕ × ℕ) (List F2) F2 Bool, S.IsPolyTime ∧ ∀ (g : BoolFun) (s q : ℕ), g.HasSize s → 0 < q →
      (S.run g.onString (g.inputs, s, q) = true ↔ g ∈ A.nearlyZero (1 / q)) := by
  let Instance := {p : BoolFun × ℕ × ℕ // p.1.HasSize p.2.1 ∧ 0 < p.2.2}
  let code (a : Instance) : Tree := enc (a.val.1.inputs, a.val.2)
  have hs : PTime code fun a => a.val.2.1 := PTree.self.snd.fst
  have hq : PTime code fun a => a.val.2.2 := PTree.self.snd.snd
  have bound : PTime code fun a => a.val.2.1 + 3 * a.val.2.2 := by ptime
  obtain ⟨S, fast, correct⟩ := (oTime_mem_nearlyZero (g := fun a : Instance => a.val.1) (O := fun a => a.val.1.onString) hq bound
    (explicit.ptime_upTo bound) PTree.self.fst (OTime.ask (O := fun p : Σ _ : Instance, List F2 => p.1.val.1.onString) .var)
    (fun a => a.2.2) (fun _ => Nat.le_add_left ..) fun a => a.2.1.mono (Nat.le_add_right ..)).exists_algorithm
  exact ⟨S, fast, fun g s q small pos => by simp [show S.run g.onString (g.inputs, s, q) = _ from correct ⟨(g, s, q), small, pos⟩]⟩

end BlackBoxHypothesis.DiscrepancySets
