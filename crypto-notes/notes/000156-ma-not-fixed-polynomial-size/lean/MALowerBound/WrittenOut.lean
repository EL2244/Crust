import MALowerBound.Main
import Shared.Complexity.Machines.StackEquivalence

/-!
# Theorem 1.1 with its classes written out

A straight-line program is a circuit with as many gates, and a Turing machine that runs in polynomial time is simulated
by one of Mathlib's stack machines (`polyTime_iff_tm2`).
-/

namespace MALowerBound

open Complexity Filter

variable (gates : List ((Bool → Bool → Bool) × ℕ × ℕ))

theorem length_wires (x : List Bool) : (wires x gates).length = x.length + 2 + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton gates g ih =>
    rw [wires, List.foldl_append, ← wires, List.foldl_cons, List.foldl_nil, List.length_append, List.length_append, ih]
    rfl

/-- One circuit computes all the wires of a program. -/
theorem mapInSize_wires (n : ℕ) :
    MapInSize .binary (fun (x : Fin n → Bool) (i : ℕ) => (wires (.ofFn x) gates).getD i false) gates.length := by
  induction gates using List.reverseRecOn with
  | nil =>
    refine (MapInSize.wiring fun i => if h : 2 ≤ i ∧ i - 2 < n then .inl ⟨i - 2, h.2⟩ else .inr (i = 1)).congr ?_
    rintro x (_ | _ | i)
    · simp [wires]
    · simp [wires]
    · by_cases h : i < n <;> simp [wires, h]
  | append_singleton gates g ih =>
    have gate : InSize .binary (fun v : ℕ → Bool => g.1 (v g.2.1) (v g.2.2)) 1 :=
      (InSizeDepth.gate (B := .binary) (g := ⟨2, fun y => g.1 (y 0) (y 1)⟩) le_rfl).size.rename ![g.2.1, g.2.2]
    have step := (MapInSize.sumElim gate (MapInSize.wiring (s := 0) fun i : ℕ => .inl i)).reindex
      fun i : ℕ => if i = n + 2 + gates.length then .inl () else .inr i
    refine ((step.comp ih).congr fun x i => ?_).mono (by simp)
    have long := length_wires gates (.ofFn x)
    rw [List.length_ofFn] at long
    rw [wires, List.foldl_append, ← wires, List.foldl_cons, List.foldl_nil, ← long]
    rcases lt_trichotomy i (wires (.ofFn x) gates).length with lt | rfl | gt
    · simp [lt.ne, List.getElem?_append_left lt]
    · simp
    · simp [gt.ne', List.getElem?_eq_none gt.le, List.getElem?_eq_none (l := _ ++ [_]) (i := i) (by simpa using gt)]

/-- The program for `¬(x₀ ⊕ x₁)` on the input 1, 0. -/
example : wires [true, false] [(xor, 2, 3), (fun a _ => !a, 4, 0)] = [false, true, true, false, true, false] := rfl

/-- **Theorem 1.1, written out.** -/
theorem lowerBoundWrittenOut : LowerBoundWrittenOut := fun k => by
  classical
  obtain ⟨L, hL, hard⟩ := Set.not_subset.1 (lowerBoundForMA k)
  obtain ⟨V⟩ := mem_MA_iff.1 hL
  obtain ⟨c, le⟩ := PBound.le_poly_length (x := fun x => x) V.fast_length.ptime.pbound
  let V' := V.lengthen (fun x => poly c x.length) (by polytime) le
  refine ⟨L, fun t => V'.Accepts t.1 t.2.1 t.2.2, c, polyTime_iff_tm2.1 (pIn_P.1 V'.fast).polyTime, fun x => ?_, ?_⟩
  · have count (l w) : coinProb l (V'.Accepts x w) =
        (Finset.univ.filter fun r : Fin l → Bool => decide (V'.Accepts x w (.ofFn r)) = true).card / 2 ^ l := by
      simp [coinProb, Fintype.card_subtype]
    refine ⟨fun hx => (V'.complete x hx).imp fun w h => ⟨h.1, ?_⟩, fun hx w => ?_⟩
    · have likely := h.2.trans_eq (count _ w)
      rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (3 : ℝ)] at likely
      exact_mod_cast likely
    · have unlikely := (count _ w).symm.trans_le (V'.sound x hx w)
      rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm _ (3 : ℝ), one_mul] at unlikely
      exact_mod_cast unlikely
  refine (not_eventually.1 hard).mono fun n hard gates out small => ?_
  by_contra! right
  refine hard ((((mapInSize_wires gates n).apply out).congr fun x => ?_).mono (by simpa using small))
  exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (right _ List.length_ofFn).symm)

end MALowerBound
