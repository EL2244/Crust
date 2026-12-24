import Shared.Complexity.Boolean.Depth

/-!
# One kind of gates in terms of another

AND, OR and counting gates are circuits of two levels of majority gates, and a majority gate has logarithmic depth.
-/

noncomputable section

namespace Complexity

open Finset

variable {ι κ : Type} {m s d k N : ℕ}

/-- Any function of the number of true literals takes two levels of majority gates. For each accepted count `θ`, one of the
tests "at least `θ`" and "at most `θ`" is always true, and both are true exactly when the count is `θ`. -/
theorem inSizeDepth_symmetric [Fintype κ] (le : Fintype.card κ ≤ N) (s : κ → Bool) (φ : ℕ → Bool) :
    InSizeDepth (.majority (4 * N + 5)) (fun y => φ (univ.filter fun k => y k = s k).card) (2 * N + 3) 2 := by
  let A := (range (N + 1)).filter fun θ => φ θ = true
  have few : A.card ≤ N + 1 := (card_filter_le _ _).trans (card_range _).le
  have two : Fintype.card (A ⊕ A) = A.card + A.card := by rw [Fintype.card_sum, Fintype.card_coe]
  have bottom := MapInSizeDepth.pi fun t : A ⊕ A =>
    inSizeDepth_atLeast (m := 4 * N + 5) (by omega) s (t.elim (·.1) (·.1 + 1))
  refine (((inSizeDepth_atLeast (κ := A ⊕ A) (by omega) Sum.isLeft (A.card + 1)).comp bottom).mono (by omega) le_rfl).congr fun y => ?_
  have small := (card_le_univ (univ.filter fun k => y k = s k)).trans le
  generalize (univ.filter fun k => y k = s k).card = c at small
  have count : (univ.filter fun t : A ⊕ A => decide (t.elim (·.1) (·.1 + 1) ≤ c) = t.isLeft).card =
      ∑ θ ∈ A, (1 + if θ = c then 1 else 0) := by
    rw [card_filter, Fintype.sum_sum_type, ← sum_add_distrib, ← sum_coe_sort A]
    refine sum_congr rfl fun θ _ => ?_
    change (if decide (θ.1 ≤ c) = true then 1 else 0) + (if decide (θ.1 + 1 ≤ c) = false then 1 else 0) = _
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    split_ifs <;> omega
  have mem : c ∈ A ↔ φ c = true := by simp [A]; omega
  rw [Bool.eq_iff_iff, decide_eq_true_iff, count, sum_add_distrib, sum_ite_eq', ← card_eq_sum_ones, ← mem]
  split_ifs with h <;> simp [h]

/-- The same with small weights on the literals. -/
theorem inSizeDepth_weighted [Fintype ι] (w : ι × Bool → ℕ) (le : ∑ l, w l ≤ N) (φ : ℕ → Bool) :
    InSizeDepth (.majority (4 * N + 5)) (fun y => φ (∑ l, if y l.1 = l.2 then w l else 0)) (2 * N + 3) 2 := by
  refine ((inSizeDepth_symmetric (κ := Σ l, Fin (w l)) (by simpa using le) (·.1.2) φ).rename (·.1.1)).congr fun y => congrArg φ ?_
  rw [card_filter, Fintype.sum_sigma]
  exact sum_congr rfl fun l _ => by by_cases h : y l.1 = l.2 <;> simp [h]

/-- A gate of AC⁰[m] on the wires `ι`, however often it repeats them. -/
theorem GateSet.andOrMod.inSizeDepth_majority [Fintype ι] {g : Gate} (hg : GateSet.andOrMod m g) (arg : Fin g.arity → ι)
    (le : Fintype.card ι * 2 * (m + 1) ≤ N) :
    InSizeDepth (.majority (4 * N + 5)) (fun y => g.fn fun a => y (arg a)) (2 * N + 3) 2 := by
  classical
  -- An AND asks whether the number of false arguments is a multiple of 0.
  obtain ⟨q, hq, s, t, eq⟩ : ∃ q ≤ m, ∃ (s : Fin g.arity → Bool) (t : Bool),
      ∀ x, g.fn x = (t ^^ decide (q ∣ (univ.filter fun i => x i = s i).card)) := by
    rcases GateSet.andOrMod_iff.1 hg with hg | h
    · obtain ⟨s, t, eq⟩ := GateSet.andOr_iff.1 hg
      exact ⟨0, m.zero_le, fun i => !s i, t, fun x => (eq x).trans (congrArg _ (decide_eq_decide.2 (by simp [filter_eq_empty_iff])))⟩
    · exact ⟨m, le_rfl, h⟩
  let w (l : ι × Bool) : ℕ := ∑ a, if (arg a, s a) = l then 1 else 0
  have count (y : ι → Bool) : (univ.filter fun a => y (arg a) = s a).card = ∑ l, if y l.1 = l.2 then w l else 0 := by
    rw [← sum_filter, sum_comm, card_filter]
    exact sum_congr rfl fun a _ => by rw [sum_ite_eq]; simp
  refine (inSizeDepth_weighted (fun l => if q = 0 then min (w l) 1 else w l % q)
    ((sum_le_sum (g := fun _ => m + 1) fun l _ => ?_).trans (by simpa using le)) fun c => t ^^ decide (q ∣ c)).congr fun y => ?_
  · split_ifs with h
    exacts [by omega, by have := Nat.mod_lt (w l) (Nat.pos_of_ne_zero h); omega]
  rw [eq, count]
  refine congrArg _ (decide_eq_decide.2 ?_)
  rw [← sum_filter, ← sum_filter]
  split_ifs with h
  · simp only [h, Nat.zero_dvd, sum_eq_zero_iff]
    exact forall₂_congr fun _ _ => by omega
  · simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_sum, ZMod.natCast_mod]

variable {F : (ι → Bool) → κ → Bool}

/-- A circuit of AC⁰[m] becomes a circuit of majority gates of twice the depth. -/
theorem MapInSizeDepth.majority_of_andOrMod [Fintype ι] (h : MapInSizeDepth (.andOrMod m) F s d)
    (le : (Fintype.card ι + 2 + s) * 2 * (m + 1) ≤ N) : MapInSizeDepth (.majority (4 * N + 5)) F (s * (2 * N + 3)) (d * 2) := by
  obtain ⟨C, kinds, size, depth, rfl⟩ := h
  exact (C.replace_gates depth fun j => (kinds j).inSizeDepth_majority (C.arg j) (le_trans (by rw [Source.card]; gcongr) le)).mono
    (Nat.mul_le_mul_right _ size) le_rfl

/-- A circuit of majority gates of fan-in `2 ^ k` becomes a binary circuit that is deeper by a factor `O(k)`. -/
theorem InSizeDepth.inDepth_of_majority {f : (ι → Bool) → Bool} (h : InSizeDepth (.majority m) f s d) (le : m ≤ 2 ^ k) :
    InDepth f (d * (10 * k + 5)) := by
  refine h.induction (P := fun d f => InDepth f (d * (10 * k + 5))) (fun _ => .input) (fun _ => .const) fun d g u hg ih => ?_
  obtain ⟨arity, s, t, eq⟩ := GateSet.majority_iff.1 hg
  exact (((InDepth.symmetric (ι := Fin g.arity) (k := k) (by simpa using arity.trans le) fun c => t ^^ decide (g.arity < 2 * c)).comp
    fun a => InDepth.op (fun u v => decide (u = v)) (ih a) (.const (s a))).mono (le_of_eq (by ring))).congr fun x => by simp [eq]

end Complexity
