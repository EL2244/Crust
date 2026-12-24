import Shared.Complexity.PolyTime

/-!
# Simultaneous congruences

Each condition on `t` is given by a small modulus and the set of the residues that satisfy it, and describes a single
residue class, possibly of a smaller modulus. We intersect the classes one at a time, keeping a progression `t + i * M`.
-/

noncomputable section

namespace BraidConjugacy

open Complexity

/-- A modulus and a set of residues. -/
abbrev Congruence : Type := ℕ × Finset ℕ

/-- The solutions of the congruence form one residue class: the difference of two of them is a period. -/
structure Congruence.IsClass (c : Congruence) : Prop where
  pos : 0 < c.1
  period {a d : ℕ} : a % c.1 ∈ c.2 → (a + d) % c.1 ∈ c.2 → ∀ s, (s + d) % c.1 ∈ c.2 ↔ s % c.1 ∈ c.2

/-- The least `k` for which `t + k * M` satisfies the congruence. -/
def Congruence.wait (c : Congruence) (t M : Binary ℕ) : ℕ :=
  ((List.range c.1).find? fun k => (t.val + k * M.val) % c.1 ∈ c.2).getD 0

theorem Congruence.wait_le (c : Congruence) (t M : Binary ℕ) : c.wait t M ≤ c.1 := by
  rw [wait]
  generalize found : List.find? _ _ = o
  cases o
  exacts [Nat.zero_le _, (List.mem_range.1 (List.mem_of_find?_eq_some found)).le]

/-- If some term of the progression satisfies the congruence, then the search finds the first. -/
theorem Congruence.wait_spec {c : Congruence} (pos : 0 < c.1) {t M j : ℕ} (h : (t + j * M) % c.1 ∈ c.2) :
    (t + c.wait ⟨t⟩ ⟨M⟩ * M) % c.1 ∈ c.2 ∧ c.wait ⟨t⟩ ⟨M⟩ ≤ j := by
  have h : (t + j % c.1 * M) % c.1 ∈ c.2 := by rwa [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
  rw [wait]
  generalize found : List.find? _ _ = o
  obtain _ | k := o
  · exact (List.find?_eq_none.1 found _ (List.mem_range.2 (Nat.mod_lt j pos)) (decide_eq_true h)).elim
  obtain ⟨good, -, least⟩ := List.find?_range_eq_some.1 found
  exact ⟨of_decide_eq_true good, le_trans (not_lt.1 fun lt => by simpa [h] using least (j % c.1) lt) (Nat.mod_le ..)⟩

/-- The part of the progression `t + i * M` that satisfies the congruence. -/
def narrow (x : Binary ℕ × Binary ℕ) (c : Congruence) : Binary ℕ × Binary ℕ :=
  let t := x.1.val + c.wait x.1 x.2 * x.2.val
  (⟨t⟩, ⟨(c.wait ⟨t + x.2.val⟩ x.2 + 1) * x.2.val⟩)

/-- A common solution of the congruences, if they have one. -/
def commonSolution (l : List Congruence) : Binary ℕ := (l.foldl narrow (⟨0⟩, ⟨1⟩)).1

/-- **The Chinese remainder theorem**, as an algorithm. -/
theorem commonSolution_spec {l : List Congruence} {s : ℕ} (h : ∀ c ∈ l, c.IsClass ∧ s % c.1 ∈ c.2) :
    ∀ c ∈ l, (commonSolution l).val % c.1 ∈ c.2 := by
  -- The progression consists of solutions, and it never loses the solution `s`.
  suffices ∃ t M, l.foldl narrow (⟨0⟩, ⟨1⟩) = (⟨t⟩, ⟨M⟩) ∧ (∃ j, s = t + j * M) ∧
      ∀ c ∈ l, ∀ i, (t + i * M) % c.1 ∈ c.2 by
    obtain ⟨t, M, e, -, all⟩ := this
    exact fun c hc => by simpa [commonSolution, e] using all c hc 0
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, 1, rfl, ⟨s, by simp⟩, by simp⟩
  | append_singleton l c ih =>
    obtain ⟨t, M, e, ⟨j, rfl⟩, all⟩ := ih fun c hc => h c (by simp [hc])
    obtain ⟨⟨pos, period⟩, sol⟩ := h c (by simp)
    rw [List.foldl_append, e]
    refine ⟨_, _, rfl, ?_⟩
    dsimp only
    -- The first two terms that satisfy `c` have the indices `k` and `k + d + 1`, so `d + 1` terms make a period.
    obtain ⟨first, le⟩ := c.wait_spec pos sol
    generalize c.wait ⟨t⟩ ⟨M⟩ = k at *
    have next {r : ℕ} (h : (t + k * M + (r + 1) * M) % c.1 ∈ c.2) :=
      c.wait_spec (t := t + k * M + M) (M := M) (j := r) pos (by convert h using 2; ring)
    generalize c.wait ⟨t + k * M + M⟩ ⟨M⟩ = d at *
    have second := (next (r := c.1 - 1) (by rwa [Nat.sub_add_cancel pos, Nat.add_mul_mod_self_left])).1
    have periodic (s i : ℕ) : (s + i * ((d + 1) * M)) % c.1 ∈ c.2 ↔ s % c.1 ∈ c.2 :=
      (Function.Periodic.nat_mul (f := (· % c.1 ∈ c.2)) (c := (d + 1) * M)
        (fun s => propext (period first (by convert second using 2; ring) s)) i s).to_iff
    refine ⟨?_, List.forall_mem_append.2
      ⟨fun c hc i => ?_, List.forall_mem_singleton.2 fun i => (periodic _ i).2 first⟩⟩
    · obtain ⟨q, r, lt, rfl⟩ : ∃ q r, r < d + 1 ∧ j = k + (r + (d + 1) * q) :=
        ⟨(j - k) / (d + 1), (j - k) % (d + 1), Nat.mod_lt _ d.succ_pos, by rw [Nat.mod_add_div]; omega⟩
      obtain _ | r := r
      · exact ⟨q, by ring⟩
      · have := (next (r := r) ((periodic _ q).1 (by convert sol using 2; ring))).2
        omega
    · convert all c hc (k + i * (d + 1)) using 2; ring

@[polytime] theorem polyTime_wait : PolyTime fun x : Congruence × Binary ℕ × Binary ℕ => x.1.wait x.2.1 x.2.2 := by
  have (c : Congruence) (t M : Binary ℕ) :
      c.wait t M = ((List.range c.1).find? fun k => ∃ r ∈ c.2, Binary.mk r = ⟨(t.val + k * M.val) % c.1⟩).getD 0 := by
    simp [Congruence.wait]
  simp only [this]
  polytime

/-- Each congruence multiplies the numbers by at most its modulus plus one, so they have polynomially many digits. -/
@[polytime] theorem polyTime_commonSolution : PolyTime commonSolution := by
  have small : SmallIf (enc : List Congruence → _) fun l (x : Binary ℕ) => x.val ≤ ((l.map (·.1)).sum + 1) ^ l.length :=
    .le_binary (by polytime)
  refine (PTime.foldl_of_invariant (l := fun l : List Congruence => l) (f := fun _ => narrow)
    (fun l i x => x.1.val ≤ ((l.map (·.1)).sum + 1) ^ i ∧ x.2.val ≤ ((l.map (·.1)).sum + 1) ^ i)
    ((small.prod small).mono fun l x ⟨i, le, a, b⟩ => ?_) (fun _ => by simp) (fun l i x c hc ⟨a, b⟩ => ?_)
    (by polytime) (.const (⟨0⟩, ⟨1⟩)) (by polytime)).fst.polyTime
  · have := Nat.pow_le_pow_right (List.map Prod.fst l).sum.succ_pos le
    exact ⟨a.trans this, b.trans this⟩
  have le (t M) := (c.wait_le t M).trans (List.le_sum_of_mem (xs := l.map (·.1)) (List.mem_map_of_mem hc))
  rw [pow_succ']
  exact ⟨(Nat.add_le_add a (Nat.mul_le_mul (le ..) b)).trans_eq (by ring), Nat.mul_le_mul (Nat.succ_le_succ (le ..)) b⟩

end BraidConjugacy
