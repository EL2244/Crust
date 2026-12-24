import Shared.Complexity.WordRAM.Hierarchy.Round
import Shared.Complexity.WordRAM.Hierarchy.Universal
import Shared.Complexity.WordRAM.Fast.Machine

/-! # The time hierarchy theorem for the word RAM

One machine simulates every other with a constant overhead, even if the other has longer words. So the hierarchy is tight. -/

namespace Complexity.WordRAM

open Stack

theorem Stack.stateAt_round (e : ℕ) (l rest : List ℕ) (k : ℕ) : stateAt e (l.length :: (l ++ rest)) ((k + 1) * l.length) =
    l.foldl (exec (envOf e (l.length :: (l ++ rest)))) (stateAt e (l.length :: (l ++ rest)) (k * l.length)) := by
  suffices ∀ i ≤ l.length, stateAt e (l.length :: (l ++ rest)) (k * l.length + i) =
      (l.take i).foldl (exec (envOf e (l.length :: (l ++ rest)))) (stateAt e (l.length :: (l ++ rest)) (k * l.length)) by
    rw [Nat.add_one_mul, this _ le_rfl, List.take_length]
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro (lt : i < l.length)
    rw [← Nat.add_assoc, stateAt, ih lt.le, List.take_succ_eq_append_getElem lt, List.foldl_append]
    exact congrArg _ (by simp [Nat.mod_eq_of_lt lt, List.getElem?_append_left lt, lt])

/-- **Time hierarchy.** Some yes-or-no function `D` takes time `O(n ^ e)` on inputs of length `n`, and every machine needs time
`Ω(n ^ e)` for it on some input of every large length `n`, whose entries are less than `n`. -/
theorem time_hierarchy {e : ℕ} (pos : 0 < e) : ∃ D : List ℕ → ℕ, (∀ x, D x ≤ 1) ∧
    (∃ (U : Machine) (K : ℕ), ∀ x, U.Outputs x [D x] (K * (x.length ^ e + 1))) ∧
    ∀ M : Machine, ∃ C n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ x, x.length = n ∧ (∀ a ∈ x, a < n) ∧ ∀ t, M.Outputs x [D x] t → n ^ e < t * C := by
  refine ⟨diagonal e, fun _ => Nat.sub_le .., ?_, fun M => ?_⟩
  · obtain ⟨U, K, h⟩ := (universal e).exists_machine (ν := Stack.Name.ctorIdx)
      (by rintro (_ | _) (_ | _) h <;> first | rfl | cases h) (2 * (e + 3))
    refine ⟨U, K * 2, fun x => (h x _ _ ((universal_ends e x).of_le ?_)).mono ?_⟩
    · have : 2 ^ x.length.log2 ≤ x.length + 1 := by
        rcases eq_or_ne x.length 0 with eq | ne
        exacts [by simp [eq], (Nat.log2_self_le ne).trans (Nat.le_succ _)]
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith [length_le_scale x]) _
    · have := (Nat.log2_le_self x.length).trans (Nat.le_self_pow pos.ne' _)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨l, b, long, round⟩ := exists_round M.program (M.factor + 1)
  refine ⟨l.length, scale l + 1 + 2 ^ b, fun n large => ?_⟩
  have short := length_le_scale l
  have := Nat.two_pow_pos b
  obtain ⟨x, hx⟩ : ∃ x, x = l.length :: (l ++ List.replicate (n - l.length - 1) 0) := ⟨_, rfl⟩
  have length : x.length = n := by simp [hx]; omega
  have entries (a) (mem : a ∈ x) : a < n := by
    simp only [hx, List.mem_cons, List.mem_append, List.mem_replicate] at mem
    rcases mem with rfl | mem | ⟨-, rfl⟩
    exacts [by omega, by have := le_scale mem; omega, by omega]
  have head : x.getD 0 0 = l.length := by rw [hx]; rfl
  have next := stateAt_round e l (List.replicate (n - l.length - 1) 0)
  rw [← hx] at next
  clear hx
  subst length
  refine ⟨x, rfl, entries, fun t out => Nat.lt_of_not_le fun early => ?_⟩
  have size : scale x = x.length := le_antisymm (scale_le_iff.2 ⟨le_rfl, fun a mem => (entries a mem).le⟩) (length_le_scale x)
  rw [Machine.Outputs, Machine.wordLength, size] at out
  have follows (k : ℕ) (le : k ≤ x.length ^ e) : ∃ m, stateAt e x (k * l.length) = ([], m) ∧
      (M.program.run ((M.factor + 1) * (x.length.log2 + 1)) x [] k).pc ≤ (envOf e x).cap ∧
      Holds (2 ^ (x.length.log2 + 1)) (k + 2) (M.factor + 1 + 3) (M.program.run ((M.factor + 1) * (x.length.log2 + 1)) x [] k) m := by
    induction k with
    | zero =>
      exact ⟨fun _ _ => 0, by rw [Nat.zero_mul]; rfl, Nat.zero_le _, rfl, rfl, rfl, rfl, by simp [Program.run],
        ⟨Nat.two_pow_pos _, le_rfl, by simp, by simp, by simp⟩, by simp [Program.run]⟩
    | succ k ih =>
      obtain ⟨m, state, pc, holds⟩ := ih (by omega)
      have lt : x.length < 2 ^ (x.length.log2 + 1) := Nat.lt_log2_self
      rw [next, state]
      refine round ⟨envOf e x, k + 2, _, m, Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega), ?_, lt.le, fun i => ?_, pc, holds⟩
        (((Nat.le_log2 (by omega)).2 (by omega)).trans (Nat.le_succ _))
      · have := le.trans (Nat.pow_le_pow_left lt.le e)
        have two : 2 ≤ 2 ^ (x.length.log2 + 1) := by omega
        dsimp only [envOf]
        generalize 2 ^ (x.length.log2 + 1) = P at *
        exact (Nat.mul_le_mul_left P (show _ ≤ P ^ e * (P * P) from
          le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul two two)))).trans_eq (by ring)
      · rw [List.getD_eq_getElem?_getD]
        cases h : (envOf e x).x[i]? with
        | none => exact Nat.zero_le _
        | some a => exact ((entries a (List.mem_of_getElem? h)).trans lt).le.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨m, state, -, holds⟩ := follows (x.length ^ e / l.length) (Nat.div_le_self ..)
  have answer := holds.flag
  rw [flag, (out.mono ((Nat.le_div_iff_mul_le long).2 early)).2] at answer
  have opposite : diagonal e x = 1 - m 0 0 := by rw [diagonal, head, state]
  change _ = min (diagonal e x) 1 at answer
  omega

end Complexity.WordRAM
