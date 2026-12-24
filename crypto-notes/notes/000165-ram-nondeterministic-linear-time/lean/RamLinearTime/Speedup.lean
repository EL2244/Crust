import RamLinearTime.Statements
import RamLinearTime.Speedup.Verifier
import RamLinearTime.Speedup.Truncate
import RamLinearTime.Background.Growth
import RamLinearTime.Background.Verdict

/-!
# The speedup (Theorem 1.3)

The tests of `Speedup/Verifier.lean` are sound, complete and fast. It remains to choose the word length of the machine that carries them
out, and to have it ignore the bits that an honest certificate does not use.
-/

namespace RamLinearTime

open Complexity.WordRAM

/-- One program carries out all the tests. -/
theorem Verifier.exists_program {M : Machine} {Accepts : Input → ℕ → Prop} (V : Verifier M Accepts) :
    ∃ (p : Program) (K : ℕ), ∀ (x : Input) (t u w : ℕ) (y : List ℕ),
    (scale ([x.length, t] ++ x.entries ++ y ++ [u]) + 2) ^ (K + 1) ≤ 2 ^ w →
      p.Outputs w ([x.length, t] ++ x.entries ++ y ++ [u]) [] (verdict (V.Test x t y u)) (K * (y.length + w + 1)) := by
  let input (a : Input × ℕ × List ℕ × ℕ) := a.1.length :: a.2.1 :: (a.1.entries ++ (a.2.2.1 ++ [a.2.2.2]))
  obtain ⟨hn, rest⟩ := (listed_input input fun a => a.2.2.1.length).uncons
  obtain ⟨ht, rest⟩ := rest.uncons
  obtain ⟨hx, rest⟩ := rest.unappend hn
  obtain ⟨hy, hu⟩ := rest.unappend ((rest.length.sub (ConstTime.const _ 1)).congr (by simp))
  obtain ⟨p, K, h⟩ := (V.decided_test (x := (·.1)) (t := (·.2.1)) (y := (·.2.2.1)) (u := (·.2.2.2)) (input := input)
    hx ht hy hu.uncons.1 fun _ => le_rfl).exists_program
  refine ⟨p, K, fun x t u w y fits => ?_⟩
  rw [show [x.length, t] ++ x.entries ++ y ++ [u] = input (x, t, y, u) by simp [input]] at fits ⊢
  have log : (scale (input (x, t, y, u))).log2 ≤ w :=
    log2_le_of_le_two_pow ((Nat.le_add_right ..).trans ((Nat.le_self_pow K.add_one_ne_zero _).trans fits))
  exact (h (x, t, y, u) w ((Nat.pow_le_pow_right (by omega) K.le_succ).trans fits)).mono (by gcongr)

/-- The machine that carries out the tests, on the remainders of `y` and `u` modulo `R = n ^ 2 ^ k`. -/
theorem Verifier.exists_machine {M : Machine} {Accepts : Input → ℕ → Prop} (V : Verifier M Accepts) (k : ℕ) :
    ∃ (M' : Machine) (K : ℕ), ∀ x : Input,
    let R := x.length ^ 2 ^ k
    let w := M'.wordLength x.entries
    R ≤ 2 ^ w ∧ ∀ t m, x.length + t + m < R → ∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w,
      M'.program.Outputs w ([x.length, t] ++ x.entries ++ y ++ [u]) [] (verdict (V.Test x t (y.map (· % R)) (u % R)))
        (K * (m + (x.length.log2 + 1))) := by
  obtain ⟨p, K, tests⟩ := V.exists_program
  obtain ⟨p', truncates⟩ := exists_truncating p k
  have := polynomial_self Input.length
  obtain ⟨c, long⟩ := exists_lt_pow (n := Input.length) Input.two_le fun x => (2 * x.length ^ 2 ^ k + 2) ^ (K + 1)
  refine ⟨⟨p', c⟩, k + 1 + 2 * K * (c + 2), fun x => ?_⟩
  intro R w
  have length : w = (c + 1) * (x.length.log2 + 1) := by simp only [w, Machine.wordLength, x.scale_eq]
  have fits : (2 * R + 2) ^ (K + 1) ≤ 2 ^ w := (long x).le.trans <| by
    rw [length, pow_mul']
    exact (Nat.pow_le_pow_left Nat.lt_log2_self.le c).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) c.le_succ)
  have word : 2 * R + 2 ≤ 2 ^ w := (Nat.le_self_pow K.add_one_ne_zero _).trans fits
  refine ⟨by omega, fun t m small y ⟨hm, hy⟩ u hu => ?_⟩
  have two : 2 ≤ x.length := x.two_le
  have entries : ∀ a ∈ x.entries, a < x.length := x.small
  have reduced : ([x.length, t] ++ x.entries ++ y ++ [u]).map (· % R) = [x.length, t] ++ x.entries ++ y.map (· % R) ++ [u % R] := by
    rw [List.map_append, List.map_append, map_mod_of_lt (l := _ ++ x.entries) (by clear * - entries small; simp; grind)]
    rfl
  have le (a : ℕ) : a % R ≤ 2 * R := (Nat.mod_lt _ (by omega)).le.trans (by omega)
  have out := tests x t (u % R) w (y.map (· % R)) (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right
    (scale_le_iff.2 ⟨by simp [Input.length] at small two ⊢; omega, by clear * - le entries small; simp; grind⟩) 2) _) fits)
  rw [← reduced, List.length_map, hm] at out
  refine (truncates (show R < 2 ^ w by omega) (by clear * - hy hu entries small word; simp; grind) out).mono ?_
  rw [length]
  generalize x.length.log2 = l
  ring_nf
  omega

/-- All that a test is concerned with is polynomial in `n`. -/
theorem Verifier.exists_power {M : Machine} {Accepts : Input → ℕ → Prop} (V : Verifier M Accepts) (d : ℕ) :
    ∃ k, ∀ (x : Input) (t m : ℕ), t ≤ x.length ^ d → m ≤ (V.C + 1) * t →
      x.length + t + m + (t + 1) * (t + 1) + V.bound x t m ^ V.C < x.length ^ 2 ^ k := by
  let α := {a : Input × ℕ × ℕ // a.2.1 ≤ a.1.length ^ d ∧ a.2.2 ≤ (V.C + 1) * a.2.1}
  let n (a : α) := a.1.1.length
  have hn : (polynomial n).Num fun a => a.1.1.length := polynomial_self n
  have ht : (polynomial n).Num fun a => a.1.2.1 := polynomial_of_le _ fun a => a.2.1
  have hm : (polynomial n).Num fun a => a.1.2.2 := polynomial_of_le _ fun a => a.2.2
  have words := polynomial_words hn M
  obtain ⟨k, h⟩ := exists_lt_pow (n := n) (fun a => a.1.1.two_le)
    (fun ⟨(x, t, m), _⟩ => x.length + t + m + (t + 1) * (t + 1) + V.bound x t m ^ V.C)
    (by dsimp only [Verifier.bound, Verifier.values]; const_time)
  exact ⟨k, fun x t m ht hm => (h ⟨(x, t, m), ht, hm⟩).trans_le
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt x.two_le) Nat.lt_two_pow_self.le)⟩

/-- **Theorem 1.3.** -/
theorem speedup : Speedup := by
  intro M d
  obtain ⟨V⟩ := (follower M).nonempty_verifier
  -- The names of the tests and the words of an honest certificate are less than some `R = n ^ 2 ^ k`.
  obtain ⟨k, short⟩ := V.exists_power d
  obtain ⟨M', K, machine⟩ := V.exists_machine k
  refine ⟨M', V.C + 1, K * 5, fun x t lower upper => ?_⟩
  intro m w Says
  have two : 2 ≤ t := x.two_le.trans lower
  have long : (V.C + 1) * t ≤ m * logStar t := (certificateLength_le_iff two).1 le_rfl
  rw [Nat.add_one_mul] at long
  replace short := short x t m upper (certificateLength_le two)
  obtain ⟨word : _ ≤ 2 ^ w, tests⟩ := machine x
  generalize x.length ^ 2 ^ k = R at short word tests
  have answers {y u} (hy : y ∈ strings (2 ^ w) m) (hu : u < 2 ^ w) := (tests t m (by omega) y hy u hu).mono (t' := K * 5 * m) <| by
    have := log2_le_of_le_mul_logStar (n := x.length) (m := m) x.two_le lower (by omega)
    exact (Nat.mul_le_mul_left K (by omega)).trans_eq (Nat.mul_assoc ..).symm
  refine ⟨fun y hy u hu => outputs_one_or_zero (answers hy hu), fun accepts => ?_, fun ⟨y, hy, passes⟩ => ?_⟩
  · obtain ⟨y, ⟨length, small⟩, passes⟩ := V.exists_certificate (x := x) (m := m) two (by omega) accepts
    have hy : y ∈ strings (2 ^ w) m := ⟨length, fun a mem => (small a mem).trans_le (by omega)⟩
    have same : y.map (· % R) = y := map_mod_of_lt fun a mem => (small a mem).trans (by omega)
    exact ⟨y, hy, fun u hu => (outputs_one_iff (answers hy hu)).2 (same.symm ▸ passes _)⟩
  · refine V.accepts_of_tests (y := y.map (· % R)) fun u lt => ?_
    simpa only [Nat.mod_eq_of_lt (show u < R by omega)] using (outputs_one_iff (answers hy (by omega))).1 (passes u (by omega))

end RamLinearTime
