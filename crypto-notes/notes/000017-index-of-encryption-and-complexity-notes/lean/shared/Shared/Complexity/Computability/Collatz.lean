import Shared.Complexity.Computability.CounterMachines

/-!
# Counter machines and maps like that of Collatz

Following Minsky and Conway, a whole configuration is written as one number, with the counters as exponents. A step is then
a map that is affine on each residue class. Two counters suffice to iterate such a map.
-/

namespace Complexity

open Function

/-- On each residue class modulo some `m`, the map `g` is affine with a positive slope. -/
def IsCollatzLike (g : ℕ → ℕ) : Prop := ∃ m > 0, ∀ r, ∃ a > 0, ∀ x, g (m * x + r) = a * x + g r

/-- The counters as exponents of a single number. -/
theorem exists_exponent_code (k : ℕ) : ∃ (p : Fin k → ℕ) (G : (Fin k → ℕ) → ℕ), (∀ i, 0 < p i) ∧ (∀ c, 0 < G c) ∧
    (∀ c, G c = 1 ↔ c = 0) ∧ (∀ c i, p i ∣ G c ↔ c i ≠ 0) ∧
    (∀ c i, G (fun j => if j = i then c j + 1 else c j) = p i * G c) ∧
    ∃ b, ∀ n, G (fun i => if i.val = 0 then n else 0) = b ^ n := by
  obtain ⟨p, big, co⟩ : ∃ p : Fin k → ℕ, (∀ i, 1 < p i) ∧ ∀ i j, i ≠ j → (p i).Coprime (p j) :=
    ⟨fun i => Nat.fermatNumber i, fun i => Nat.lt_of_succ_lt (Nat.two_lt_fermatNumber i),
      fun _ _ h => Nat.coprime_fermatNumber_fermatNumber (Fin.val_injective.ne h)⟩
  have dvd (c : Fin k → ℕ) (i) : p i ∣ ∏ j, p j ^ c j ↔ c i ≠ 0 := by
    refine ⟨fun h z => (big i).ne' (Nat.Coprime.eq_one_of_dvd ?_ h),
      fun h => (dvd_pow_self _ h).trans (Finset.dvd_prod_of_mem (fun j => p j ^ c j) (Finset.mem_univ i))⟩
    refine Finset.prod_induction _ (p i).Coprime (fun _ _ => Nat.Coprime.mul_right) (Nat.coprime_one_right _) fun j _ => ?_
    rcases eq_or_ne i j with rfl | ne
    · simp [z]
    · exact (co i j ne).pow_right _
  refine ⟨p, fun c => ∏ j, p j ^ c j, fun i => (big i).le, fun c => Finset.prod_pos fun i _ => Nat.pow_pos (big i).le,
    fun c => ⟨fun h => funext fun i => by_contra fun z => ?_, by rintro rfl; simp⟩, dvd, fun c i => ?_,
    ∏ j, if j.val = 0 then p j else 1, fun n => ?_⟩
  · exact (big i).ne' (Nat.dvd_one.1 (h ▸ (dvd c i).2 z))
  · calc ∏ j, p j ^ (if j = i then c j + 1 else c j) = ∏ j, (if j = i then p j else 1) * p j ^ c j :=
          Finset.prod_congr rfl fun j _ => by split <;> ring
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  · rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by dsimp only; split <;> simp

namespace CounterMachine

/-- A counter machine halts with empty counters exactly when a Collatz-like map takes the code of the input to 0. -/
theorem exists_collatz {k : ℕ} (M : CounterMachine k) : ∃ (g : ℕ → ℕ) (d b q : ℕ), IsCollatzLike g ∧ g 0 = 0 ∧
    ∀ n, M.HaltsWith n 0 ↔ ∃ t, g^[t] (d * (b ^ n - 1) + q) = 0 := by
  obtain ⟨p, G, ppos, pos, one, dvd, inc, b, input⟩ := exists_exponent_code k
  obtain ⟨d, hd⟩ : ∃ d, d = M.states + 1 := ⟨_, rfl⟩
  have dpos : 0 < d := by omega
  -- the state is the remainder modulo `d`, and the quotient is one less than the code of the counters
  let code (q : Option (Fin M.states)) (N : ℕ) : ℕ := d * (N - 1) + q.elim 0 (·.val + 1)
  let act (N : ℕ) : Instr (Fin k) (Option (Fin M.states)) → ℕ := fun
    | .inc i q => code q (p i * N)
    | .dec i q z => if p i ∣ N then code q (N / p i) else code z N
  let g (N : ℕ) : ℕ :=
    if h : N % d = 0 then N else act (N / d + 1) (M.instr ⟨N % d - 1, by have := Nat.mod_lt N dpos; omega⟩)
  have code_add (q) {N} (h : 0 < N) (y) : code q (y + N) = d * y + code q N := by
    simp only [code, Nat.add_sub_assoc h, Nat.mul_add, Nat.add_assoc]
  have step (c : M.Config) : g (code c.1 (G c.2)) = code (M.step c).1 (G (M.step c).2) := by
    obtain ⟨_ | q, c⟩ := c
    · simp [g, code, CounterMachine.step]
    have lt : q.val + 1 < d := by omega
    have : g (code (some q) (G c)) = act (G c) (M.instr q) := by
      simp [g, code, Nat.mod_eq_of_lt lt, Nat.mul_add_div dpos, Nat.div_eq_of_lt lt, Nat.sub_add_cancel (pos c)]
    rw [this, CounterMachine.step]
    cases M.instr q with
    | inc i q => simp [act, Instr.exec, inc]
    | dec i q z =>
      by_cases h : c i = 0
      · have : (fun j => if j = i then c j - 1 else c j) = c := funext fun j => by grind
        simp [act, Instr.exec, dvd, h, this]
      · have : G c = p i * G fun j => if j = i then c j - 1 else c j := by
          rw [← inc]; exact congrArg G (funext fun j => by grind)
        simp [act, Instr.exec, h, this, Nat.mul_div_cancel_left _ (ppos i)]
  refine ⟨g, d, b, M.start.val + 1, ?_, by simp [g], fun n => exists_congr fun t => ?_⟩
  · obtain ⟨L, Lpos, hL⟩ : ∃ L > 0, ∀ i, p i ∣ L :=
      ⟨∏ i, p i, Finset.prod_pos fun i _ => ppos i, fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)⟩
    have affine {N} (h : 0 < N) (I) : ∃ a > 0, ∀ x, act (L * x + N) I = a * x + act N I := by
      cases I with
      | inc i q =>
        have := ppos i
        exact ⟨d * p i * L, by positivity, fun x => by
          simp only [act, Nat.mul_add, code_add q (Nat.mul_pos this h), Nat.mul_assoc]⟩
      | dec i q z =>
        have iff (x) : p i ∣ L * x + N ↔ p i ∣ N := Nat.dvd_add_right ((hL i).mul_right x)
        by_cases yes : p i ∣ N
        · obtain ⟨L, rfl⟩ := hL i
          refine ⟨d * L, Nat.mul_pos dpos (Nat.pos_of_mul_pos_left Lpos), fun x => ?_⟩
          simp only [act, iff, ite_eq_left yes]
          rw [Nat.mul_assoc, Nat.mul_add_div (ppos i), code_add q (Nat.div_pos (Nat.le_of_dvd h yes) (ppos i)),
            Nat.mul_assoc]
        · exact ⟨d * L, by positivity, fun x => by simp only [act, iff, ite_eq_right yes, code_add z h, Nat.mul_assoc]⟩
    refine ⟨d * L, by positivity, fun r => ?_⟩
    by_cases h : r % d = 0
    · exact ⟨d * L, by positivity, fun x => by simp [g, Nat.mul_assoc, h]⟩
    obtain ⟨a, apos, ha⟩ := affine (r / d).succ_pos (M.instr ⟨r % d - 1, by have := Nat.mod_lt r dpos; omega⟩)
    exact ⟨a, apos, fun x => by simpa [g, Nat.mul_assoc, h, Nat.mul_add_div dpos, Nat.add_assoc] using ha x⟩
  · have run : g^[t] (d * (b ^ n - 1) + (M.start.val + 1)) = code (M.run n t).1 (G (M.run n t).2) := by
      induction t with
      | zero => exact congrArg (code (some M.start)) (input n).symm
      | succ t ih => rw [iterate_succ_apply', ih, step, CounterMachine.run]
    rw [run]
    obtain ⟨_ | q, c⟩ := M.run n t
    · have := pos c
      simp only [Prod.mk.injEq, true_and, ← one, code, Option.elim, Nat.add_zero, Nat.mul_eq_zero]
      omega
    · simp [code]

end CounterMachine

end Complexity
