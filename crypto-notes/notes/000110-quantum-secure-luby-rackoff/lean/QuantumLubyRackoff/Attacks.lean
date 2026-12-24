import QuantumLubyRackoff.Statements
import QuantumLubyRackoff.Attacks.Sampling
import Shared.Probability.Birthday

/-! # One round fewer is not enough (Sections 2 and 4.1)

Each of the three known attacks builds, from a constant number of queries, a function that has a period in the real world
and is far from having one in the ideal world. Simon's algorithm tells the two apart. -/

noncomputable section
namespace QuantumLubyRackoff.Simon
open Equiv Finset Shared.Quantum
variable {n : ℕ}

/-- Simon's test, with `5 n` runs on the function `g O`, tells the worlds apart. In the ideal world, each value can be drawn
afresh while any other is likely to stay (`fresh`). In all three attacks below, that is done by exchanging one value of the
permutation with its value at a random point. -/
theorem test_separates {X Y Ω J : Type} [Finite Ω] [Nonempty Ω] [Finite J] [Nonempty J] {d : ℕ}
    (g : (X → Y) → Word d → Word n) (ideal : Ω → X → Y) (size : n ≤ d ∧ d ≤ n + 1)
    (fresh : 1 ≤ n → ∀ x, ∃ e : J → Ω → Ω, Redraws e (fun ω => g (ideal ω)) x (2 / 2 ^ n))
    (real : Law (X → Y)) (periodic : 1 ≤ n → ∀ O ∈ real.support, HasPeriod (g O)) :
    1 - 1090 / 2 ^ n ≤ |(real.ex fun O => passes (5 * n) (g O)) - (law ideal).ex fun O => passes (5 * n) (g O)| := by
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  rcases le_or_gt ((2 : ℝ) ^ n) 8 with small | large
  · exact le_trans (sub_nonpos.2 ((one_le_div pos).2 (by norm_num; linarith))) (abs_nonneg _)
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at large)
  have inReal : 1 ≤ real.ex fun O => passes (5 * n) (g O) := real.const_le_ex_support fun O hO => (periodic hn O hO).passes _
  have tail {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ((1 + c) / 2) ^ (5 * n) ≤ (1 / 2 ^ n) ^ 2 + 4 * c ^ 2 := by
    rcases le_total c (1 / 2) with low | high
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [pow_mul, ← one_div_pow, pow_right_comm _ n]
      refine pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (b := 3 / 4) (by positivity) (by linarith) 5).trans ?_) n
      norm_num
    · exact le_add_of_nonneg_of_le (by positivity) ((pow_le_one₀ (by positivity) (by linarith)).trans (by nlinarith))
  have each (s : Word d) (hs : s ≠ 0) :
      ((unif Ω).ex fun ω => ((1 + agreement (g (ideal ω)) s) / 2) ^ (5 * n)) ≤ (1 / 2 ^ n) ^ 2 + 4 * (34 * (2 / 2 ^ n) ^ 2) := by
    refine (Law.ex_mono _ fun ω => tail (c := agreement (g (ideal ω)) s) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)).trans ?_
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    linarith [ex_agreement_sq_le (fresh hn) ((div_le_iff₀ pos).2 (by linarith))
      (by rw [card_word]; exact div_le_div₀ zero_le_two one_le_two pos (pow_le_pow_right₀ one_le_two size.1)) hs]
  have candidates : (#{s : Word d | s ≠ 0} : ℝ) ≤ 2 ^ (n + 1) :=
    (Nat.cast_le.2 (card_le_univ _)).trans ((card_word d).trans_le (pow_le_pow_right₀ one_le_two size.2))
  have inIdeal : ((law ideal).ex fun O => passes (5 * n) (g O)) ≤ 1090 / 2 ^ n := by
    refine ((unif Ω).ex_mono fun ω => passes_le _ _).trans ?_
    rw [Law.ex_sum]
    refine (sum_le_sum fun s hs => each s (mem_filter.1 hs).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right candidates (by positivity)).trans_eq ?_
    push_cast
    field_simp
    ring
  exact le_trans (by linarith) (le_abs_self _)

/-- **The attack.** A value of `g O` costs `q` queries to the oracle `O` (`cheap`). -/
theorem attack {X Y Ω J : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [Finite Ω] [Nonempty Ω] [Finite J] [Nonempty J] {q d : ℕ} (g : (X → Y) → Word d → Word n) (ideal : Ω → X → Y)
    (size : n ≤ d ∧ d ≤ n + 1) (cheap : ∀ x, Computes q (g · x))
    (fresh : 1 ≤ n → ∀ x, ∃ e : J → Ω → Ω, Redraws e (fun ω => g (ideal ω)) x (2 / 2 ^ n)) :
    ∃ A : Attacker X Y, A.queries = 5 * n * q ∧ ∀ real : Law (X → Y),
      (1 ≤ n → ∀ O ∈ real.support, HasPeriod (g O)) → 1 - 1090 / 2 ^ n ≤ advantage A real (law ideal) := by
  obtain ⟨A, queries, test⟩ := exists_test cheap (5 * n)
  exact ⟨A, queries, fun real periodic => by
    simpa only [advantage, accepts, test] using test_separates g ideal size fresh real periodic⟩

/-- An event that happens for at most two points is unlikely. -/
theorem pr_le_of_two {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} (a b : α) (h : ∀ j, j ≠ a → j ≠ b → ¬E j)
    (size : 2 ^ n ≤ (Fintype.card α : ℝ)) : (unif α).pr E ≤ 2 / 2 ^ n := by
  refine ((unif α).pr_le_add (F := (· = a)) (G := (· = b)) fun j => by grind).trans ?_
  rw [pr_unif_eq, pr_unif_eq, ← add_div]
  exact div_le_div₀ zero_le_two (by norm_num) (by positivity) size

/-! ## One Even–Mansour round -/

/-- The function x ↦ E(x) ⊕ P(x) has the period k₀. -/
theorem _root_.QuantumLubyRackoff.one_round_broken : OneRoundBroken := by
  intro n
  obtain ⟨A, queries, wins⟩ := attack (J := Word n) (n := n) (q := 4)
    (fun (O : Point 1 (Word n) → Word n) x => O (none, false, x) + O (some 0, false, x))
    (fun ω : Perm (Word n) × (Fin 1 → Perm (Word n)) => cipherAndRounds ω.1 ω.2) (by omega)
    (fun x => ((Computes.nothing.ask fun _ => (none, false, x)).ask fun _ => (some 0, false, x)).keep fun a => a.1.2 + a.2)
    fun _ x => ⟨fun j ω => (ω.1 * swap x j, ω.2),
      { involutive := fun j ω => by simp [mul_swap_mul_self]
        fresh := fun ω v => pr_le_of_two (ω.1.symm (v + ω.2 0 x)) x
          (by rintro j ne - rfl; simp [cipherAndRounds, bothWays] at ne) (card_word n).ge
        keeps := fun y hy => (Law.pr_eq_zero _ fun ω => not_lt.2 <| pr_le_of_two y y
          (fun j ne _ => by simp [cipherAndRounds, bothWays, swap_apply_of_ne_of_ne hy ne.symm]) (card_word n).ge).trans_le
          (sq_nonneg _) }⟩
  refine ⟨A, by omega, fun keys => wins _ fun hn O hO => ?_⟩
  obtain ⟨k, -, hO⟩ := Law.mem_support_bind.1 hO
  obtain ⟨P, -, rfl⟩ := Law.mem_support_map.1 hO
  show HasPeriod fun x => P 0 (x + k 0) + k 1 + P 0 x
  by_cases zero : k 0 = 0
  · exact ⟨1, fun h => by simpa using congrFun h ⟨0, hn⟩, fun x => by simp only [zero]; cancel_xor⟩
  · exact ⟨k 0, zero, fun x => by cancel_xor⟩

/-! ## Three and four Feistel rounds -/

/-- Both attacks take the plaintexts with any left half and one of two right halves, 0 or Δ = 11…1. -/
def plaintext (x : Word (n + 1)) : Block n := (Fin.tail x, fun _ => x 0)

theorem plaintext_injective (hn : 1 ≤ n) : (plaintext (n := n)).Injective := fun x y h =>
  funext <| Fin.cases (congrFun (congrArg Prod.snd h) ⟨0, hn⟩) (congrFun (congrArg Prod.fst h))

/-- The period pairs the two plaintexts that have the same word `a` after the first round. -/
theorem hasPeriod_of_same (f : Word n → Word n) (g : Block n → Word n) (same : ∀ a r, g (a, r + 1) = g (a, r)) :
    HasPeriod fun x => g (leftRound f (plaintext x)) := by
  refine ⟨Fin.cons 1 (f 0 + f 1), fun h => by simpa using congrFun h 0, fun x => ?_⟩
  have halves : (plaintext x).2 = 0 ∨ (plaintext x).2 = 1 :=
    ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x 0)).imp (fun h => funext fun _ => h) fun h => funext fun _ => h
  show g ((plaintext x).1 + (f 0 + f 1) + f ((plaintext x).2 + 1), (plaintext x).2 + 1) =
    g ((plaintext x).1 + f (plaintext x).2, (plaintext x).2)
  rw [same]
  rcases halves with h | h <;> rw [h] <;> cancel_xor

theorem le_card_block : 2 ^ n ≤ (Fintype.card (Block n) : ℝ) := by
  rw [Fintype.card_prod, Nat.cast_mul, card_word]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)

theorem pr_right_half (π : Perm (Block n)) (r v : Word n) : ((unif (Block n)).pr fun j => (π j).2 + r = v) = 1 / 2 ^ n := by
  rw [pr_unif_equiv π (·.2 + r = v), pr_unif_snd (· + r = v), ← card_word, ← pr_unif_eq (v - r)]
  simp only [eq_sub_iff_add_eq]

/-- Against three rounds, the attacker keeps r ⊕ b = f₂(a) and erases the rest of the ciphertext. -/
def keptOfThree (O : Block n → Block n) (x : Word (n + 1)) : Word n := (O (plaintext x)).2 + (plaintext x).2

theorem redraws_keptOfThree (hn : 1 ≤ n) (x : Word (n + 1)) : Redraws (fun j π => π * swap (plaintext x) j)
    (fun π : Perm (Block n) => keptOfThree π) x (2 / 2 ^ n) where
  involutive j π := mul_swap_mul_self _ _ _
  fresh π v := by
    simp only [keptOfThree, Perm.mul_apply, swap_apply_left, pr_right_half]
    gcongr
    norm_num
  keeps y hy := (Law.pr_eq_zero _ fun π => not_lt.2 <| pr_le_of_two (plaintext y) (plaintext y)
    (fun j ne _ => by simp [keptOfThree, swap_apply_of_ne_of_ne ((plaintext_injective hn).ne hy) ne.symm])
    le_card_block).trans_le (sq_nonneg _)

theorem hasPeriod_keptOfThree (f : Fin 3 → Word n → Word n) : HasPeriod (keptOfThree (feistel f)) :=
  hasPeriod_of_same (f 0) (fun (a, r) => r + f 1 a + r) fun a r => by cancel_xor

theorem _root_.QuantumLubyRackoff.three_rounds_broken : ThreeRoundsBroken := by
  intro n
  obtain ⟨A, queries, wins⟩ := attack (n := n) (q := 2) keptOfThree (fun π : Perm (Block n) => ⇑π) (by omega)
    (fun x => (Computes.nothing.ask fun _ => plaintext x).keep fun a : Unit × Block n => a.2.2 + (plaintext x).2)
    fun hn x => ⟨_, redraws_keptOfThree hn x⟩
  refine ⟨A, by omega, fun _ => wins _ fun _ O hO => ?_⟩
  obtain ⟨f, -, rfl⟩ := Law.mem_support_map (f := fun f : Fin 3 → Word n → Word n => ⇑(feistel f)).1 hO
  exact hasPeriod_keptOfThree f

/-- Encrypt, add Δ to the right half, and decrypt. -/
def thereAndBack (π : Perm (Block n)) : Perm (Block n) := π⁻¹ * Equiv.addRight (0, 1) * π

theorem redraws_thereAndBack (hn : 1 ≤ n) (x : Word (n + 1)) : Redraws (fun j π => π * swap (plaintext x) j)
    (fun π x => (thereAndBack π (plaintext x)).2 + (plaintext x).2) x (2 / 2 ^ n) := by
  have conjugate (π : Perm (Block n)) (u j w : Block n) :
      thereAndBack (π * swap u j) w = swap u j (thereAndBack π (swap u j w)) := rfl
  refine ⟨fun j π => mul_swap_mul_self _ _ _, fun π v => ?_, fun y hy => ?_⟩
  · have moves (j : Block n) : thereAndBack π j ≠ j := fun h => by
      simpa using congrFun (congrArg Prod.snd (π.symm_apply_eq.1 h : π j + (0, 1) = π j)) ⟨0, hn⟩
    refine (Law.pr_le_add _ (F := fun j => thereAndBack π j = plaintext x)
      (G := fun j => (thereAndBack π j).2 + (plaintext x).2 = v) fun j h => or_iff_not_imp_left.2 fun ne => ?_).trans ?_
    · rwa [conjugate, swap_apply_left, swap_apply_of_ne_of_ne ne (moves j)] at h
    · rw [pr_right_half, pr_unif_equiv _ (· = plaintext x), pr_unif_eq, ← one_add_one_eq_two (R := ℝ), add_div]
      exact add_le_add (one_div_le_one_div_of_le (by positivity) (by rw [one_add_one_eq_two]; exact le_card_block)) le_rfl
  · -- The value at `y` stays unless the round trip from `y` ends at `x`, which is very unlikely.
    have ne := (plaintext_injective hn).ne hy
    have two : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
    refine (Law.pr_mono _ (E' := fun π => ∃ c, ∀ i : Bool, π (cond i (plaintext x) (plaintext y)) = cond i (c + (0, 1)) c)
      fun π h => ?_).trans ((Law.pr_exists_le_card_mul_const _ fun c => (pr_perm_forall_eq ?_ ?_).le).trans ?_)
    · have back : thereAndBack π (plaintext y) = plaintext x := by
        by_contra far
        exact h.not_ge <| pr_le_of_two (plaintext y) (thereAndBack π (plaintext y)) (fun j h₁ h₂ => by
          simp [conjugate, swap_apply_of_ne_of_ne ne h₁.symm, swap_apply_of_ne_of_ne far h₂.symm]) le_card_block
      exact ⟨π (plaintext y), Bool.forall_bool.2 ⟨rfl, (π.symm_apply_eq.1 back).symm⟩⟩
    · simp [Function.Injective, ne, ne.symm]
    · have : (1 : Word n) ≠ 0 := fun h => by simpa using congrFun h ⟨0, hn⟩
      simp [Function.Injective, this]
    · have count : ((Fintype.card (Block n)).descFactorial (Fintype.card Bool) : ℝ) =
          (Fintype.card (Block n) - 1) * Fintype.card (Block n) := by
        rw [Fintype.card_bool, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_pred Fintype.card_pos]
      rw [count, Fintype.card_prod, Nat.cast_mul, card_word]
      generalize (2 : ℝ) ^ n = N at two
      have : 4 ≤ N * N := by nlinarith
      rw [mul_one_div, div_pow, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith

/-- Against four rounds, the attacker keeps the XOR of the right half that went in and the one that came back. -/
def keptOfFour (O : Bool × Block n → Block n) (x : Word (n + 1)) : Word n :=
  (O (true, O (false, plaintext x) + (0, 1))).2 + (plaintext x).2

/-- The two plaintexts with the same `a` make the same four entries, paired in two ways. -/
theorem hasPeriod_keptOfFour (f : Fin 4 → Word n → Word n) : HasPeriod (keptOfFour (bothWays (feistel f))) := by
  -- Follow (a, r) through the rounds, add (0, Δ) to the ciphertext, and go back. The attacker keeps Δ + f₂(a) + f₂(a′), where
  -- a′ = a + f₃(b) + f₃(b + Δ). Adding Δ to r only exchanges b and b + Δ, so it does not change this value.
  refine hasPeriod_of_same (f 0) (fun (a, r) =>
    let b := r + f 1 a
    let c := a + f 2 b
    let b' := b + f 3 c + 1 + -f 3 (c + 0)
    b' + -f 1 (c + 0 + -f 2 b') + r) fun a r => ?_
  cancel_xor

theorem _root_.QuantumLubyRackoff.four_rounds_broken : FourRoundsBroken := by
  intro n
  obtain ⟨A, queries, wins⟩ := attack (n := n) (q := 4) keptOfFour bothWays (by omega)
    (fun x => ((Computes.nothing.ask fun _ => (false, plaintext x)).ask fun a : Unit × Block n => (true, a.2 + (0, 1))).keep
      fun a => a.2.2 + (plaintext x).2)
    fun hn x => ⟨_, redraws_thereAndBack hn x⟩
  refine ⟨A, by omega, fun _ => wins _ fun _ O hO => ?_⟩
  obtain ⟨f, -, rfl⟩ := Law.mem_support_map (f := fun f : Fin 4 → Word n → Word n => bothWays (feistel f)).1 hO
  exact hasPeriod_keptOfFour f

/-! ## The hypotheses on the keys are needed -/

/-- Two Even–Mansour rounds are broken if the first key is 0, because the attacker can undo the first round. -/
theorem _root_.QuantumLubyRackoff.two_rounds_need_uniform_keys :
    ∀ n : ℕ, ∃ A : Attacker (Point 2 (Word n)) (Word n), A.queries ≤ 30 * n ∧
      ∀ keys : Law (Fin 3 → Word n), (∀ k ∈ keys.support, k 0 = 0) →
        1 - 1090 / 2 ^ n ≤ advantage A (keys.bind evenMansourReal) evenMansourIdeal := by
  intro n
  obtain ⟨A, queries, wins⟩ := attack (J := Word n) (n := n) (q := 6)
    (fun (O : Point 2 (Word n) → Word n) x => O (none, false, O (some 0, true, x)) + O (some 1, false, x))
    (fun ω : Perm (Word n) × (Fin 2 → Perm (Word n)) => cipherAndRounds ω.1 ω.2) (by omega)
    (fun x => (((Computes.nothing.ask fun _ => (some 0, true, x)).ask fun a : Unit × Word n => (none, false, a.2)).ask
      fun _ => (some 1, false, x)).keep fun a => a.1.2 + a.2)
    fun _ x => ⟨fun j ω => (ω.1 * swap ((ω.2 0).symm x) j, ω.2),
      { involutive := fun j ω => by simp [mul_swap_mul_self]
        fresh := fun ω v => pr_le_of_two (ω.1.symm (v + ω.2 1 x)) x
          (by rintro j ne - rfl; simp [cipherAndRounds, bothWays] at ne) (card_word n).ge
        keeps := fun y hy => (Law.pr_eq_zero _ fun ω => not_lt.2 <| pr_le_of_two ((ω.2 0).symm y) y
          (fun j ne _ => by
            simp [cipherAndRounds, bothWays, swap_apply_of_ne_of_ne ((ω.2 0).symm.injective.ne hy) ne.symm])
          (card_word n).ge).trans_le (sq_nonneg _) }⟩
  refine ⟨A, by omega, fun keys known => wins _ fun hn O hO => ?_⟩
  obtain ⟨k, hk, hO⟩ := Law.mem_support_bind.1 hO
  obtain ⟨P, -, rfl⟩ := Law.mem_support_map.1 hO
  show HasPeriod fun x => P 1 (P 0 ((P 0).symm x + k 0) + k 1) + k 2 + P 1 x
  simp only [known k hk, add_zero, apply_symm_apply]
  by_cases zero : k 1 = 0
  · exact ⟨1, fun h => by simpa using congrFun h ⟨0, hn⟩, fun x => by simp only [zero]; cancel_xor⟩
  · exact ⟨k 1, zero, fun x => by cancel_xor⟩

/-- Five Feistel rounds are broken if the last round function is 0, because they are then four rounds. -/
theorem _root_.QuantumLubyRackoff.five_rounds_need_universal_last :
    ∀ n : ℕ, ∃ A : Attacker (Bool × Block n) (Block n), A.queries ≤ 20 * n ∧
      1 - 1090 / 2 ^ n ≤ twoWayAdvantage A (network ![random, random, random, random, .pure 0]) := by
  refine fun n => (four_rounds_broken n).imp fun A wins => ⟨wins.1, (wins.2 fun _ => random).trans_eq (congrArg _ ?_)⟩
  have first : (fun i : Fin 4 => ![random, random, random, random, Law.pure (0 : Word n → Word n)] i.castSucc) =
      fun _ => random := funext fun | 0 | 1 | 2 | 3 => rfl
  rw [network, network, Law.pi_finSnoc (n := 4), first]
  have idle (f : Fin 4 → Word n → Word n) : feistel (Fin.snoc f 0 : Fin (4 + 1) → Word n → Word n) = feistel f := by
    rw [feistel, Fin.init_snoc, Fin.snoc_last]
    ext x <;> simp [leftRound]
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_map, Law.ex_bind]
  exact Law.ex_congr _ fun f => congrArg φ (idle f).symm

end QuantumLubyRackoff.Simon
