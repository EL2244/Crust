import BackdooredHashes.Games.Properties
import BackdooredHashes.Iteration
import BackdooredHashes.LowerBound.Parity
import Shared.Cryptography.Asymptotics
import Shared.Probability.Basic

/-!
# Checks on the model

The security theorems would say little if the backdoors of the model were weak, or if no attack could ever succeed. Here
we check that one short backdoor answer breaks either hash function alone, that the XOR too is broken by an attacker who
receives enough bits, and that an attacker can relay any conversation between the backdoors. We also check that each
notion of security is met by one example and failed by another, that finitely many coin values lose nothing, and that
the conditions of the theorems are needed and are met by the usual parameters.
-/

namespace BackdooredHashes
open Cryptography Shared MeasureTheory

/-! ## The backdoors -/

/-- One backdoor query of `κ` bits inverts either hash function alone. -/
theorem backdoor_inverts (κ m : ℕ) (i : Fin 2) (y : Word m) :
    ∃ A : QueryAlg (Query (2 ^ κ) m) (List Bit) (Fin (2 ^ κ)), A.AtMost 1 ∧ A.CostsAtMost Query.bits κ ∧
      ∀ H : Fin 2 → Table (2 ^ κ) m, (∃ a, H i a = y) → H i (A.run (oracles H)) = y := by
  obtain ⟨A, once, short, run⟩ := exists_backdoor_query κ (by simp) i fun h : Table (2 ^ κ) m => Function.invFun h y
  exact ⟨A, once, short, fun H hit => run H ▸ Function.invFun_eq hit⟩

/-- One backdoor query of `2 κ` bits finds a collision in either hash function alone, if it shrinks its input. -/
theorem backdoor_finds_collision {κ m : ℕ} (shrinks : m < κ) (i : Fin 2) :
    ∃ A : QueryAlg (Query (2 ^ κ) m) (List Bit) (Fin (2 ^ κ) × Fin (2 ^ κ)),
      A.AtMost 1 ∧ A.CostsAtMost Query.bits (2 * κ) ∧ ∀ H,
        let (a, b) := A.run (oracles H)
        a ≠ b ∧ H i a = H i b := by
  choose pair collides using exists_collision (Fintype.card_fin (2 ^ κ)) shrinks
  obtain ⟨A, once, short, run⟩ := exists_backdoor_query (2 * κ) (by simp [two_mul, pow_add]) i pair
  exact ⟨A, once, short, fun H => run H ▸ collides (H i)⟩

/-- The number of bits matters. An attacker who can receive the whole first table shows it to the second backdoor, and
always gets a collision in the XOR. -/
theorem long_answer_breaks_xor {κ m : ℕ} (shrinks : m < κ) :
    ∃ A : Attack (2 ^ κ) m (Fin (2 ^ κ) × Fin (2 ^ κ)),
      A.ReceivesAtMost (m * 2 ^ κ + 2 * κ) ∧ collisionProbability A = 1 := by
  choose pair collides using exists_collision (Fintype.card_fin (2 ^ κ)) shrinks
  obtain ⟨A, -, shortA, runA⟩ := exists_backdoor_query (m * 2 ^ κ) (by simp [pow_mul]) 0 fun h : Table (2 ^ κ) m => h
  choose B _ shortB runB using fun first : Table (2 ^ κ) m =>
    exists_backdoor_query (2 * κ) (by simp [two_mul, pow_add]) 1 fun second => pair (first + second)
  refine ⟨Law.pure (A.bind B), by simpa [Attack.ReceivesAtMost] using shortA.bind shortB, ?_⟩
  refine (Law.ex_congr _ fun H => Law.pr_eq_one_iff.2 fun found possible => ?_).trans (Law.ex_const _ 1)
  obtain rfl : found = pair (H 0 + H 1) := by simpa [Attack.output, runA, runB] using possible
  exact collides _

/-- The first bits of a conversation between the two backdoors. What has been said so far determines the next `speaker`,
who may `say` any function of it and of its own table. -/
def conversation {N m : ℕ} (speaker : List Bit → Fin 2) (say : List Bit → Table N m → Bit) (H : Fin 2 → Table N m) :
    ℕ → List Bit
  | 0 => []
  | q + 1 =>
    let said := conversation speaker say H q
    said ++ [say said (H (speaker said))]

/-- An attacker who receives `q` bits can relay any conversation of `q` bits, however often the speaker changes. -/
theorem attacker_relays_conversation {N m : ℕ} (speaker : List Bit → Fin 2) (say : List Bit → Table N m → Bit) (q : ℕ) :
    ∃ A : QueryAlg (Query N m) (List Bit) (List Bit),
      A.CostsAtMost Query.bits q ∧ ∀ H, A.run (oracles H) = conversation speaker say H q := by
  choose B _ shortB runB using fun said => exists_backdoor_query 1 (by simp) (speaker said) (say said)
  induction q with
  | zero => exact ⟨.ret [], trivial, fun _ => rfl⟩
  | succ q ih =>
    obtain ⟨A, shortA, runA⟩ := ih
    exact ⟨A.bind fun said => (B said).map (said ++ [·]), shortA.bind fun _ => (shortB _).map _,
      fun H => by simp [conversation, runA, runB]⟩

/-! ## The two worlds -/

/-- The worlds match. A simulator that may read the whole random oracle is never caught. -/
theorem reading_everything_simulates (N m : ℕ) :
    ∃ S : BackdoorSimulator N m, ∀ D : Distinguisher N m, QueriesAtMost S D N ∧ advantage S D = 0 := by
  obtain ⟨all, few, reads⟩ := HasQueries.pi (Q := Fin N) (R := Word m) HasQueries.query
  -- It draws the first table, reads the oracle once, and takes the difference as the second table.
  let S : BackdoorSimulator N m :=
    { State := Table N m × Option (Table N m)
      init := (unif (Table N m)).map (·, none)
      step := fun s query => (s.2.elim all .ret).map fun RO => (oracles ![s.1, RO - s.1] query, s.1, some RO) }
  have after (RO h : Table N m) (d : Test N m) :
      S.run RO d (h, some RO) = d.run (Sum.map RO (oracles ![h, RO - h])) ∧ S.queries RO d (h, some RO) = 0 := by
    induction d with
    | ret b => exact ⟨rfl, rfl⟩
    | ask query k ih => cases query <;> simpa [S, Simulator.run, Simulator.queries] using ih _
  have before (RO h : Table N m) (d : Test N m) :
      S.run RO d (h, none) = d.run (Sum.map RO (oracles ![h, RO - h])) ∧ S.queries RO d (h, none) ≤ N := by
    induction d with
    | ret b => exact ⟨rfl, Nat.zero_le _⟩
    | ask query k ih =>
      cases query
      · exact ih _
      · have step : S.step (h, none) = fun query => all.map fun RO => (oracles ![h, RO - h] query, h, some RO) := rfl
        simpa [Simulator.run, Simulator.queries, step, reads, after] using few.length_le RO
  refine ⟨S, fun D => ⟨fun d _ RO coins drawn => ?_, abs_eq_zero.2 (sub_eq_zero.2 (D.ex_congr fun d => ?_))⟩⟩
  · obtain ⟨h, -, rfl⟩ := Law.mem_support_map.1 drawn
    exact Nat.cast_le.2 (before RO h d).2
  · let split : Table N m × Table N m ≃ (Fin 2 → Table N m) :=
      ⟨fun p => ![p.2, p.1 - p.2], fun H => (xorCombiner H, H 0), fun p => by simp [xorCombiner],
        fun H => funext fun i => by fin_cases i <;> simp [xorCombiner]⟩
    rw [← pr_unif_equiv split, pr_unif_prod]
    refine Law.ex_congr _ fun RO => Law.pr_congr _ fun h => ?_
    simp [split, xorCombiner, (before RO h d).1]

/-- The XOR matters. With the first hash function as the construction, one backdoor query and two construction queries
always show a collision, and a simulator with `T` queries can rarely match that. -/
theorem one_hash_is_not_simulated {κ m : ℕ} (shrinks : m < κ) :
    ∃ d : Test (2 ^ κ) m, ReceivesAtMost (Law.pure d) (2 * κ + 2 * m) ∧
      (∀ H, d.run (Sum.map (H 0) (oracles H)) = true) ∧ ∀ (S : BackdoorSimulator (2 ^ κ) m) (T : ℕ),
        QueriesAtMost S (Law.pure d) T → idealWorld S (Law.pure d) ≤ (T + 2).choose 2 / 2 ^ m := by
  obtain ⟨A, -, short, finds⟩ := backdoor_finds_collision shrinks 0
  let check (p : Fin (2 ^ κ) × Fin (2 ^ κ)) : Test (2 ^ κ) m :=
    .ask (.inl p.1) fun y => .ask (.inl p.2) fun y' => .ret (p.1 ≠ p.2 ∧ y = y')
  have costs {q} {A : QueryAlg (Query (2 ^ κ) m) (List Bit) (Fin (2 ^ κ) × Fin (2 ^ κ))}
      (h : A.CostsAtMost Query.bits q) :
      (A.onRight : QueryAlg (Fin (2 ^ κ) ⊕ _) (Word m ⊕ _) _).CostsAtMost (Sum.elim (fun _ => m) Query.bits) q := by
    induction A generalizing q with
    | ret _ => trivial
    | ask _ _ ih => exact ⟨h.1, fun _ => ih _ (h.2 _)⟩
  refine ⟨A.onRight.bind check, fun d hd => ?_, fun H => by simpa [check] using finds H, fun S T few => ?_⟩
  · obtain rfl : d = _ := by simpa using hd
    exact (costs short).bind fun p => by simp [check, two_mul]
  refine (Law.ex_comm (unif _) S.init _).trans_le (S.init.ex_le_const_support fun s hs => ?_)
  have bound := (((S.wrap A s).map Prod.fst).atMost_cutOff (0, 0) T).pr_output_collision_le
  have short (RO) : (((S.wrap A s).map Prod.fst).cutOff (fun _ => 1) (0, 0) T).run RO = ((S.wrap A s).run RO).1 := by
    have total := few (A.onRight.bind check) (by simp) RO s hs
    rw [S.queries_onRight_bind] at total
    norm_cast at total
    rw [(QueryAlg.cutOff_of_le _ (by simpa using le_of_add_le_left total)).1, QueryAlg.run_map]
  simp only [short] at bound
  refine (Law.pr_congr _ fun RO => ?_).trans_le (bound.trans_eq (by simp))
  simp [S.run_onRight_bind, check, Simulator.run]

/-- Coins of any kind give a simulator nothing more. If it is drawn from an arbitrary probability space, then some
simulator whose coins take finitely many values is accepted with the same probability. So the lower bounds cover it. -/
theorem simulator_with_any_coins {N m : ℕ} {D : Distinguisher N m} {T : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → BackdoorSimulator N m) (few : ∀ ω, QueriesAtMost (S ω) D T)
    (defined : Integrable (fun ω => idealWorld (S ω) D) μ) :
    ∃ S', QueriesAtMost S' D T ∧ idealWorld S' D = ∫ ω, idealWorld (S ω) D ∂μ := by
  obtain ⟨low, below⟩ := exists_le_integral defined
  obtain ⟨high, above⟩ := exists_integral_le defined
  obtain ⟨p', p, p1, p0, total, mean⟩ := Icc_subset_segment ⟨below, above⟩
  obtain rfl : p' = 1 - p := eq_sub_of_add_eq total
  -- Toss one biased coin, and follow one of two simulators.
  let pick (b : Bool) := S (if b then high else low)
  let S' : BackdoorSimulator N m :=
    { State := Σ b, (pick b).State
      init := (coin p).bind fun b => (pick b).init.map (⟨b, ·⟩)
      step := fun s query => ((pick s.1).step s.2 query).map fun r => (r.1, ⟨s.1, r.2⟩) }
  have follows (RO b) (d : Test N m) (s) :
      S'.run RO d ⟨b, s⟩ = (pick b).run RO d s ∧ S'.queries RO d ⟨b, s⟩ = (pick b).queries RO d s := by
    induction d generalizing s with
    | ret _ => exact ⟨rfl, rfl⟩
    | ask query k ih => cases query <;> simp [S', Simulator.run, Simulator.queries, ih]
  refine ⟨S', fun d hd RO coins drawn => ?_, ?_⟩
  · obtain ⟨b, -, drawn⟩ := Law.mem_support_bind.1 drawn
    obtain ⟨s, hs, rfl⟩ := Law.mem_support_map.1 drawn
    exact (follows RO b d s).2 ▸ few _ d hd RO s hs
  · rw [← mean]
    simp only [idealWorld, S', Law.pr_bind, Law.pr_map, ex_coin p0 (sub_nonneg.1 p1), Law.ex_add, Law.ex_const_mul]
    simp only [S', follows]
    simp [pick, add_comm]

/-- The same goes for distinguishers, so Theorem 1.1 covers those with coins of any kind. -/
theorem distinguisher_with_any_coins {N m q : ℕ} {S : BackdoorSimulator N m} {δ : ℝ}
    (fools : ∀ D, ReceivesAtMost D q → advantage S D ≤ δ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Ω → Distinguisher N m) (short : ∀ ω, ReceivesAtMost (D ω) q)
    (real : Integrable (fun ω => realWorld (D ω)) μ) (ideal : Integrable (fun ω => idealWorld S (D ω)) μ) :
    |∫ ω, realWorld (D ω) ∂μ - ∫ ω, idealWorld S (D ω) ∂μ| ≤ δ := by
  rw [← integral_sub real ideal]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => realWorld (D ω) - idealWorld S (D ω))
    (.of_forall fun ω => fools _ (short ω))

/-! ## The three properties -/

/-- An attacker who can receive the whole first table also inverts the XOR every time. -/
theorem long_answer_inverts_xor (κ m : ℕ) :
    ∃ A : Word m → Attack (2 ^ κ) m (Fin (2 ^ κ)),
      (∀ y, (A y).ReceivesAtMost (m * 2 ^ κ + κ)) ∧ inversionProbability A = 1 := by
  obtain ⟨A, -, shortA, runA⟩ := exists_backdoor_query (m * 2 ^ κ) (by simp [pow_mul]) 0 fun h : Table (2 ^ κ) m => h
  choose B _ shortB runB using fun (y : Word m) (first : Table (2 ^ κ) m) =>
    exists_backdoor_query κ (by simp) 1 fun second => Function.invFun (first + second) y
  refine ⟨fun y => Law.pure (A.bind (B y)), fun y => by simpa [Attack.ReceivesAtMost] using shortA.bind (shortB y), ?_⟩
  refine (Law.ex_congr _ fun H => (Law.ex_congr _ fun a => Law.pr_eq_one_iff.2 fun b possible => ?_).trans
    (Law.ex_const _ 1)).trans (Law.ex_const _ 1)
  obtain rfl : b = Function.invFun (xorCombiner H) (xorCombiner H a) := by
    simpa [Attack.output, runA, runB, xorCombiner] using possible
  exact Function.invFun_eq ⟨a, rfl⟩

/-- It also tells a value of the XOR from a uniform string, if the XOR stretches its input. -/
theorem long_answer_recognizes_xor (N m : ℕ) [NeZero N] :
    ∃ A : Word m → Attack N m Bool,
      (∀ y, (A y).ReceivesAtMost (m * N + 1)) ∧ 1 - N / 2 ^ m ≤ pseudorandomnessAdvantage A := by
  obtain ⟨A, -, shortA, runA⟩ := exists_backdoor_query (m * N) (by simp [pow_mul]) 0 fun h : Table N m => h
  choose B _ shortB runB using fun (y : Word m) (first : Table N m) =>
    exists_backdoor_query 1 (by simp) 1 fun second : Table N m => decide (∃ a, y = (first + second) a)
  refine ⟨fun y => Law.pure (A.bind (B y)), fun y => by simpa [Attack.ReceivesAtMost] using shortA.bind (shortB y), ?_⟩
  have rare (z : Table N m) : ((unif (Word m)).pr fun y => ∃ a, y = z a) ≤ N / 2 ^ m := by
    simpa [div_eq_mul_inv] using (unif (Word m)).pr_exists_le_card_mul_const fun a => (pr_unif_eq (z a)).le
  refine le_trans ?_ (le_abs_self _)
  refine sub_le_sub (Law.const_le_ex _ fun H => Law.const_le_ex _ fun a => ?_) (Law.ex_le_const _ fun H => ?_)
  · exact (Law.pr_eq_one_iff.2 fun _ possible => by simp_all [Attack.output, xorCombiner]; exact ⟨a, rfl⟩).ge
  · refine (Law.pr_congr _ fun y => ?_).trans_le (rare (xorCombiner H))
    simp [runA, runB, xorCombiner]

/-- The XOR collides at two given inputs as often as a random oracle does. -/
theorem pr_xor_collides {N m : ℕ} {a b : Fin N} (ne : a ≠ b) :
    ((unif (Fin 2 → Table N m)).pr fun H => xorCombiner H a = xorCombiner H b) = 1 / 2 ^ m := by
  let gap : (Fin 2 → Table N m) →+ Word m := .mk' (fun H => xorCombiner H a - xorCombiner H b) fun H H' => by
    simp only [xorCombiner, Pi.add_apply]
    abel
  have onto : Function.Surjective gap := fun w => ⟨![Pi.single a w, 0], by simp [gap, xorCombiner, ne.symm]⟩
  simpa [gap, sub_eq_zero] using pr_eq_of_unif (law_of_surjective gap onto) 0

private theorem pr_xor_hits {N m : ℕ} [NeZero N] (b : Fin N) :
    ((unif (Fin 2 → Table N m)).ex fun H => (unif (Fin N)).pr fun a => xorCombiner H b = xorCombiner H a) =
      1 / N + (1 - 1 / N) / 2 ^ m := by
  have each (a : Fin N) : ((unif (Fin 2 → Table N m)).pr fun H => xorCombiner H b = xorCombiner H a) =
      if a = b then 1 else 1 / 2 ^ m := by
    split_ifs with same
    · simp [same]
    · exact pr_xor_collides (Ne.symm same)
  refine (Law.ex_comm _ _ _).trans ((Law.ex_congr _ each).trans ?_)
  rw [Law.ex_ite, pr_unif_eq, Fintype.card_fin]
  ring

/-- The conditions on `N` and `m` are needed. Guessing inverts with probability about `1 / N + 2⁻ᵐ` and collides with
probability `2⁻ᵐ`, and one value of each hash function recognizes the XOR with advantage about `1 / N`. -/
theorem conditions_are_needed (N m : ℕ) [NeZero N] :
    (∃ A : Word m → Attack N m (Fin N), (∀ y, (A y).ReceivesAtMost 0) ∧
      inversionProbability A = 1 / N + (1 - 1 / N) / 2 ^ m) ∧
    (∃ A : Word m → Attack N m Bool, (∀ y, (A y).ReceivesAtMost (2 * m)) ∧
      pseudorandomnessAdvantage A = 1 / N * (1 - 1 / 2 ^ m)) ∧
    (2 ≤ N → ∃ A : Attack N m (Fin N × Fin N), A.ReceivesAtMost 0 ∧ collisionProbability A = 1 / 2 ^ m) := by
  refine ⟨⟨fun _ => Law.pure (.ret 0), by simp [Attack.ReceivesAtMost], pr_xor_hits 0⟩, ?_, fun two => ?_⟩
  · choose A _ short run using fun i => exists_backdoor_query m (card_word m).le i fun h : Table N m => h 0
    refine ⟨fun y => Law.pure ((A 0).bind fun u => (A 1).map fun w => decide (u + w = y)), fun y => ?_, ?_⟩
    · simpa [Attack.ReceivesAtMost, two_mul] using (short 0).bind fun _ => (short 1).map _
    have accepts (H : Fin 2 → Table N m) (y : Word m) : (Attack.output (Law.pure ((A 0).bind fun u => (A 1).map fun w =>
        decide (u + w = y))) H).pr (· = true) = (Law.pure y).pr (xorCombiner H 0 = ·) := by
      simp [Attack.output, run, xorCombiner, Law.pr_pure]
    have real : ((unif (Fin 2 → Table N m)).ex fun H => (unif (Fin N)).ex fun a =>
        (Law.pure (xorCombiner H a)).pr (xorCombiner H 0 = ·)) = _ := pr_xor_hits 0
    have ideal (w : Word m) : ((unif (Word m)).ex fun y => (Law.pure y).pr (w = ·)) = 1 / 2 ^ m :=
      ((unif (Word m)).pr_congr fun _ => eq_comm).trans (by simpa using pr_unif_eq w)
    have one_le : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    simp only [pseudorandomnessAdvantage, accepts, real, ideal, Law.ex_const]
    rw [show 1 / (N : ℝ) + (1 - 1 / N) / 2 ^ m - 1 / 2 ^ m = 1 / N * (1 - 1 / 2 ^ m) by ring]
    exact abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ((div_le_one (by positivity)).2 one_le)))
  · have ne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, two⟩ := by simp
    refine ⟨Law.pure (.ret (⟨0, by omega⟩, ⟨1, two⟩)), by simp [Attack.ReceivesAtMost], ?_⟩
    exact Eq.trans (Law.pr_congr _ fun H => and_iff_right ne) (pr_xor_collides ne)

/-! ## Games -/

/-- The game of finding a collision meets the hypothesis of Corollary 9.2 when the output has `κ` bits. -/
theorem collision_game_is_secure (N : ℕ → ℕ) :
    SecureWithRandomOracle (fun κ => (Challenge.collision (N κ) κ).map Challenge.game) fun _ => 0 := by
  intro B t ht few
  refine (Negligible.inv_two_pow.poly_mul ((ht.add (.const 2)).choose_const 2)).of_le (.of_forall fun κ => ?_)
  rw [abs_of_nonneg (le_max_left _ _), sub_zero]
  exact max_le (by positivity) ((Challenge.collision_hard _ _ _).winning_le (few κ))

open LowerBound in
/-- The backdoors count in games, and the bound on the game's evaluations is needed. Guessing the parity of the whole
table is hard with a random oracle, and takes two bits with backdoors. -/
theorem parity_game_does_not_transfer : ∃ G : ∀ κ, SingleStageGame (2 ^ κ) 1 Unit Bit,
    (SecureWithRandomOracle G fun _ => 1 / 2) ∧ ¬SecureWithBackdoors G fun _ => 1 / 2 := by
  choose all _ reads using fun κ => HasQueries.pi (Q := Fin (2 ^ κ)) (R := Word 1) HasQueries.query
  let g (κ : ℕ) : QueryAlg (Fin (2 ^ κ) ⊕ Unit) (Word 1 ⊕ Bit) Bool := .ask (.inr ()) (Sum.elim (fun _ => .ret false)
    fun guess => (all κ).onLeft.bind fun table => .ret (guess = parity table Finset.univ))
  have plays (κ) {Q R : Type} (hash) (O : Q → R) (A : Attacker Unit Bit Q R) (s) :
      (play hash O A (g κ) s).won = decide (((A.step s ()).run O).1 = parity hash Finset.univ) ∧
        (play hash O A (g κ) s).queries = (A.step s ()).asked O := by
    simp [g, play, Challenge.play_onLeft, reads]
  refine ⟨fun κ => Law.pure (g κ), fun B t ht few => ?_, fun secure => ?_⟩
  · refine (Negligible.inv_two_pow.poly_mul ht).of_le (.of_forall fun κ => ?_)
    rw [abs_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) (sub_le_iff_le_add.2 (((unif (Table (2 ^ κ) 1)).ex_comm (B κ).init fun RO s =>
      winning (.pure (play RO RO (B κ) (g κ) s))).trans_le ((B κ).init.ex_le_const_support fun s hs => ?_)))
    have wrong := le_pr_ne_parity ((B κ).step s ()) Prod.fst Finset.univ
    have rare : ((unif (Table (2 ^ κ) 1)).pr fun RO => Finset.univ ⊆ (((B κ).step s ()).asked RO).toFinset) ≤
        t κ * (1 / 2 ^ κ) := Law.ex_le_const _ fun RO => by
      split_ifs with everything
      · have short := few κ _ (Games.mem_support_playRandomOracle.2 ⟨RO, g κ, by simp, s, hs, rfl⟩)
        have := (Finset.card_le_card everything).trans ((List.toFinset_card_le _).trans ((plays ..).2 ▸ short))
        rw [mul_one_div, one_le_div (by positivity)]
        exact_mod_cast (by simpa using this : 2 ^ κ ≤ t κ)
      · positivity
    have nonneg : (0 : ℝ) ≤ t κ * (1 / 2 ^ κ) := by positivity
    have wins : ((unif (Table (2 ^ κ) 1)).ex fun RO => winning (.pure (play RO RO (B κ) (g κ) s))) =
        (unif (Table (2 ^ κ) 1)).pr fun RO => (((B κ).step s ()).run RO).1 = parity RO Finset.univ :=
      Law.pr_congr _ fun RO => by simp [plays]
    rw [Law.pr_not] at wrong
    linarith
  · choose A _ short run using fun κ i =>
      exists_backdoor_query 1 (by simp) i fun h : Table (2 ^ κ) 1 => parity h Finset.univ
    let both (κ) := (A κ 0).bind fun u => (A κ 1).map fun w => (u + w, ())
    have small := secure (fun κ => ⟨Unit, Law.pure (), fun _ _ => both κ⟩) _ (.const 2) fun κ e he => by
      obtain ⟨H, _, hg, s, -, rfl⟩ := Games.mem_support_playBackdoored.1 he
      obtain rfl : _ = g κ := by simpa using hg
      exact (plays ..).2 ▸ ((short κ 0).bind fun _ => (short κ 1).map _).sum_le _
    have wins (κ) : winning (playBackdoored (Law.pure (g κ)) ⟨Unit, Law.pure (), fun _ _ => both κ⟩) = 1 :=
      Law.pr_eq_one_iff.2 fun e he => by
        obtain ⟨H, _, hg, s, -, rfl⟩ := Games.mem_support_playBackdoored.1 he
        obtain rfl : _ = g κ := by simpa using hg
        simp [plays, both, run, parity_xorCombiner]
    simp only [wins] at small
    obtain ⟨κ, tiny, large⟩ := ((small.abs_le_inv_pow 1).and (Filter.eventually_ge_atTop 3)).exists
    have : (3 : ℝ) ≤ κ := by exact_mod_cast large
    rw [le_div_iff₀ (by positivity)] at tiny
    norm_num [abs_of_pos] at tiny
    linarith

/-! ## Parameters -/

/-- Hash functions from `2 κ` bits to `κ` bits meet the conditions of all three security theorems. -/
theorem usual_parameters :
    let N (κ : ℕ) : ℕ := 2 ^ (2 * κ)
    let m (κ : ℕ) : ℕ := κ
    (∀ κ, NeZero (N κ)) ∧ PolyBounded m ∧ (Negligible fun κ => 1 / N κ) ∧ Negligible fun κ => 1 / 2 ^ m κ := by
  refine ⟨fun κ => ⟨(Nat.two_pow_pos _).ne'⟩, .id, ?_, .inv_two_pow⟩
  simpa using Negligible.inv_two_pow.comp (k := (2 * ·)) (c := 1) (.of_forall fun κ => by rw [pow_one]; omega)

/-- So do hash functions from `κ` bits to `2 κ` bits, for which pseudorandomness says that the XOR is a pseudorandom
generator. -/
theorem stretching_parameters :
    let N (κ : ℕ) : ℕ := 2 ^ κ
    let m (κ : ℕ) : ℕ := 2 * κ
    (∀ κ, NeZero (N κ)) ∧ PolyBounded m ∧ (Negligible fun κ => 1 / N κ) ∧ Negligible fun κ => 1 / 2 ^ m κ := by
  refine ⟨fun κ => ⟨(Nat.two_pow_pos _).ne'⟩, by fun_prop, by simpa using Negligible.inv_two_pow, ?_⟩
  exact Negligible.inv_two_pow.comp (k := (2 * ·)) (c := 1) (.of_forall fun κ => by rw [pow_one]; omega)

/-- The simulator starts in a state that meets the hypothesis of `loss_round`. -/
theorem initial_is_calm (I : Type) [Fintype I] [DecidableEq I] : ∃ P : Parameters, (initial P : State I).Calm P := by
  let P : Parameters := ⟨1, 1 / 30, one_pos, by norm_num, le_rfl⟩
  have small : 0 ≤ P.θ := by norm_num [P, Parameters.θ, Parameters.η]
  exact ⟨P, fun j _ => by simp [initial, extrinsic_unif, small], by simp [initial, deficiency_unif]⟩

end BackdooredHashes
