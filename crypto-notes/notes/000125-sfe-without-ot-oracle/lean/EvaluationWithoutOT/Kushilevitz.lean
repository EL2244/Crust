import EvaluationWithoutOT.Attacks.Executions
import EvaluationWithoutOT.Background.Averages
import EvaluationWithoutOT.Statements

/-!
# Kushilevitz's table cannot be evaluated just by talking (Section 2.1)

The probability of a transcript on the inputs `x` and `y` is a product `α x * β y`. Consider the first message after
which one of the factors favours one input over another by a factor of two. The other factor is still balanced. But
every difference between rows shows up in some column that should hide it, and so does every difference between
columns. If there is no such message, then Bob cannot have learned his output.
-/

noncomputable section
namespace EvaluationWithoutOT.Kushilevitz
open Complexity (encode)

/-! ## One transcript -/

variable {α β : Fin 3 → ℝ}

/-- What a transcript with the factors `α` and `β` gives away, within the four tiles of two entries. -/
def leak (α β : Fin 3 → ℝ) : ℝ :=
  |α 0 * β 2 - α 1 * β 2| + |α 1 * β 0 - α 2 * β 0| + |α 0 * β 0 - α 0 * β 1| + |α 2 * β 1 - α 2 * β 2|

/-- The factor is about the same for the three inputs. -/
def Balanced (α : Fin 3 → ℝ) : Prop := ∀ x, α x ≤ 2 * α 1 ∧ α 1 ≤ 2 * α x

open Classical in
/-- A lower bound on what the continuations of a transcript will give away, if they lead to the right outputs. -/
def futureLeak (α β : Fin 3 → ℝ) : ℝ := max (leak α β) (if Balanced α ∧ Balanced β then α 1 * β 1 / 4 else 0)

/-- An unbalanced factor shows in one of the two tiles that should hide it. -/
theorem uneven (nonneg : 0 ≤ α 1) (h : ¬Balanced α) {b b₀ b₂ : ℝ} (hb : 0 ≤ b) (h₀ : b ≤ 2 * b₀) (h₂ : b ≤ 2 * b₂) :
    α 1 * b / 4 ≤ |α 0 * b₀ - α 1 * b₀| + |α 1 * b₂ - α 2 * b₂| := by
  have far : α 1 / 2 ≤ |α 0 - α 1| + |α 1 - α 2| := by
    obtain ⟨x, off⟩ := not_forall.1 h
    obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    all_goals grind
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (a := b₀) (by linarith),
    abs_of_nonneg (a := b₂) (by linarith)]
  linarith [mul_le_mul_of_nonneg_right far hb, mul_le_mul_of_nonneg_left h₀ (abs_nonneg (α 0 - α 1)),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg (α 1 - α 2))]

/-- As soon as just one factor is unbalanced, the transcript itself gives that much away. -/
theorem le_futureLeak (hα : 0 ≤ α 1) (hβ : 0 ≤ β 1) (h : Balanced α ∨ Balanced β) :
    α 1 * β 1 / 4 ≤ futureLeak α β := by
  by_cases both : Balanced α ∧ Balanced β
  · exact (ite_eq_left both).ge.trans (le_max_right ..)
  refine le_trans ?_ (le_max_left ..)
  unfold leak
  rcases h with h | h
  · have shows := uneven hβ (fun h' => both ⟨h, h'⟩) hα (h 0).2 (h 2).2
    simp only [mul_comm (β _)] at shows
    linarith [abs_nonneg (α 0 * β 2 - α 1 * β 2), abs_nonneg (α 1 * β 0 - α 2 * β 0)]
  · linarith [uneven hα (fun h' => both ⟨h', h⟩) hβ (h 2).2 (h 0).2, abs_nonneg (α 0 * β 0 - α 0 * β 1),
      abs_nonneg (α 2 * β 1 - α 2 * β 2)]

/-- A message changes only one factor, so it cannot reduce the future leak. -/
theorem futureLeak_le_sum {M : Type} {s : Finset M} {α' β' : M → Fin 3 → ℝ} (nonneg : ∀ m, 0 ≤ α' m 1 ∧ 0 ≤ β' m 1)
    (split : ∀ x y, α x * β y = ∑ m ∈ s, α' m x * β' m y) (one : ∀ m, α' m = α ∨ β' m = β) :
    futureLeak α β ≤ ∑ m ∈ s, futureLeak (α' m) (β' m) := by
  have leaks : leak α β ≤ ∑ m ∈ s, futureLeak (α' m) (β' m) := by
    refine le_trans ?_ (Finset.sum_le_sum fun m _ => le_max_left (leak (α' m) (β' m)) _)
    simp only [leak, split, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
    gcongr <;> exact Finset.abs_sum_le_sum_abs ..
  refine max_le leaks ?_
  split_ifs with both
  · rw [split, Finset.sum_div]
    exact Finset.sum_le_sum fun m _ => le_futureLeak (nonneg m).1 (nonneg m).2
      ((one m).imp (fun e => by rw [e]; exact both.1) fun e => by rw [e]; exact both.2)
  · exact le_trans (by unfold leak; positivity) leaks

/-! ## All transcripts

Here a transcript has the latest message first. -/

variable (P : Protocol ℕ)

/-- With this input and tape, `p` would send its messages in the transcript. -/
def Says (p : Party) (x tape : BitString) : List BitString → Prop
  | [] => True
  | m :: l => (speaker l.length = p → P.next p ⟨x, tape, l.reverse⟩ = m) ∧ Says p x tape l

/-- The factor of `p` in the probability of a transcript, if its input is `x`. -/
def factor (p : Party) (l : List BitString) (x : Fin 3) : ℝ :=
  (randomString P.length).pr fun tape => Says P p (encode x) tape l

theorem history_eq_iff (r : Secret × Secret) (l : List BitString) :
    P.history r l.length = l.reverse ↔ Says P alice r.1.1 r.1.2 l ∧ Says P bob r.2.1 r.2.2 l := by
  induction l with
  | nil => simp [Says, Protocol.history]
  | cons m l ih =>
    rw [Says, Says, and_and_and_comm, ← ih, List.length_cons, Protocol.history, List.reverse_cons,
      List.append_singleton_inj, and_comm]
    refine and_congr_left fun e => ?_
    rw [e]
    cases speaker l.length <;> simp [side, alice, bob]

variable {P} {l : List BitString}

/-- The next message splits the speaker's factor, and leaves the listener's as it is. -/
theorem futureLeak_le_next {M : Finset BitString} (all : ∀ x : Fin 3, ∀ tape ∈ (randomString P.length).support,
      P.next (speaker l.length) ⟨encode x, tape, l.reverse⟩ ∈ M) :
    futureLeak (factor P alice l) (factor P bob l) ≤
      ∑ m ∈ M, futureLeak (factor P alice (m :: l)) (factor P bob (m :: l)) := by
  classical
  have speaks (x : Fin 3) : factor P (speaker l.length) l x = ∑ m ∈ M, factor P (speaker l.length) (m :: l) x := by
    simp only [factor, Says, Law.pr_eq, ← Law.ex_sum]
    refine Law.ex_congr_support _ fun tape h => ?_
    by_cases said : Says P (speaker l.length) (encode x) tape l <;> simp [said, all x tape h]
  have listens (m : BitString) : factor P (!speaker l.length) (m :: l) = factor P (!speaker l.length) l :=
    funext fun x => by simp [factor, Says]
  generalize speaker l.length = p at speaks listens
  have nonneg (m) : 0 ≤ factor P alice (m :: l) 1 ∧ 0 ≤ factor P bob (m :: l) 1 := ⟨Law.pr_nonneg .., Law.pr_nonneg ..⟩
  cases p <;> simp only [Bool.not_false, Bool.not_true] at listens
  · exact futureLeak_le_sum nonneg (fun x y => by simp only [speaks, listens, Finset.sum_mul]) (.inr <| listens ·)
  · exact futureLeak_le_sum nonneg (fun x y => by simp only [speaks, listens, Finset.mul_sum]) (.inl <| listens ·)

variable (P) in
/-- The total future leak is 1/4 at the start, and stays at least that. -/
theorem total_futureLeak (k : ℕ) : ∃ T : Finset (List BitString), (∀ l ∈ T, l.length = k) ∧
    1 / 4 ≤ ∑ l ∈ T, futureLeak (factor P alice l) (factor P bob l) := by
  classical
  induction k with
  | zero => exact ⟨{[]}, by simp, by simp [futureLeak, factor, Says, Balanced]⟩
  | succ k ih =>
    obtain ⟨T, length, total⟩ := ih
    let M := (T ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ (randomString P.length).support).image fun (l, x, tape) =>
      P.next (speaker l.length) ⟨encode x, tape, l.reverse⟩
    refine ⟨(T ×ˢ M).image fun z => z.2 :: z.1, fun l hl => ?_, total.trans ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hl
      exact congrArg (· + 1) (length _ (Finset.mem_product.1 hz).1)
    rw [Finset.sum_image fun _ _ _ _ e => Prod.ext (List.cons.inj e).2 (List.cons.inj e).1, Finset.sum_product]
    exact Finset.sum_le_sum fun l hl => futureLeak_le_next (l := l) fun x tape h =>
      Finset.mem_image.2 ⟨(l, x, tape), by simp [hl, h], rfl⟩

/-! ## Finished transcripts -/

variable {T : Finset (List BitString)} {ε : ℝ}

variable (P) in
/-- The law of the whole transcript. -/
def talk (x y : Fin 3) : Law (List BitString) := (P.views (encode x) (encode y)).map fun v => v.1.messages.reverse

theorem mass_talk (length : l.length = P.rounds) (x y : Fin 3) :
    (talk P x y).mass l = factor P alice l x * factor P bob l y := by
  rw [talk, Protocol.views_eq, secret, secret, Law.map_prod_map, factor, factor, ← Law.pr_prod_and]
  simp only [Law.map_map, Law.mass_map, Protocol.view, List.reverse_eq_iff, ← length, history_eq_iff]

/-- A private protocol gives little away. -/
theorem sum_leak_le (length : ∀ l ∈ T, l.length = P.rounds) (hides : ∀ D, P.Hides kushilevitz D ε) :
    ∑ l ∈ T, leak (factor P alice l) (factor P bob l) ≤ 8 * ε := by
  classical
  have tile (x y x' y' : Fin 3) (same : kushilevitz x y = kushilevitz x' y') (line : x = x' ∨ y = y') :
      ∑ l ∈ T, |factor P alice l x * factor P bob l y - factor P alice l x' * factor P bob l y'| ≤ 2 * ε := by
    refine (Finset.sum_congr rfl fun l hl => by rw [mass_talk (length l hl), mass_talk (length l hl)]).trans_le
      (sum_abs_mass_sub_le (μ := talk P x y) (ν := talk P x' y') (fun E => ?_) T)
    have hidden := hides (.pure fun v => E v.messages.reverse)
    simp only [Protocol.Hides, distinguishingAdvantage, Law.ex_pure, Law.pr_map, decide_eq_true_eq] at hidden
    rcases line with rfl | rfl
    exacts [hidden.1 x y y' same, hidden.2 x x' y same]
  simp only [leak, Finset.sum_add_distrib]
  linarith [tile 0 2 1 2 rfl (.inr rfl), tile 1 0 2 0 rfl (.inr rfl), tile 0 0 0 1 rfl (.inl rfl),
    tile 2 1 2 2 rfl (.inl rfl)]

variable (P) in
/-- The probability of this transcript together with a wrong output from Bob, who has the middle column. -/
def mistake (l : List BitString) (x : Fin 3) : ℝ :=
  factor P alice l x * (randomString P.length).pr fun tape => Says P bob (encode (1 : Fin 3)) tape l ∧
    P.output bob ⟨encode (1 : Fin 3), tape, l.reverse⟩ ≠ kushilevitz x 1

/-- A correct protocol makes few mistakes. -/
theorem sum_mistake_le (length : ∀ l ∈ T, l.length = P.rounds) (x : Fin 3) :
    ∑ l ∈ T, mistake P l x ≤
      (P.outputs (encode x) (encode (1 : Fin 3))).pr (· ≠ (kushilevitz x 1, kushilevitz x 1)) := by
  let secrets (r : BitString × BitString) : Secret × Secret := ((encode x, r.1), (encode (1 : Fin 3), r.2))
  rw [Protocol.outputs, Protocol.views_eq, secret, secret, Law.map_prod_map]
  simp only [mistake, factor, ← Law.pr_prod_and, Law.pr_map]
  refine sum_pr_le_of_disjoint _ (fun r => (P.history (secrets r) P.rounds).reverse)
    fun l hl r ⟨aliceSays, bobSays, wrong⟩ => ?_
  have e := (history_eq_iff P (secrets r) l).2 ⟨aliceSays, bobSays⟩
  rw [length l hl] at e
  rw [← e] at wrong
  exact ⟨List.reverse_eq_iff.2 e, fun right => wrong (congrArg Prod.snd right)⟩

/-- In the middle column Bob should learn the row. If a finished transcript is still balanced, then he often errs. -/
theorem futureLeak_le : futureLeak (factor P alice l) (factor P bob l) ≤
    leak (factor P alice l) (factor P bob l) + (mistake P l 0 + mistake P l 1) := by
  have nonneg (x : Fin 3) : 0 ≤ mistake P l x := mul_nonneg (Law.pr_nonneg ..) (Law.pr_nonneg ..)
  refine max_le (le_add_of_nonneg_right (add_nonneg (nonneg 0) (nonneg 1)))
    (le_trans ?_ (le_add_of_nonneg_left (by unfold leak; positivity)))
  split_ifs with both
  · have key {a₀ a₁ b b₀ b₁ : ℝ} (split : b ≤ b₀ + b₁) (near : a₁ ≤ 2 * a₀) (ha : 0 ≤ a₁) (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁) :
        a₁ * b / 4 ≤ a₀ * b₀ + a₁ * b₁ := by
      linarith [mul_le_mul_of_nonneg_left split ha, mul_le_mul_of_nonneg_right near h₀, mul_nonneg ha h₀,
        mul_nonneg ha h₁]
    refine key (Law.pr_le_add _ fun tape said => ?_) (both.1 0).2 (Law.pr_nonneg ..) (Law.pr_nonneg ..)
      (Law.pr_nonneg ..)
    -- Whatever he outputs is wrong for one of the first two rows.
    by_cases e : P.output bob ⟨encode (1 : Fin 3), tape, l.reverse⟩ = kushilevitz 0 1
    exacts [.inr ⟨said, by rw [e]; decide⟩, .inl ⟨said, e⟩]
  · exact add_nonneg (nonneg 0) (nonneg 1)

end Kushilevitz

open Kushilevitz in
/-- **Kushilevitz's table has no embedded OR, and is nontrivial.** -/
theorem kushilevitz_is_intermediate : KushilevitzIsIntermediate := by
  refine ⟨by unfold NoEmbeddedOR; decide, 1 / 50, by norm_num, fun P correct => not_forall.1 fun hides => ?_⟩
  -- The leak and the mistakes of the finished transcripts add up to at least 1/4. But both are small.
  obtain ⟨T, length, total⟩ := total_futureLeak P P.rounds
  replace total := total.trans (Finset.sum_le_sum fun l _ => futureLeak_le (P := P) (l := l))
  simp only [Finset.sum_add_distrib] at total
  linarith [sum_leak_le length hides, (sum_mistake_le length 0).trans (correct 0 1),
    (sum_mistake_le length 1).trans (correct 1 1)]

end EvaluationWithoutOT
