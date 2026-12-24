import SecretSBoxes.Attacks
import SecretSBoxes.Mac
import Shared.Complexity.Circuit.Gates
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Triangular

/-!
# Tests of the definitions for the MAC

The assumption is neither true nor false for a trivial reason, a short sum of products is a special form, the tests of low
degree include the usual statistics, and Theorem 3.1 needs each of its conditions.
-/

noncomputable section
namespace SecretSBoxes.Mac
open Finset
variable {r w M : ℕ}

/-- The tag is the paper's formula. -/
theorem tag_of_three_words (S : Table w) (x : Message 3 w) : tag S x = S (x 2 + S (x 1 + S (x 0))) := by
  simp only [tag, Fin.foldl_succ, Fin.foldl_zero, zero_add, add_comm (S _)]
  rfl

/-- The assumption of Theorems 1.1 and 8.2 can be false, and is so above `r/2`. -/
theorem not_hard_with_many_samples {ρ : ℝ} (two_le : 2 ≤ r) (many : r / 2 < ρ) : ¬PolynomiallyHard (HardForSomeKey r) ρ := by
  intro hard
  obtain ⟨c, attack⟩ := many_samples_reveal_the_sbox r ρ two_le many
  obtain ⟨w, ⟨⟨A, small, succeeds⟩, hard⟩, large⟩ := ((attack.and (hard c)).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨S, fails⟩ := hard A small
  have : (1 / N w : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.pow_le_pow_right two_pos large)
  linarith [succeeds S]

/-- Theorem 1.1 also applies far below that threshold, where tests of low degree fail. This is the exponent of the abstract. -/
theorem public_keys_below_the_attacks : ∀ᶠ r : ℕ in Filter.atTop,
    GivesPublicKeys (HardOnAverage r) (r ^ (0.51 : ℝ)) ∧ (r : ℝ) ^ (0.51 : ℝ) < r / 2 - 1 := by
  rw [show (0.51 : ℝ) = 1 / 2 + 1 / 100 by norm_num]
  exact ((mac_gives_public_keys (1 / 100) (by norm_num)).mono fun _ all => all _ le_rfl).and (by growth)

/-- A fixed table is rarely the S-box, even up to a constant word. -/
theorem lucky_guess (T : Table w) : ((unif (SBox w)).pr fun S => ∃ d, ∀ v, T v = S v + d) ≤ N w / (N w).factorial := by
  rw [div_eq_mul_one_div, ← card_word, ← Fintype.card_perm]
  refine Law.pr_exists_le_card_mul_const _ fun d => ?_
  rw [pr_unif]
  gcongr
  refine Nat.cast_le_one.2 (card_le_one.2 fun S fits S' fits' => Equiv.ext fun v => ?_)
  exact add_right_cancel (((mem_filter.1 fits).2 v).symm.trans ((mem_filter.1 fits').2 v))

/-- An attacker that sees the messages and learns only one of a few values `hint` about the tags almost never succeeds. -/
theorem hinted_attacker_fails {H : Type} [Fintype H] (two_le : 2 ≤ r) (enough : N w ^ 3 ≤ M) {A : Data r w M → Table w}
    (hint : Data r w M → H) (reads : A.FactorsThrough fun data => (fun i => (data i).1, hint data)) :
    (unif (SBox w)).ex (success A) ≤ Fintype.card H * (N w / (N w).factorial) + 1 / 2 ^ N w := by
  obtain ⟨B, rfl⟩ := (Function.factorsThrough_iff _).1 reads
  calc _ ≤ (unif (SBox w)).ex fun S =>
          ((unif (Fin M → Message r w)).pr fun x => ∃ h d, ∀ v, B (x, h) v = S v + d) + 1 / 2 ^ N w :=
        Law.ex_mono _ fun S => (success_le two_le enough _ S).trans <|
          add_le_add (Law.pr_mono (unif (Fin M → Message r w)) fun x found => ⟨_, found⟩) le_rfl
    _ ≤ _ := by
      rw [Law.ex_add, Law.ex_const, ← Law.pr_prod _ _ fun p : SBox w × _ => ∃ h d, ∀ v, B (p.2, h) v = p.1 v + d,
        Law.pr_prod']
      gcongr
      exact Law.ex_le_const _ fun x => Law.pr_exists_le_card_mul_const _ fun h => lucky_guess (B (x, h))

/-- Whatever its size, an attacker that sees the messages but not the tags almost never succeeds. -/
theorem blind_attacker_fails (two_le : 2 ≤ r) (enough : N w ^ 3 ≤ M) (A : (Fin M → Message r w) → Table w) :
    (unif (SBox w)).ex (success fun data => A fun i => (data i).1) ≤ N w / (N w).factorial + 1 / 2 ^ N w := by
  simpa using hinted_attacker_fails two_le enough (fun _ => ()) fun _ _ same => congrArg A (Prod.mk.inj same).1

/-- The bits of the tags are uniform and independent. -/
theorem tag_bits_uniform (two_le : 2 ≤ r) (S : SBox w) (D : Finset (Fin M × Fin w)) :
    (law fun (x : Fin M → Message r w) (p : D) => tag S (x p.1.1) p.1.2) = unif (D → Complexity.F2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' two_le
  have one : law (tag (r := n + 2) S) = unif (Word w) :=
    (law_comp (point_uniform S) fun p => p.2 0).trans <|
      law_of_surjective (AddMonoidHom.mk' (fun p : Point n w => p.2 0) fun _ _ => rfl) fun y => ⟨(0, fun _ => y), rfl⟩
  exact (law_comp (law_pi_unif fun _ : Fin M => one) fun y (p : D) => y p.1.1 p.1.2).trans <|
    law_of_surjective (AddMonoidHom.mk' (fun (y : Fin M → Word w) (p : D) => y p.1.1 p.1.2) fun _ _ => rfl)
      fun z => ⟨fun i t => if h : (i, t) ∈ D then z ⟨_, h⟩ else 0, funext fun p => dite_eq_left p.2⟩

/-- The assumption holds for circuits with too few gates to name an S-box. An output is a constant, a bit of a sample or a gate.
A circuit that copies many bits of the tags writes noise into its table, and any other one learns few bits about the tags. -/
theorem small_circuits_fail {Z : ℕ} (two_le : 2 ≤ r) (enough : N w ^ 3 ≤ M) (long : 2 ≤ w)
    (few : 2 ^ Z * (16 * N w ^ 2) ≤ (N w).factorial) : HardOnAverage r w M Z := by
  classical
  rintro A ⟨n, size, W, gates, outputs⟩
  obtain ⟨g, wires, -⟩ := gates.exists_seq
  let D : Finset (Fin M × Fin w) := {p | ∃ v t, ∀ data, A data v t = (data p.1).2 p.2}
  have N_pos : (0 : ℝ) < N w := Nat.cast_pos.2 (N_pos w)
  have rare : (1 / 2 ^ N w : ℝ) ≤ 1 / 2 ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right two_pos long))
  by_cases many : w + 2 ≤ #D
  · choose v t copies using fun p : D => (mem_filter.1 p.2).2
    have noise (S : SBox w) : ((samples (tag S) M).pr fun data : Data r w M => ∃ d, ∀ v, A data v = S v + d) ≤ 1 / 4 := by
      rw [pr_samples]
      refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ #D) fun d => ?_).trans ?_
      · refine (Law.pr_mono _ fun x found => ?_).trans_eq
          ((pr_eq_of_unif (tag_bits_uniform two_le S D) fun p => (S (v p) + d) (t p)).trans (by simp))
        exact funext fun p => (copies p _).symm.trans (congrFun (found _) _)
      · rw [card_word, mul_one_div, div_le_div_iff₀ (by positivity) four_pos, one_mul]
        exact_mod_cast (pow_add 2 w 2).ge.trans (Nat.pow_le_pow_right two_pos many)
    refine (Law.ex_le_const _ fun S => (success_le two_le enough A S).trans (add_le_add (noise S) rare)).trans_lt (by norm_num)
  · refine (hinted_attacker_fails two_le enough (fun data => (fun p : D => (data p.1.1).2 p.1.2, fun i : Fin n => g i data))
      fun data data' same => funext₂ fun v t => ?_).trans_lt ?_
    · obtain ⟨messages, hints⟩ := Prod.mk.inj same
      obtain ⟨tags, values⟩ := Prod.mk.inj hints
      rcases wires (outputs ⟨v, t, ()⟩) with (⟨⟨i, ⟨j, s, _⟩ | ⟨s, _⟩⟩, wire⟩ | ⟨c, wire⟩) | ⟨i, early, wire⟩ <;>
        refine (congrFun wire data).symm.trans (Eq.trans ?_ (congrFun wire data'))
      · exact congrFun₃ messages i j s
      · exact congrFun tags ⟨(i, s), mem_filter.2 ⟨mem_univ _, v, t, fun x => (congrFun wire x).symm⟩⟩
      · rfl
      · exact congrFun values ⟨i, early⟩
    · have hints : Fintype.card ((D → Complexity.F2) × (Fin n → Complexity.F2)) * N w * 4 ≤ (N w).factorial := calc
        _ = 2 ^ #D * 2 ^ n * N w * 4 := by simp
        _ ≤ 2 ^ (w + 2) * 2 ^ Z * N w * 4 := by gcongr <;> omega
        _ = 2 ^ Z * (16 * N w ^ 2) := by ring
        _ ≤ _ := few
      have : (Fintype.card ((D → Complexity.F2) × (Fin n → Complexity.F2)) * (N w / (N w).factorial) : ℝ) ≤ 1 / 4 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) four_pos, one_mul]
        exact_mod_cast hints
      linarith

/-- In particular it holds for circuits with `N` gates. -/
theorem hard_for_linear_size (two_le : 2 ≤ r) : ∀ᶠ w in Filter.atTop, ∀ M ≥ N w ^ 3, HardOnAverage r w M (N w) := by
  have growth : ∀ᶠ x : ℕ in Filter.atTop, 2 ^ x * (16 * x ^ 2) * 4 ^ 3 ≤ 4 ^ x := by growth
  filter_upwards [for_large_N growth, Filter.eventually_ge_atTop 2] with w growth long M enough
  refine small_circuits_fail two_le enough long ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos long))
  rw [show N w = 3 + k from hk] at growth ⊢
  rw [pow_add 4, mul_comm (4 ^ 3)] at growth
  exact (Nat.le_of_mul_le_mul_right growth (by norm_num)).trans
    ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos 3)).trans Nat.factorial_mul_pow_le_factorial)

/-- There are more functions than lists of tables, so some function is not a short sum of products. -/
theorem _root_.SecretSBoxes.exists_not_sum_of_products {X P I A : Type} [Fintype X] [Fintype P] [Fintype I] [Fintype A]
    (piece : A → X → P) (few : Fintype.card I * (Fintype.card A * Fintype.card P) < Fintype.card X) :
    ∃ f : X → Complexity.F2, ¬∃ T : I → A → P → Complexity.F2, ∀ x, f x = ∑ i, ∏ a, T i a (piece a x) := by
  classical
  by_contra! all
  have onto : Function.Surjective fun (T : I → A → P → Complexity.F2) x => ∑ i, ∏ a, T i a (piece a x) :=
    fun f => (all f).imp fun _ same => (funext same).symm
  have count := Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_fun, ZMod.card, ← pow_mul] at count
  exact few.not_ge (((Nat.pow_le_pow_iff_right one_lt_two).1 count).trans_eq (by ring))

/-- Unlike a bit of the tag, some function of nine words is not a sum of `N ^ 2` products of lookups at three words each. -/
theorem not_every_function_can_be_cut (pos : 1 ≤ w) : ∃ f : Message 9 w → Complexity.F2,
    ¬∃ T : (cuts : Fin 2 → Word w) → Fin 3 → Message 3 w → Complexity.F2, ∀ x, f x = ∑ cuts, ∏ a, T cuts a (segment 3 a x) := by
  refine exists_not_sum_of_products (fun (a : Fin 3) x => segment 3 a x) ?_
  have two_le : 2 ≤ N w := Nat.pow_le_pow_right two_pos pos
  simp only [Fintype.card_fun (β := Word w), card_word, Fintype.card_fin]
  generalize N w = x at two_le
  calc _ = x ^ 5 * 3 := by ring
    _ < x ^ 5 * x ^ 4 := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left two_le 4)) (by positivity)
    _ = _ := by ring

theorem _root_.SecretSBoxes.HasDegree.sum {X Y ι : Type} {D : ℕ} (s : Finset ι) {φ : ι → (Fin M → X × Y) → ℝ}
    (h : ∀ i, HasDegree D (φ i)) : HasDegree D fun data => ∑ i ∈ s, φ i data := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .term ∅ (fun _ _ => 0) (Nat.zero_le D)
  | insert i s new ih => simpa only [sum_insert new] using (h i).add ih

/-- Any sum over pairs of samples, such as the number of collisions, is a test of degree 2. -/
theorem pairs_have_degree_two (f : Message r w × Word w → Message r w × Word w → ℝ) :
    HasDegree 2 fun data : Data r w M => ∑ i, ∑ j, f (data i) (data j) :=
  .sum _ fun i => .sum _ fun j =>
    .term {i, j} (fun x y => f (x i, y ⟨i, by simp⟩) (x j, y ⟨j, by simp⟩)) card_le_two

/-- Every test at all has degree `M`. -/
theorem every_test_has_full_degree (φ : Data r w M → ℝ) : HasDegree M φ :=
  .term univ (fun x y => φ fun i => (x i, y ⟨i, mem_univ i⟩)) (by simp)

/-- A test that accepts all real samples, and uniform data less than half the time, differs by more than a standard deviation. -/
theorem _root_.SecretSBoxes.standard_deviation_lt {X : Type} {real ideal : Law X} (E : X → Prop) [DecidablePred E]
    (always : real.pr E = 1) (rarely : ideal.pr E < 1 / 2) :
    √(ideal.variance fun x => if E x then 1 else 0) <
      |(real.ex fun x => if E x then 1 else 0) - ideal.ex fun x => if E x then 1 else 0| := by
  have := ideal.pr_nonneg E
  rw [Law.variance_indicator, ← Law.pr_eq, ← Law.pr_eq, always, abs_of_nonneg (by linarith), Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Theorem 3.1 needs the S-box to be secret: a test of degree 1 recognizes the tags of a fixed one. -/
theorem known_sbox_is_recognized (S : SBox w) (two_le : 2 ≤ w) : ∃ φ : Data r w (M + 1) → ℝ, HasDegree 1 φ ∧
    √((unif (Data r w (M + 1))).variance φ) < |(samples (tag S) (M + 1)).ex φ - (unif (Data r w (M + 1))).ex φ| := by
  refine ⟨fun data => if (data 0).2 = tag S (data 0).1 then 1 else 0,
    .term {0} (fun x y => if y ⟨0, by simp⟩ = tag S (x 0) then 1 else 0) (by simp), standard_deviation_lt _ ?_ ?_⟩
  · rw [pr_samples]
    exact Law.pr_eq_one _ fun _ => rfl
  · rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Message r w × Word w)) 0 fun p => p.2 = tag S p.1, pr_unif_prod]
    simp only [pr_unif_eq, Law.ex_const, card_word]
    exact one_div_lt_one_div_of_lt two_pos (by exact_mod_cast Nat.pow_lt_pow_right one_lt_two two_le)

/-- Theorem 3.1 needs its bound on the degree: `N + 2` tags are enough to tell whether some S-box explains them. -/
theorem degree_is_needed (pos : 1 ≤ w) (enough : N w + 2 ≤ M) : ∃ φ : Data r w M → ℝ, HasDegree (N w + 2) φ ∧
    √((unif (Data r w M)).variance φ) <
      |((unif (SBox w)).bind fun S => samples (tag S) M).ex φ - (unif (Data r w M)).ex φ| := by
  classical
  obtain ⟨I, -, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M))) (n := N w + 2) (by simpa using enough)
  refine ⟨fun data => if ∃ S : SBox w, ∀ i ∈ I, (data i).2 = tag S (data i).1 then 1 else 0, ?_, standard_deviation_lt _ ?_ ?_⟩
  · simpa only [Subtype.forall] using
      HasDegree.term I (fun x y => if ∃ S : SBox w, ∀ i : I, y i = tag S (x i) then (1 : ℝ) else 0) size.le
  · rw [Law.pr_bind]
    exact (Law.ex_congr _ fun S => (pr_samples _ _).trans (Law.pr_eq_one _ fun _ => ⟨S, fun _ _ => rfl⟩)).trans (Law.ex_const _ _)
  · have one (S : SBox w) : ((unif (Message r w × Word w)).pr fun p => p.2 = tag S p.1) = 1 / N w := by
      simp only [pr_unif_prod, pr_unif_eq, Law.ex_const, card_word]
    refine (Law.pr_exists_le_card_mul_const _ (p := (1 / N w) ^ (N w + 2)) fun S => ?_).trans_lt ?_
    · rw [unif_fun, Law.pr_pi_forall_mem (fun _ => unif (Message r w × Word w)) I fun _ p => p.2 = tag S p.1]
      simp only [one, prod_const, size, le_refl]
    · have two : (2 : ℝ) ≤ N w := by exact_mod_cast Nat.pow_le_pow_right two_pos pos
      have few : ((N w).factorial : ℝ) ≤ N w ^ N w := by exact_mod_cast Nat.factorial_le_pow _
      rw [Fintype.card_perm, card_word, one_div_pow, mul_one_div, div_lt_div_iff₀ (by positivity) two_pos, one_mul, pow_add]
      have : (0 : ℝ) < N w ^ N w := by positivity
      nlinarith [mul_le_mul two two zero_le_two (by positivity)]

/-- Theorem 3.1 needs its bound on the number of samples. For `ρ > r/2` some message occurs twice, and a test of degree 2
compares its two tags. -/
theorem few_samples_are_needed {ρ : ℝ} (pos : 1 ≤ r) (many : r / 2 < ρ) : ∀ᶠ w in Filter.atTop,
    let M := ⌊(N w : ℝ) ^ ρ⌋₊
    ∃ φ : Data r w M → ℝ, HasDegree 2 φ ∧ √((unif (Data r w M)).variance φ) <
      |((unif (SBox w)).bind fun S => samples (tag S) M).ex φ - (unif (Data r w M)).ex φ| := by
  classical
  have half : (r / 2 : ℝ) < r := half_lt_self (Nat.cast_pos.2 pos)
  have half_pos : (0 : ℝ) < r / 2 := half_pos (Nat.cast_pos.2 pos)
  have quarter : ∀ᶠ n : ℕ in Filter.atTop, 4 * (⌈(n : ℝ) ^ (r / 2 : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) ^ (r : ℝ) := by growth
  have room : ∀ᶠ n : ℕ in Filter.atTop, 4 * (n : ℝ) ^ (r / 2 : ℝ) + 4 * ⌈(n : ℝ) ^ (r / 2 : ℝ)⌉₊ ≤ ⌊(n : ℝ) ^ ρ⌋₊ := by growth
  filter_upwards [for_large_N quarter, for_large_N room, Filter.eventually_ge_atTop 2] with w quarter room long M
  have four : (4 : ℝ) ≤ N w := by exact_mod_cast Nat.pow_le_pow_right two_pos long
  have messages : Fintype.card (Message r w) = N w ^ r := by rw [Fintype.card_fun, card_word, Fintype.card_fin]
  have birthday : ManyCollisions (Fintype.card (Message r w)) M 4 := by
    rw [Real.rpow_natCast] at quarter
    refine ⟨⌈(N w : ℝ) ^ (r / 2 : ℝ)⌉₊, by rw [messages]; exact_mod_cast quarter, ?_⟩
    rw [messages, Nat.cast_pow (N w), le_div_iff₀ (by positivity)]
    refine le_of_eq_of_le ?_ (mul_le_mul (Nat.le_ceil _) (le_sub_iff_add_le.2 room) (by positivity) (by positivity))
    rw [mul_left_comm, ← Real.rpow_add (by positivity), add_halves, Real.rpow_natCast]
  -- The messages alone choose the pair.
  have (x : Fin M → Message r w) : ∃ p : Option (Fin M × Fin M),
      (p = none → Function.Injective x) ∧ ∀ q ∈ p, q.1 ≠ q.2 ∧ x q.1 = x q.2 := by
    by_cases distinct : Function.Injective x
    · exact ⟨none, fun _ => distinct, by simp⟩
    · obtain ⟨i, j, same, ne⟩ := Function.not_injective_iff.1 distinct
      exact ⟨some (i, j), by simp, by simpa using ⟨ne, same⟩⟩
  choose pair distinct repeated using this
  let E (data : Data r w M) : Prop := ∀ q ∈ pair fun i => (data i).1, (data q.1).2 = (data q.2).2
  refine ⟨fun data => if E data then 1 else 0, ?_, standard_deviation_lt E ?_ ?_⟩
  · have terms := (HasDegree.term (X := Message r w) (Y := Word w) (D := 2) ∅ (fun _ _ => (1 : ℝ)) (by simp)).add <|
      HasDegree.sum univ fun q : Fin M × Fin M => .term {q.1, q.2}
        (fun x y => if pair x = some q ∧ y ⟨q.1, by simp⟩ ≠ y ⟨q.2, by simp⟩ then (-1 : ℝ) else 0) card_le_two
    convert terms using 2 with data
    obtain chosen | ⟨⟨i, j⟩, chosen⟩ := (pair fun i => (data i).1).eq_none_or_eq_some
    · simp [E, chosen]
    · rw [sum_eq_single (i, j) (fun q _ ne => ite_eq_right fun h => ne (Option.some.inj (h.1.symm.trans chosen))) (by simp)]
      by_cases same : (data i).2 = (data j).2 <;> simp [E, chosen, same]
  · rw [Law.pr_bind]
    refine (Law.ex_congr _ fun S => ?_).trans (Law.ex_const _ _)
    rw [pr_samples]
    exact Law.pr_eq_one _ fun x q chosen => congrArg (tag S) (repeated x q chosen).2
  · have none_repeats : ((unif (Data r w M)).pr fun data => Function.Injective fun i => (data i).1) ≤ Real.exp (-(1 / 2 * 4)) := by
      rw [unif_fun]
      refine le_trans (Law.pr_mono _ fun data distinct i j same => congrArg (fun i => (data i).2) (distinct same)) <|
        birthday.pr_no_refutation (cls := Prod.fst) (value := Prod.snd) (fun c => ?_) (by norm_num) fun c b => ?_
      · rw [pr_unif_fst (· = c), pr_unif_eq]
      · rw [← unif_prod_unif, Law.pr_prod_and _ _ (· = c) (· ≠ b), Law.pr_not, pr_unif_eq, pr_unif_eq, card_word, mul_comm, mul_one_div]
        gcongr
        linarith [one_div_le_one_div_of_le four_pos four]
    have agree : ((unif (Data r w M)).pr fun data => ∃ q ∈ pair fun i => (data i).1, (data q.1).2 = (data q.2).2) ≤ 1 / N w := by
      rw [← pr_unif_equiv (Equiv.arrowProdEquivProdArrow (Fin M) (fun _ => Message r w) fun _ => Word w).symm, pr_unif_prod]
      refine Law.ex_le_const _ fun x => ?_
      change ((unif (Fin M → Word w)).pr fun y => ∃ q ∈ pair x, y q.1 = y q.2) ≤ _
      obtain chosen | ⟨q, chosen⟩ := (pair x).eq_none_or_eq_some
      · simp [chosen]
      · have onto : Function.Surjective (AddMonoidHom.mk' (fun y : Fin M → Word w => y q.1 + y q.2) fun _ _ => add_add_add_comm ..) :=
          fun v => ⟨Pi.single q.1 v, by simp [(repeated x q chosen).1.symm]⟩
        rw [← card_word, ← pr_eq_of_unif (law_of_surjective _ onto) 0]
        exact Law.pr_mono _ fun y => by simp +contextual [chosen]
    have small : Real.exp (-(1 / 2 * 4)) < 1 / 4 := by
      rw [show (-(1 / 2 * 4) : ℝ) = -1 + -1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_neg_one_lt_half, Real.exp_pos (-1)]
    refine lt_of_le_of_lt (Law.pr_le_add _ fun data accepts => ?_)
      ((add_lt_add_of_lt_of_le (none_repeats.trans_lt small) (agree.trans (one_div_le_one_div_of_le four_pos four))).trans_eq (by norm_num))
    obtain chosen | ⟨q, chosen⟩ := (pair fun i => (data i).1).eq_none_or_eq_some
    exacts [.inl (distinct _ chosen), .inr ⟨q, chosen, accepts q chosen⟩]

end SecretSBoxes.Mac
