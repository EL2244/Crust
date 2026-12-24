import ArbitraryGates.Level.Check
import ArbitraryGates.Level.Equipment
import ArbitraryGates.Level.Labels
import ArbitraryGates.Level.Shares

/-! # One level of the recursion (Section 11 and Proposition 9.2)

A *guesser* is a signed sum whose weights are honest probabilities. A lucky one sorts with an exponentially small
chance, and we turn it into a program that permutes long words on every input. After the first step below, the program
outputs nothing but the permuted words, and only their weight remains to be put right.

| Step | The weight of the right output is then | File in `Level/` |
|:-|:-|:-|
| `check_hashes`: guess the words, check the hashes | the chance of a right guess | `Check` |
| `split_into_shares`: guess two random shares | the same for all words | `Shares` |
| `three_moves`: go by way of random positions | the same for all labels | `ThreeMoves` |
| `RunsNear.scale_up`: divide by this constant | 1 | |

`Level/Guesser` makes the guesser from a predictor, `Level/Labels` adapts it to labels, and `Level/Equipment` lists what
the level below contributes. `Runs` and `RunsNear` are explained in `Sums/Programs` and `Sums/Approximate`, and passes
and groups in `Moves/Tools`. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {Block T A κ ω ω' : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Strings A] [Fintype A]
  [DecidableEq A] [Strings κ] [Strings ω] [Strings ω'] {B E G L M N b c d k p s w x : ℕ}

/-- The weight `q` is the paper's ω: a chance of success for each vector of labels. It vanishes unless they form a
permutation, and its mean is at least `1 / 2 ^ k`. -/
structure IsChance (q : Labels T A → ℝ) (k : ℕ) : Prop where
  bounded : ∀ a, |q a| ≤ 1
  vanishes : ∀ a, q a ≠ 0 → Bijective (goal a)
  mean : 1 / 2 ^ k ≤ (unif _).ex q

/-- **Lemma 11.2: permuting up to a weight.** The weight is the square of the guesser's luck with the given labels. -/
theorem permute_up_to_weight [Fintype ω] [AddCommGroup ω] [LinearBits ω] {Routable : Labels T A → Prop}
    {guess : (T × A → κ) × (T × A → ω) → (T × A → ω) → ℝ} {keys : T × A → κ} (guesser : IsGuesser guess s)
    (lucky : 1 / 2 ^ k ≤ (unif _).ex fun a => 𝟙[Routable a] * luck guess keys (goal a))
    (permutes : ∀ a, Routable a → Bijective (goal a)) (reads : ReadsAtGoal O Routable κ c)
    (delivers : DeliversMasks O E Routable ω c) (cheap : s + len (T × A → ω) + 4 ≤ c) :
    ∃ q : Labels T A → ℝ, IsChance q (2 * k) ∧
      RunsNear O E (weighted (ω := ω) fun x => q x.1) (800 * c) (2 * Fintype.card (T × A) + 7) := by
  have := Fintype.ofFinite κ
  refine ⟨fun a => (𝟙[Routable a] * luck guess keys (goal a)) ^ 2, ⟨fun a => ?_, fun a nonzero => ?_, ?_⟩, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact abs_ind_mul_le (guesser.abs_luck_le _ _)
  · exact permutes a (by_contra fun collides => nonzero (by simp [collides]))
  · exact (half_pow_le_sq lucky).trans (Law.ex_sq_le _ _)
  -- Each word fetches the key of its destination, and the guesser tries to sort the words by these keys.
  let attempt (x : Labelled T A ω) (Y) := 𝟙[Routable x.1] * guess (keys ∘ goal x.1, x.2) Y
  have fetch := (Solves.runs reads _ fun _ _ h => h).pre (γ := Labelled T A ω) (s := 0) fun (a, _) => (a, keys)
  have sort : Runs O 1 guess _ := .step (M := 0) guesser.cheap (by simpa using guesser.norm)
  have attempts : Runs O 1 attempt (2 * c) :=
    (fetch.bind (sort.pre (s := 0) fun ((_, X), fetched) => (fetched, X))).finish
      (fun x Y => by simp only [attempt, ind_and, mul_assoc, ← mul_sum, sum_ind_eq]) (by omega)
  have norm : NormLE attempt 1 :=
    ((guesser.norm.pre _).smul (fun _ _ => (abs_ind _).trans_le (ind_le_one _)) zero_le_one).mono (mul_one 1).le
  -- Check the hashes of this guess, and do so for two random shares of the words.
  have checked := check_hashes attempts norm (delivers.le (by omega)) permutes (by omega)
  have shared :=
    split_into_shares checked (fun _ => abs_ind_mul_le (norm.abs_le _ _)) (delivers.le (by omega)) permutes (by omega)
  refine shared.finish (fun (a, X) Y => congrArg (· * _) ?_) le_rfl (by omega)
  by_cases routable : Routable a
  · have uniform := ex_permuted (permutes a routable) fun X => guess (keys ∘ goal a, X)
    simp only [attempt, ind_pos routable, one_mul, uniform, luck]
  · simp [routable]

/-- **Section 11.3: making the weight constant,** and dividing by it. The words `ω'` have room for a word and its label.
A mean weight of `1 / 2 ^ k` costs `2 * k` bits of accuracy. -/
theorem remove_weight [AddCommGroup A] [LinearBits A] {q : Labels T A → ℝ} (chance : IsChance q k)
    (program : RunsNear O E (weighted (ω := ω') fun x => q x.1) c M) (middle : TakesSteps O E T A (A × ω) c)
    (fits : len A + len ω ≤ len ω') (cheap : len (T × A → ω') + E + k + O.guessPrice * k + 1 ≤ c) :
    RunsNear O E (fun x : Labelled T A ω => moves (goal x.1) x.2) (250 * c)
      (2 * (k + M + Fintype.card (T × A) + 5)) := by
  have short (γ : Type) [Strings γ] (le : len γ ≤ len ω') : len (T × A → γ) < c :=
    (by lengths; gcongr : _ ≤ len (T × A → ω')).trans_lt (by omega)
  have labels := short A (by omega)
  have first := program.shorter (A × ω) (by simpa using fits) (short _ (by simpa using fits))
  have last := program.shorter ω (by omega) (short _ (by omega))
  have constant := three_moves first (middle.le (by omega)) last chance.bounded chance.vanishes (by omega)
  refine (constant.scale_up (normLE_moves _ _) (half_pow_le_sq chance.mean) ?_).le (by omega)
    (by linarith [Nat.zero_le (O.guessPrice * k)])
  exact (sq_le_one_iff_abs_le_one _).2 (Law.abs_ex_le_const _ chance.bounded)

/-- Routing is permuting and ranking, side by side. -/
theorem permute_and_rank (permuting : RunsNear O E (fun x : Labelled T (Word B) (Word w) => moves (goal x.1) x.2) c M)
    (ranking : Runs O 1 (tensor T fun (key : Word B → Word d) r => 𝟙[r = ranks key]) c)
    (short : len (T → (Word B → Word w) × (Word B → Word B)) + 1 ≤ c) :
    RunsNear O E (tensor T (route B w d)) (6 * c) (M + 4) := by
  let Input := T → (Word B → Word B) × (Word B → Word w) × (Word B → Word d)
  have norm : NormLE (tensor T fun (key : Word B → Word d) r => 𝟙[r = ranks key]) (2 ^ 0) :=
    (NormLE.side_by_side fun _ : T => normLE_function (ranks (b := B) (d := d))).mono (by simp)
  have first := permuting.pre (s := 0) fun x : Input => (fun i => (x i.1).1 i.2, fun i => (x i.1).2.1 i.2)
  have second :=
    (ranking.near (E := E) norm).pre (γ := Input × (T × Word B → Word w)) (s := 0) fun (x, _) t => (x t).2.2
  have both := first.bind (second.map (s := 0) fun ((_, Y), r) t => (fun i => Y (t, i), r t))
  refine both.finish (fun x y => ?_) (by omega) (by omega)
  have output (Y : T × Word B → Word w) (r : T → Word B → Word B) :
      (y = fun t => (fun i => Y (t, i), r t)) ↔ (r = fun t => (y t).2) ∧ Y = fun i => (y i.1).1 i.2 :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [output, ind_and, ← mul_assoc, ← sum_mul, sum_mul_ind_eq]
  simp only [tensor, route, prod_mul_distrib, tensor_moves]
  rfl

/-- **Proposition 9.2.** Let a pass over the groups cost `p` for each place. If the blocks of the next level have a
lucky guesser, then its `N` positions can be routed at O(L) times this cost each. The guesser's size affects only the
cost, and its luck only the accuracy. -/
theorem one_level [Fintype Block] [DecidableEq Block] (R : Router O G L b d p) (sizes : Sizes L b x G (Fintype.card T))
    (halves : Fintype.card Block * 2 = Fintype.card T) (positions : Fintype.card T * 2 ^ (L * b) = N)
    (guesses : O.guessPrice * x = L * p)
    (lucky : HasLuckyGuesser (sortEach Block (2 * 2 ^ (L * b)) (3 * (L * b)) (Word (128 * L * (L * b))))
      (N * (L * p)) (256 * (N * x))) :
    ∃ F, Runs O 1 F (2 ^ 128 * (N * (L * p))) ∧
      Within (N * x + 1) F (tensor T (route (L * b) (64 * (L * (L * b))) (L * d))) := by
  obtain ⟨tools⟩ := positions ▸ R.equipment sizes
  have base := sizes.pos
  have addresses : 0 < L * b := Nat.mul_pos base R.pos
  have price : L * b ≤ p := by have := R.words; omega
  have accuracy : x ≤ p :=
    (sizes.length ▸ Nat.le_mul_of_pos_left x (by positivity)).trans ((Nat.le_mul_of_pos_left b base).trans price)
  have count : Fintype.card (T × Word (L * b)) = N := by simpa using positions
  have nonempty : 0 < N := count ▸ Fintype.card_pos
  have more : N ≤ N * x := Nat.le_mul_of_pos_right N (base.trans_le sizes.long)
  -- The guesser is still lucky if its keys stand for uniform labels and a collision in the butterfly is a failure.
  obtain ⟨keys, guess, guesser, often⟩ :=
    lucky.labels (by rw [← Nat.pow_succ']; exact two_pow_le) halves (by simp) tools.permutes
  replace often : 1 / 2 ^ (259 * (N * x)) ≤ (unif _).ex fun a => 𝟙[tools.Routable a] * luck guess keys (goal a) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right tools.frequent (by positivity)).trans often)
    rw [one_div_mul_one_div, ← pow_add, ← mul_assoc _ 2, halves, positions]
    exact half_pow_le (by have := Nat.mul_le_mul_left N sizes.long; omega)
  -- Permute up to a weight, remove the weight, and add the ranks.
  obtain ⟨q, chance, upToWeight⟩ := permute_up_to_weight guesser often tools.permutes tools.keys tools.masks (by cost)
  have scaling : O.guessPrice * (2 * (259 * (N * x))) = 518 * (N * (L * p)) := by rw [← guesses]; ring
  have permuting := remove_weight chance upToWeight (tools.steps.le (by omega))
    (by lengths; linarith [Nat.le_mul_of_pos_left (L * b) base]) (by cost)
  have routing := permute_and_rank permuting (tools.ranking.le (by omega)) (by rw [← positions]; cost)
  -- Of the 2000·N·x bits of accuracy, scaling up has used 1036·N·x and the other steps O(N).
  exact (routing.le le_rfl (by omega)).exists_within (by omega)

end ArbitraryGates
