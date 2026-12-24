import OneWayHelp.Machines.Reduces
import OneWayHelp.Protocol.Reduction
import OneWayHelp.Statements
import Shared.Cryptography.Efficient

/-!
# A one-way function and the helper give key agreement

Theorem 5.1(a). At the length `ℓ` the protocol uses the helper at the security parameter `ℓᵏ`, rounded up, where `k` is
so large that a password holds a seed of the generator. So the helper's adversary can read `ℓ` off its own security
parameter, and need not guess it as in the paper.

One reduction serves for both claims, since it only asks that the eavesdropper can be run: in the fully black-box case
as an oracle, and in the semi-black-box case as a machine.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

set_option synthInstance.maxSize 2048

namespace Basic

/-- A candidate one-way function and a candidate helper. -/
abbrev Ingredients : Type := (∀ ℓ, Str ℓ → Str ℓ) × ∀ κ, Helper κ

variable (H : Generator) (k : ℕ)

/-- **The construction.** -/
def construction (x : Ingredients) (ℓ : ℕ) : Exchange := full H (x.1 ℓ) (x.2 (.ceil (ℓ ^ k)))

theorem shortAnswers_ingredients : ShortAnswers Ingredients fun r => r :=
  shortAnswers_functions.prod_id shortAnswers_helper

theorem blackBox_construction : BlackBox (construction H k) :=
  have hx := shortAnswers_ingredients.offers (fun p : Ingredients × ℕ => enc p.2) Prod.fst
  have hℓ : PTime (fun p : Ingredients × ℕ => enc p.2) fun p => p.2 := PTree.self
  have hκ := ptime_ceil (hℓ.powConst k)
  shortAnswers_ingredients.blackBox presentable_exchanges (offers_full H hℓ hκ (hx.fst.apply hℓ) (hx.snd.apply hκ))

/-- A bound on the length of the shared key. -/
def keyLength (ℓ : ℕ) : ℕ := (format (.ceil (ℓ ^ k))).size

theorem ptime_keyLength : PTime enc (keyLength k) :=
  format_efficient.size.pull (fun ℓ : ℕ => .ceil (ℓ ^ k)) (ptime_ceil (PTime.self.powConst k))

/-- We need read no more of an eavesdropper's answer than a key takes. -/
theorem guessed_le_take (x : Ingredients) (ℓ : ℕ) (E : Eavesdropper) :
    (construction H k x ℓ).guessed E ≤ (construction H k x ℓ).guessed fun t => (E t).take (keyLength k ℓ) :=
  ThreeMessages.guessed_le_take ..

variable {k} (two : 2 ≤ k)
include two

theorem le_agreement {x : Ingredients} (valid : helper.Implements x.2) (ℓ : ℕ) :
    1 - 1 / 2 ^ (ℓ + 10) ≤ (construction H k x ℓ).agreement := by
  obtain ⟨θ, h⟩ := valid (.ceil (ℓ ^ k))
  have square : ℓ ^ 2 ≤ ℓ ^ k := by
    rcases ℓ.eq_zero_or_pos with rfl | pos
    exacts [Nat.zero_le _, Nat.pow_le_pow_right pos two]
  rw [construction, full, ThreeMessages.agreement_toExchange]
  exact sub_le_sub_left (((ThreeMessages.error_parallel ..).trans (mul_le_mul_of_nonneg_left (error_le _ h)
    (Nat.cast_nonneg _))).trans (copies_error_le _ (square.trans (Param.le_ceil _)))) 1

variable (seed : ∀ ℓ, 2 ≤ ℓ → H.seed ℓ ≤ ℓ ^ k)
include seed

/-- The reduction at the length `ℓ`, for the helper's parameter `κ`, when it is told a bound `t` on the inverse of the
eavesdropper's success probability. -/
theorem exists_reduction_at {Ω Q A : Type} [Coded Q] [Coded A] {O : Ω → Q → A} {x : Ω → Ingredients}
    {E : Ω → ℕ → Law Eavesdropper} (hx : Offers (fun _ => .nil) x O)
    (hE : OffersRandom (fun p : Ω × ℕ => enc p.2) (fun p => E p.1 p.2) fun p => O p.1) :
    ∃ S : ∀ a : Ω × ℕ × Param × ℕ, Law ((Str a.2.1 → Str a.2.1) × Attack a.2.2.1),
      (OffersRandom (fun a => enc a.2) S fun a => O a.1) ∧ ∀ d, ∃ d', ∀ᶠ ℓ : ℕ in atTop, ∀ ω t,
        helper.Implements (x ω).2 → ℓ ^ d ≤ t → 1 / (ℓ : ℝ) ^ d ≤ (E ω ℓ).ex (construction H k (x ω) ℓ).guessed →
        2 * (1 / (ℓ : ℝ) ^ d') ≤ (S (ω, ℓ, .ceil (ℓ ^ k), t)).ex (damage ((x ω).1 ℓ) ((x ω).2 (.ceil (ℓ ^ k)))) := by
  obtain ⟨c, polynomial⟩ := (polyBounded_of_pbound (s := fun ℓ => 4 * (Param.ceil (ℓ ^ k)).val ^ 8)
    (by ptime)).exists_le_pow
  have hℓ : PTime (fun a : Ω × ℕ × Param × ℕ => enc a.2) fun a => a.2.1 := PTree.self.fst
  have hκ : PTime (fun a : Ω × ℕ × Param × ℕ => enc a.2) fun a => a.2.2.1 := PTree.self.snd.fst
  have ht : PTime (fun a : Ω × ℕ × Param × ℕ => enc a.2) fun a => a.2.2.2 := PTree.self.snd.snd
  replace hx := hx.pull (e' := fun a : Ω × ℕ × Param × ℕ => enc a.2) Prod.fst (.const _)
  obtain ⟨S, hS, works⟩ := reduce_full (M := fun a => 4 * a.2.2.1.val ^ 9 * a.2.2.2 + 1) H c hℓ hκ (hx.fst.apply hℓ)
    (hx.snd.apply hκ) (by ptime) (fun _ => Nat.succ_pos _) (hE.pull (fun a : Ω × ℕ × Param × ℕ => (a.1, a.2.1)) hℓ)
  refine ⟨S, hS, fun d => ?_⟩
  obtain ⟨d', loss⟩ := (polyBounded_of_pbound
    (s := fun ℓ => 4 * (4 * (Param.ceil (ℓ ^ k)).val ^ 26 * ℓ ^ H.exponent c) * ℓ ^ d) (by ptime)).exists_le_pow
  refine ⟨d', ?_⟩
  filter_upwards [slack_le d, eventually_ge_atTop 2, eventually_gt_atTop (H.secure c).choose_spec.choose]
    with ℓ slack large threshold ω t valid bound succeeds
  have pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 (by omega)
  have reduced := mul_le_mul_of_nonneg_right (works (ω, ℓ, .ceil (ℓ ^ k), t)
    ⟨(seed ℓ large).trans (Param.le_ceil _), polynomial ℓ large, threshold⟩ (valid _)) (pow_pos pos d).le
  have half := slack (.ceil (ℓ ^ k)) (4 * (Param.ceil (ℓ ^ k)).val ^ 9 * t + 1)
    ((Nat.le_self_pow (by omega) ℓ).trans (Param.le_ceil _)) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ bound))
  have combine {g s T L X D : ℝ} (succeeds : 1 ≤ g * T) (half : s * T ≤ 1 / 2) (reduced : (g - s) * T ≤ L * X * T)
      (loss : 4 * L * T ≤ D) (nonneg : 0 ≤ X) : 2 ≤ X * D := by linarith [mul_le_mul_of_nonneg_left loss nonneg]
  rw [mul_one_div, div_le_iff₀ (pow_pos pos d')]
  exact combine ((div_le_iff₀ (pow_pos pos d)).1 succeeds) half reduced (by exact_mod_cast loss ℓ large)
    (ex_damage_nonneg ..)

/-- **The reduction.** Whatever has the ingredients and can run a successful eavesdropper breaks one of them. -/
theorem exists_reduction {Ω Q A : Type} [Coded Q] [Coded A] {O : Ω → Q → A} {x : Ω → Ingredients}
    {E : Ω → ℕ → Law Eavesdropper} (hx : Offers (fun _ => .nil) x O)
    (hE : OffersRandom (fun p : Ω × ℕ => enc p.2) (fun p => E p.1 p.2) fun p => O p.1) :
    ∃ S : Ω → ∀ p : ℕ × ℕ, Law ((Str p.1 → Str p.1) × Attack (.ceil p.1)),
      (OffersRandom (fun a : Ω × ℕ × ℕ => enc a.2) (fun a => S a.1 a.2) fun a => O a.1) ∧
      ∀ ω (s : Security) d, helper.Implements (x ω).2 →
        s.Violated (fun ℓ => (E ω ℓ).ex (construction H k (x ω) ℓ).guessed) d →
        ∃ d', ((OWF s).joint helper).Breaks (x ω) (fun n => S ω (n, n ^ d)) d' := by
  obtain ⟨S, hS, works⟩ := exists_reduction_at H two seed hx hE
  have hn : PTime (fun a : Ω × ℕ × ℕ => enc a.2) fun a => a.2.1 := PTree.self.fst
  have ht : PTime (fun a : Ω × ℕ × ℕ => enc a.2) fun a => a.2.2 := PTree.self.snd
  refine ⟨fun ω p => ((S (ω, p.1, .ceil (p.1 ^ k), p.2 ^ k)).map Prod.fst).prod
      ((S (ω, k.nthRoot p.1, .ceil p.1, p.2)).map Prod.snd),
    (hS.pull (fun a : Ω × ℕ × ℕ => (a.1, a.2.1, .ceil (a.2.1 ^ k), a.2.2 ^ k))
      (hn.pair ((ptime_ceil (hn.powConst k)).pair (ht.powConst k)))).fst.prod
    (hS.pull (fun a : Ω × ℕ × ℕ => (a.1, k.nthRoot a.2.1, .ceil a.2.1, a.2.2))
      ((hn.nthRoot k).pair ((ptime_ceil hn).pair ht))).snd, fun ω s d valid succeeds => ?_⟩
  obtain ⟨d', works⟩ := works d
  let won (n ℓ t : ℕ) : ℝ := (S (ω, ℓ, .ceil n, t)).ex fun B => ((x ω).2 (.ceil n)).wins B.2
  refine ⟨d', violated_or (k := k) (by omega) succeeds (works.mono fun ℓ works succeeds => ?_)⟩
  refine (works ω ((ℓ ^ d) ^ k) valid (Nat.le_self_pow (by omega) _) succeeds).trans_eq ((Law.ex_add ..).trans ?_)
  simp only [Law.prod_map_fst, Law.prod_map_snd]
  exact congrArg _ (congrArg₂ (won (ℓ ^ k)) (Nat.nthRoot_pow (by omega) ℓ).symm (pow_right_comm ℓ d k))

omit two seed in
theorem presentable_pairs : Presentable fun n : ℕ => (Str n → Str n) × Attack (.ceil n) :=
  ⟨⟨0, Sum.inl (0 : Str 0)⟩, .nat, presentable_functions.answer.sum presentable_attacks.answer⟩

/-- The eavesdropper is an oracle. -/
theorem fullyBlackBox (ε : ℕ → ℝ) (s : Security) :
    HasSingleBlackBoxProof (KA ε s) ((OWF s).joint helper) (construction H k) := by
  have short := shortAnswers_ingredients.prod (shortAnswers_eavesdroppers (ptime_keyLength k))
  have both := short.offers_cut (fun _ => .nil) (fun ω => ω) (fun ω => (ω.1, fun ℓ t => (ω.2 ℓ t).take (keyLength k ℓ)))
    fun _ q => by cases q <;> rfl
  obtain ⟨S, hS, works⟩ := exists_reduction H two seed (E := fun ω ℓ => .pure fun t => (ω.2 ℓ t).take (keyLength k ℓ))
    both.fst (.pure ((both.snd.pull (e' := fun p : _ × ℕ => enc p.2) Prod.fst (.const _)).apply (i := Prod.snd)
      PTree.self))
  refine ⟨S, short.blackBoxPPT ⟨⟨(0, 0), Sum.inl (0 : Str 0)⟩, Recognized.nat.prod .nat,
    presentable_pairs.answer.pull Prod.fst PTree.self.fst⟩ hS, fun d x E valid succeeds => works (x, E) s d valid.2 ?_⟩
  have le (ℓ : ℕ) := guessed_le_take H k x ℓ (E ℓ)
  cases s
  exacts [Frequently.mono succeeds fun ℓ h => h.trans (le ℓ), Eventually.mono succeeds fun ℓ h => h.trans (le ℓ)]

/-- The eavesdropper is anything that can be run, and its success probability is known in advance. -/
theorem reduces (ε : ℕ → ℝ) (s : Security) (d : ℕ) :
    Reduces (KA ε s) ((OWF s).joint helper) (construction H k) {d} := by
  intro Ω X Y _ _ O x E hx hE
  obtain ⟨S, hS, works⟩ := exists_reduction H two seed hx hE
  have hn : PTime (fun p : Ω × ℕ => enc p.2) fun p => p.2 := PTree.self
  refine ⟨fun ω n => S ω (n, n ^ d), hS.pull (fun p : Ω × ℕ => (p.1, p.2, p.2 ^ d)) (hn.pair (hn.powConst d)), ?_⟩
  rintro ω d' (rfl : d' = d) valid
  exact works ω s d' valid.2

end Basic

/-- For some power of the length, a password holds a seed. -/
theorem Generator.exists_exponent (H : Generator) : ∃ k, 2 ≤ k ∧ ∀ ℓ, 2 ≤ ℓ → H.seed ℓ ≤ ℓ ^ k :=
  let ⟨k, le⟩ := (polyBounded_of_pbound H.seed_time.ptime.pbound).exists_le_pow
  ⟨k + 2, Nat.le_add_left 2 k, fun ℓ h => (le ℓ h).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

open Basic in
/-- **Theorem 5.1(a),** given the generator of Theorem 8.4. -/
theorem Generator.togetherTheyGiveKeyAgreement (H : Generator) : TogetherTheyGiveKeyAgreement := by
  obtain ⟨k, two, seed⟩ := H.exists_exponent
  exact ⟨construction H k, fun _ _ => rfl, fun ε s range =>
    ⟨⟨blackBox_construction H k, fun x valid ℓ => (range.imperfect ℓ).trans (le_agreement H two valid.2 ℓ)⟩,
      fullyBlackBox H two seed ε s,
      preservesSecurity_of_reduces (reduces H two seed ε s) shortAnswers_ingredients presentable_pairs⟩⟩

end OneWayHelp
