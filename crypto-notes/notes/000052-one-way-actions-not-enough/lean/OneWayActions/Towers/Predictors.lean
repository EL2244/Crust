import OneWayActions.Votes.Oracle
import Shared.Cryptography.Ideal.Feistel

/-!
# Predicting a ballot

Three facts that hold for any voters: the random threshold is spread out, a predictor gains little from knowing the key of
its hash function, and a very short ballot can be predicted exactly. The last is needed because the threshold of such a
ballot has too few bits to avoid close votes.
-/

noncomputable section
namespace OneWayActions
open Classical

/-! ## The random threshold -/

/-- The length of the part of `[0, 1]` that lies below `x`. -/
def lengthBelow (x : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one x

/-- That length can be measured in the two halves of `[0, 1]` separately. -/
theorem lengthBelow_eq_halves (x : ℝ) : lengthBelow x = (lengthBelow (2 * x - 0) + lengthBelow (2 * x - 1)) / 2 := by
  simp only [lengthBelow, Set.coe_projIcc]
  grind

/-- A random number of `n` bits is close to uniform on `[0, 1]`. Its first bit chooses a half, and the rest is induction. -/
theorem pr_fraction_between_le_lengthBelow (n : ℕ) {a b : ℝ} (le : a ≤ b) :
    ((randomString n).pr fun τ => a ≤ fraction τ ∧ fraction τ ≤ b) ≤ lengthBelow (b + 1 / 2 ^ n) - lengthBelow a := by
  induction n generalizing a b with
  | zero =>
    have empty : randomString 0 = .pure [] := (law_congr fun _ => List.ofFn_zero).trans (law_const _)
    rw [empty, Law.pr_pure]
    simp only [fraction, lengthBelow, Set.coe_projIcc, pow_zero, div_one]
    grind
  | succ n ih =>
    have given (bit : Bool) : ((randomString n).pr fun τ => a ≤ fraction (bit :: τ) ∧ fraction (bit :: τ) ≤ b) ≤
        lengthBelow (2 * (b + 1 / 2 ^ (n + 1)) - bit.toNat) - lengthBelow (2 * a - bit.toNat) := by
      rw [show 2 * (b + 1 / 2 ^ (n + 1)) - bit.toNat = 2 * b - bit.toNat + 1 / 2 ^ n by rw [pow_succ]; field_simp; ring]
      refine (Law.pr_mono _ fun τ ⟨low, high⟩ => ?_).trans (ih (by linarith))
      rw [fraction] at low high
      constructor <;> linarith
    have first : randomString (n + 1) = (unif Bool).bind fun bit => (randomString n).map (bit :: ·) := by
      rw [randomString, law_finCons]
      simp [randomString]
    have lower := given false
    have upper := given true
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at lower upper
    rw [first, Law.pr_bind, ex_unif_bool, Law.pr_map, Law.pr_map, lengthBelow_eq_halves a, lengthBelow_eq_halves (b + _)]
    linarith

/-- So it lies in an interval with probability at most the length of the interval, plus `2 ^ (-n)`. -/
theorem pr_fraction_between_le (n : ℕ) {a b : ℝ} (le : a ≤ b) :
    ((randomString n).pr fun τ => a ≤ fraction τ ∧ fraction τ ≤ b) ≤ b + 1 / 2 ^ n - a := by
  have : (0 : ℝ) < 1 / 2 ^ n := by positivity
  calc _ ≤ |lengthBelow (b + 1 / 2 ^ n) - lengthBelow a| := (pr_fraction_between_le_lengthBelow n le).trans (le_abs_self _)
    _ ≤ |b + 1 / 2 ^ n - a| := Set.abs_projIcc_sub_projIcc _
    _ = _ := abs_of_nonneg (by linarith)

/-- All values but one have probability at most 1/2. -/
theorem exists_majority {α : Type} (μ : Law α) : ∃ m, ∀ v, m ≠ v → 1 ≤ 2 * μ.pr (· ≠ v) := by
  by_cases majority : ∃ m, 1 / 2 < μ.pr (· = m)
  · obtain ⟨m, likely⟩ := majority
    exact ⟨m, fun v ne => by linarith [μ.pr_mono (E := (· = m)) (E' := (· ≠ v)) fun _ eq => eq ▸ ne]⟩
  · obtain ⟨m⟩ := μ.nonempty
    exact ⟨m, fun v _ => by linarith [not_lt.1 (not_exists.1 majority v), show μ.pr (· ≠ v) = _ from μ.pr_not (· = v)]⟩

namespace Hashing
variable {H : Hashing} {K : Type} {ε : ℝ}

/-- Close votes are rare. -/
theorem Ballot.pr_threshold_near_le (w : H.Ballot) (x : ℝ) {η : ℝ} (nonneg : 0 ≤ η) :
    ((randomString w.size).pr fun τ => |x - w.threshold τ| ≤ η) ≤ 2 * η * w.size + 1 / 2 ^ w.size := by
  have pos : (0 : ℝ) < w.precision := Nat.cast_pos.2 w.precision_pos
  have narrow := mul_le_mul_of_nonneg_left (Nat.cast_le.2 w.precision_le_size) nonneg
  have between := pr_fraction_between_le w.size (a := (x - η) * w.precision - 1) (b := (x + η) * w.precision - 1)
    (by linarith [mul_nonneg nonneg pos.le])
  refine ((Law.pr_mono _ fun τ near => ?_).trans between).trans (by linarith)
  have low : x - η ≤ w.threshold τ := by linarith [(abs_le.1 near).2]
  have high : w.threshold τ ≤ x + η := by linarith [(abs_le.1 near).1]
  constructor <;> linarith [(le_div_iff₀ pos).1 low, (div_le_iff₀ pos).1 high]

/-! ## Predictors -/

/-- Whoever has a key drawn from `keys`, and the hashes of the inputs under that key, can name the hashes of the winners of
`w`, except with probability `ε`. -/
def Ballot.PredictedFrom (w : H.Ballot) (keys : Law K) (hash : K → H.Position → H.Position) (ε : ℝ) : Prop :=
  ∃ guess : K → H.Decoded → List Bool → Set H.Candidate, ∀ p : H.Decoded, (∀ y z, p y = some z → H.length z ≤ w.size) →
    ((randomString w.size).ex fun τ => keys.pr fun ω =>
      guess ω (fun y => (p y).map (hash ω)) τ ≠ Sum.map id (hash ω) '' {c | w.Elects p τ c}) ≤ ε

theorem Ballot.PredictedFrom.mono {w : H.Ballot} {keys : Law K} {hash : K → H.Position → H.Position}
    (predicted : w.PredictedFrom keys hash ε) {ε' : ℝ} (le : ε ≤ ε') : w.PredictedFrom keys hash ε' :=
  predicted.imp fun _ right p short => (right p short).trans le

/-- Someone who has only the hash function can follow the majority of the keys that give this function. -/
theorem Ballot.PredictedFrom.forget_key {w : H.Ballot} {keys : Law K} {hash : K → H.Position → H.Position}
    (predicted : w.PredictedFrom keys hash ε) : w.PredictedFrom (keys.map hash) id (2 * ε) := by
  obtain ⟨guess, right⟩ := predicted
  choose majority follows using fun π a τ => exists_majority ((keys.cond (hash · = π)).map fun ω => guess ω a τ)
  refine ⟨majority, fun p short => le_trans ?_ (mul_le_mul_of_nonneg_left (right p short) zero_le_two)⟩
  rw [← Law.ex_const_mul]
  refine Law.ex_mono _ fun τ => ?_
  let wrong (π : H.Position → H.Position) (ω : K) : Prop :=
    guess ω (fun y => (p y).map π) τ ≠ Sum.map id π '' {c | w.Elects p τ c}
  calc _ ≤ (keys.map hash).ex fun π => 2 * (keys.cond (hash · = π)).pr (wrong π) :=
        Law.pr_le_ex _ (fun _ => mul_nonneg zero_le_two (Law.pr_nonneg _ _)) fun π => follows π _ τ _
    _ = 2 * keys.pr fun ω => wrong (hash ω) ω := by
        rw [Law.ex_const_mul]
        exact congrArg _ (keys.ex_ex_cond hash _)

/-- There are no more positions than strings. -/
theorem card_upTo_le (H : Hashing) (s : ℕ) : (H.upTo s).card ≤ 2 ^ s := by
  obtain empty | nonempty := (H.upTo s).eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨z, mem, longest⟩ := (H.upTo s).exists_max_image H.length nonempty
  calc (H.upTo s).card ≤ (H.upTo (H.length z)).card := Finset.card_le_card fun z' mem' => H.mem_upTo.2 (longest z' mem')
    _ ≤ (2 * (H.upTo (H.length z)).card) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    _ ≤ 2 ^ s := (H.sparse z).trans (Nat.pow_le_pow_right two_pos (H.mem_upTo.1 mem))

/-- A long hash is usually injective on all the positions that fit into a short ballot. -/
theorem pr_not_injOn_upTo_le (H : Hashing) (b : ℕ) {s : ℕ} (pos : 0 < s) :
    ((H.voters s).pr fun π => ¬Set.InjOn π (H.upTo b)) ≤ (2 ^ b) ^ 2 * (1 / (2 * s ^ 2)) := by
  refine (Cryptography.pr_not_injOn_le (H.voters s) (H.upTo b) id fun z _ z' _ => H.separates s pos z z').trans ?_
  gcongr
  exact_mod_cast (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left (H.card_upTo_le b) 2)

/-- Then the predictor can undo the hash, and count the votes exactly. -/
theorem Ballot.predictedFrom_of_short (w : H.Ballot) {s : ℕ} (pos : 0 < s) :
    w.PredictedFrom (H.voters s) id ((2 ^ w.size) ^ 2 * (1 / (2 * s ^ 2))) := by
  let undo (π : H.Position → H.Position) (u : H.Position) : H.Position := @Function.invFunOn _ _ ⟨u⟩ π (H.upTo w.size) u
  refine ⟨fun π a τ => Sum.map id π '' {c | w.Elects (fun y => (a y).map (undo π)) τ c},
    fun p short => Law.ex_le_const _ fun τ => ?_⟩
  refine (Law.pr_mono _ fun π => mt fun injective => ?_).trans (H.pr_not_injOn_upTo_le w.size pos)
  suffices undone : ∀ y, ((p y).map π).map (undo π) = p y by simp only [id, undone]
  intro y
  cases input : p y with
  | none => rfl
  | some z =>
    have : Nonempty H.Position := ⟨z⟩
    exact congrArg some (injective.leftInvOn_invFunOn (H.mem_upTo.2 (short y z input)))

/-- Predictors for the single ballots make up a rule. A guess that names too many winners is wrong anyway, and is dropped. -/
theorem exists_predicts {s q : ℕ} (predicted : ∀ w : H.Ballot, w.size ≤ q → w.PredictedFrom (H.voters s) id ε) :
    ∃ predict, H.Predicts predict s q ε := by
  choose! guess right using predicted
  have capped (n : ℕ) (S : Set H.Candidate) :
      ∃ W : Finset H.Candidate, W.card ≤ n ∧ ∀ W' : Finset H.Candidate, W'.card ≤ n → S = W' → W = W' := by
    by_cases few : ∃ W : Finset H.Candidate, W.card ≤ n ∧ S = W
    · obtain ⟨W, le, rfl⟩ := few
      exact ⟨W, le, fun _ _ eq => Finset.coe_injective eq⟩
    · exact ⟨∅, Nat.zero_le _, fun W le eq => absurd ⟨W, le, eq⟩ few⟩
  choose cap few keeps using capped
  refine ⟨fun π w a τ => cap (2 * w.precision) (guess w π a τ), fun _ _ _ _ => few _ _, fun w small p short => ?_⟩
  refine le_trans (Law.ex_mono _ fun τ => Law.pr_mono _ fun π => mt fun correct => ?_) (right w small p short)
  refine keeps _ _ _ (Finset.card_image_le.trans (w.card_winners_le p τ)) (correct.trans ?_)
  rw [Finset.coe_image]
  exact congrArg _ (Set.ext fun c => (w.mem_winners p τ).symm)

end Hashing
end OneWayActions
