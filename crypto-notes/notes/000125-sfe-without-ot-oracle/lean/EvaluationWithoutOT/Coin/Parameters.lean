import EvaluationWithoutOT.Coin.Correctness
import EvaluationWithoutOT.Coin.Fairness
import EvaluationWithoutOT.OneOracle.Games

/-!
# The coin toss for every security parameter

We fit as many phases as possible into `R` rounds. If not even one fits, then Alice just announces a bit, and the bound
on the bias holds trivially.
-/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Classical Dealer Filter Shared Complexity

/-- The choices that the three theorems make differently. -/
structure Parameters where
  /-- The number of rounds. -/
  R : ℕ → ℕ
  /-- The number of levels above the lowest. -/
  levels : ℕ → ℕ
  /-- The number of leaks in each of them. -/
  groups : ℕ → ℕ
  /-- The security is `κ ^ exponent`. -/
  exponent : ℕ → ℕ
  R_pos : ∀ κ, 0 < R κ
  poly_R : PolyBounded R
  poly_levels : PolyBounded levels
  poly_groups : PolyBounded groups
  poly_exponent : PolyBounded exponent
  leaks : ∀ᶠ κ in atTop, 0 < levels κ ∧ 0 < groups κ
  grows : Tendsto exponent atTop atTop

/-- The number of bits in a key, for the security `κ ^ e`. -/
def bitsFor (κ e : ℕ) : ℕ := (Nat.log 2 κ + 1) * e * 2

/-- Alice tosses the coin alone. -/
def announce : Protocol Bool := ⟨1, 1, fun _ v => v.tape.take 1, fun _ v => maskIn v.messages⟩

theorem outputs_announce : announce.outputs [] [] = law fun b : Bool => (b, b) := Law.ext' fun φ => by
  simp [Protocol.outputs, Protocol.views, Law.ex_prod, announce, ex_randomString_succ 0, Protocol.transcript,
    Protocol.extend, Protocol.honest, maskIn]

namespace Parameters
variable (P : Parameters)

/-- Each level costs about `κ` times as much as the one below. -/
def dealer (κ : ℕ) : Dealer where
  keys := 2 ^ bitsFor κ (P.exponent κ)
  W := max 1 ((P.R κ - 2) / (P.levels κ + 4))
  W_pos := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left ..)
  levels := P.levels κ
  groups := P.groups κ
  base := 2 ^ (Nat.log 2 κ + 1)

def coin (κ : ℕ) (o : Query Request → Answer (Option Reply)) : Protocol Bool :=
  if P.levels κ + 6 ≤ P.R κ then protocol (P.dealer κ) κ o else announce

/-! ## Sizes -/

theorem keyBits_dealer (κ : ℕ) : keyBits (P.dealer κ) = bitsFor κ (P.exponent κ) := Nat.log_pow (by omega) _

theorem keys_eq (κ : ℕ) : (P.dealer κ).keys = 2 ^ keyBits (P.dealer κ) := by rw [keyBits_dealer]; rfl

theorem many_keys (κ : ℕ) : (κ ^ P.exponent κ) ^ 2 ≤ (P.dealer κ).keys := by
  simp only [dealer, bitsFor, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by omega) κ).le _) 2

theorem poly_W : PolyBounded fun κ => (P.dealer κ).W := (PolyBounded.const 1).max P.poly_R.sub.div

theorem poly_length : PolyBounded fun κ => (P.dealer κ).length :=
  (P.poly_W.mul (P.poly_levels.add (.const 4))).add (.const 1)

theorem poly_bits : PolyBounded fun κ => bitsFor κ (P.exponent κ) :=
  (((PolyBounded.id.log 2).add (.const 1)).mul P.poly_exponent).mul (.const 2)

theorem poly_width : PolyBounded fun κ => 2 * width (P.dealer κ) κ + 1 := by
  simp only [width, keyBits_dealer]
  exact ((PolyBounded.const 2).mul ((P.poly_bits.succ.mul (.const 4)).add (PolyBounded.id.add (.const 4)))).succ

theorem poly_base : PolyBounded fun κ => (P.dealer κ).base := PolyBounded.const_pow 2 1 fun _ => (Nat.one_mul _).ge

theorem polySize : PolySize (services P.dealer) :=
  Dealer.polySize P.poly_length P.poly_groups P.poly_bits fun _ => le_rfl

/-! ## The honest parties -/

theorem honest_cheap {κ t : ℕ} (le : κ + 1 ≤ t) : honestQueries κ ⊆ cheap (services P.dealer) t := by
  rintro q ⟨rfl, lowest⟩
  refine le_trans ?_ le
  rcases q with k | p | ⟨H, shown, r⟩
  exacts [Nat.le_succ _, Nat.le_succ _, by simp [price, service, lowest H shown r rfl, Query.κ]]

theorem rounds_coin (κ : ℕ) (o : Query Request → Answer (Option Reply)) : (P.coin κ o).rounds ≤ P.R κ := by
  unfold coin
  split_ifs with fits
  · have := Nat.div_mul_le_self (P.R κ - 2) (P.levels κ + 4)
    change max 1 ((P.R κ - 2) / (P.levels κ + 4)) * (P.levels κ + 4) + 1 + 1 ≤ _
    rw [max_eq_right ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))]
    omega
  · exact P.R_pos κ

/-- The honest parties are efficient, and keep to the lowest level. -/
theorem exists_runs {allowed : Set (Query Request)} (honest : ∀ κ, honestQueries κ ⊆ allowed) :
    ∃ π : ℕ → QueryProtocol (Query Request) (Answer (Option Reply)) Bool,
      (sessionsOracle (services P.dealer)).Runs allowed π ∧ ∀ κ o, (π κ).run o = P.coin κ o := by
  obtain ⟨b, poly, hb⟩ : ∃ b, PolyBounded b ∧
      ∀ κ, b κ = κ + 3 + (P.dealer κ).length + (2 * width (P.dealer κ) κ + 1) :=
    ⟨_, ((PolyBounded.id.add (.const 3)).add P.poly_length).add P.poly_width, fun _ => rfl⟩
  have (κ : ℕ) : ∃ π : QueryProtocol (Query Request) (Answer (Option Reply)) Bool,
      π.Within (allowed ∩ cheap (services P.dealer) (b κ)) (b κ) ∧ ∀ o, π.run o = P.coin κ o := by
    have hb := hb κ
    have := (P.dealer κ).W_le_length
    have sub := Set.subset_inter (honest κ) (P.honest_cheap (t := b κ) (by omega))
    unfold coin
    split_ifs
    · choose say fewSay runSay using queryable_say (d := P.dealer κ) (κ := κ)
      choose out fewOut runOut using queryable_output (d := P.dealer κ) (κ := κ)
      exact ⟨⟨(P.dealer κ).length + 1, 2 * width (P.dealer κ) κ + 1, say, out⟩,
        ⟨by dsimp only; omega, by dsimp only; omega,
          fun p v => (fewSay p v).mono sub (by omega), fun p v => (fewOut p v).mono sub (by omega)⟩,
        fun o => by simp only [QueryProtocol.run, runSay, runOut]; rfl⟩
    · exact ⟨⟨1, 1, fun p v => .ret (announce.say p v), fun p v => .ret (announce.output p v)⟩,
        ⟨by dsimp only; omega, by dsimp only; omega, by simp, by simp⟩, fun _ => rfl⟩
  choose π within run using this
  refine ⟨π, ⟨b, poly, fun κ => ⟨within κ, fun o p v => ⟨?_, ?_⟩⟩⟩, run⟩
  · change (((π κ).run o).say p v).length ≤ _
    rw [run, hb, coin]
    split_ifs
    exacts [by rw [length_say]; omega, (List.length_take_le ..).trans (by omega)]
  · exact le_trans (b := 3) (by cases ((π κ).output p v).run o <;> decide) (by rw [hb]; omega)

end Parameters
end EvaluationWithoutOT.Coin
