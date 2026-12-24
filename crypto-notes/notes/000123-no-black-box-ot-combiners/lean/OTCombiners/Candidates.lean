import OTCombiners.Statements
import OTCombiners.Background.LocallyConstant
import OTCombiners.Background.Negligible
import OTCombiners.Background.PolyTime
import OTCombiners.Background.ProductMeasure
import OTCombiners.Candidates.Hiding
import Shared.LinearAlgebra.GrowthTactic
/-!
# The candidates (Section 5)

For almost every oracle, a candidate is secure against all reductions whose adversary can invert only the other
candidates. By `Candidates/Hiding.lean`, one attacker succeeds so rarely that we can afford a union bound over its
advice.
-/
noncomputable section
namespace OTCombiners
open Complexity Cryptography Shared Filter MeasureTheory

variable {m : ℕ}

/-- An ideal OT for each of the `m` candidates at each length. -/
abbrev Oracles (m : ℕ) := World (Prod.snd : Fin m × ℕ → ℕ)

/-- A party's input followed by its tape. -/
def View.preimage (v : View) : Input v.κ := ((v.input.getD 0 false, v.input.getD 1 false), fit v.tape)

/-- **Protocol 5.2.** Each party sends the word of its input and tape: Bob a request, and Alice a reply to it. The
preimages have `κ + 2` bits, and the second bit of Bob's is 0. -/
def candidate (π : Oracles m) (j : Fin m) : OT twoMessages where
  next v := π (j, v.κ) (v.messages.head?.map fit) v.preimage
  output v := ((π (j, v.κ)).answer False (.out v.preimage (fit (v.messages.getD 1 [])))).headD false

theorem twoMessages_isPolyTime : twoMessages.IsPolyTime := by
  constructor <;> exact PTime.polyTime (by dsimp only; ptime)

theorem view_candidate (π : Oracles m) (j : Fin m) (κ : ℕ) (p : Party) (e : Inputs κ) :
    (candidate π j).view κ p e = idealView ((π (j, κ)).answer False) p e :=
  let messages (x w : Input κ) : List Bitstring :=
    let u := List.ofFn (π (j, κ) none x)
    [u, List.ofFn (π (j, κ) (some (fit u)) w)]
  congrArg₂ (fun x w => e.view κ p (messages (e.request.1, x) (e.reply.1, w))) (fit_ofFn e.2.2) (fit_ofFn e.1.2)

/-- The candidates never make an error. -/
theorem candidate_isCorrect (π : Oracles m) (j : Fin m) : (candidate π j).IsCorrect := fun κ =>
  Law.pr_eq_zero _ fun e => not_not_intro <| by
    have chosen : select e.request e.reply = e.bit e.choice := by obtain ⟨_, _ | _, _⟩ := e <;> rfl
    have output (u y : Bitstring) : (candidate π j).output (e.view κ .bob [u, y]) =
        ((π (j, κ)).answer False (.out e.request (fit y))).headD false :=
      congrArg (fun x => ((π (j, κ)).answer False (.out (e.request.1, x) (fit y))).headD false) (fit_ofFn e.2.2)
    rw [view_candidate, idealView, output]
    cases h : e.bit e.choice <;> simp [IdealOT.answer, theBit, chosen, h, -List.ofFn_succ]

/-- A call to a candidate is one query to `Msg` or `Out`. -/
theorem computes_call (mayInvert : Fin m × ℕ → Prop) :
    ∀ c : Call m, Computes (oracle mayInvert) (fun π : Oracles m => call (candidate π) c) 1
  | (j, .inl v) => .query (O := oracle mayInvert) ⟨(j, v.κ), .msg _ _⟩
  | (j, .inr v) => (Computes.query (O := oracle mayInvert) ⟨(j, v.κ), .out _ _⟩).map fun a => [a.headD false]

/-! ## One attacker at one length -/

section
variable {mayInvert : Fin m → Prop} {j : Fin m} {Coins : Type} {κ q : ℕ} {D : Coins → Oracles m → View → Bool}
  (few : ∀ r v, twoMessages.Allows κ v → Computes (oracle fun i => mayInvert i.1) (fun π => D r π v) q)
  (coins : Law Coins) (p : Party)
include few

theorem measurableSet_wins (ε : ℝ) :
    MeasurableSet {π | ε ≤ coins.ex fun r => (candidate π j).advantage p (D r π) κ} := by
  have next (v : View) : IsLocallyConstant fun π : Oracles m => (candidate π j).next v :=
    .desc _ List.ofFn (isLocallyConstant_oracle (fun _ => False) ⟨(j, v.κ), .msg _ _⟩) List.ofFn_injective
  refine measurableSet_le measurable_const (IsLocallyConstant.ex _ fun r => ?_).continuous.measurable
  exact OT.isLocallyConstant_advantage (fun v _ => next v) p fun v hv =>
    (few r v hv).isLocallyConstant (isLocallyConstant_oracle _)

/-- Fix all of the oracle except candidate `j` at the length under attack. Then the inverter is of no use. -/
theorem measureReal_wins_le (secure : ¬ mayInvert j) {g a : ℕ} (pos : 0 < g)
    (small : 8 * g * (g * a * (q + 2) + q) ≤ 2 ^ κ) :
    randomWorld.real {π | 1 / (g : ℝ) ≤ coins.ex fun r => (candidate π j).advantage p (D r π) κ} ≤ 1 / 2 ^ a := by
  refine measureReal_le_of_update (measurableSet_wins few coins p _) (j, κ) fun rest => ?_
  have answers (x) : Computes (fun π : IdealOT κ => π.answer False)
      (fun π => oracle (fun i => mayInvert i.1) (Function.update rest (j, κ) π) x) 1 := by
    obtain ⟨i, x⟩ := x
    by_cases h : i = (j, κ)
    · subst h
      exact (Computes.query x).congr fun π => by simp [oracle, secure]
    · exact (Computes.const ((rest i).answer (mayInvert i.1) x)).congr fun π => by simp [oracle, h]
  have attacker (r v) : ∃ A : QueryAlg (Query κ) Bitstring Bool, A.AtMost q ∧
      (twoMessages.Allows κ v → ∀ π : IdealOT κ, A.run (π.answer False) = D r (Function.update rest (j, κ) π) v) := by
    by_cases hv : twoMessages.Allows κ v
    · obtain ⟨A, most, run⟩ := ((few r v hv).reindex (Function.update rest (j, κ))).comp answers
      exact ⟨A, most.mono (by omega), fun _ => run⟩
    · exact ⟨.ret false, QueryAlg.atMost_ret _, fun h => (hv h).elim⟩
  choose A most run using attacker
  refine le_trans (Law.pr_mono _ fun π h => ?_) (rarely_wins coins most p pos small)
  simp only [Set.mem_ofPred_eq, OT.advantage, Law.ex_sub, Law.ex_const, ← run _ _ (OT.allows_view _ _ _)] at h
  simp only [view_candidate, Function.update_self] at h
  simpa only [successRate, winsGame, decide_eq_true_eq] using le_sub_iff_add_le'.1 h

end

/-! ## All attackers at all lengths -/

theorem exists_finset_short (a : ℕ) : ∃ S : Finset Bitstring, S.card ≤ 2 ^ (2 * a) ∧ ∀ l, l ∈ S ↔ l.length ≤ a := by
  classical
  refine ⟨(Finset.range (a + 1)).biUnion fun k => Finset.univ.image (List.ofFn (n := k)), ?_, fun l => ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ (2 ^ a) fun k hk => Finset.card_image_le.trans ?_).trans ?_
    · simpa using Nat.pow_le_pow_right two_pos (Finset.mem_range_succ_iff.1 hk)
    · rw [Finset.card_range, two_mul, pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  · simp only [Finset.mem_biUnion, Finset.mem_range_succ_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨k, hk, x, rfl⟩; simpa using hk, fun h => ⟨_, h, l.get, List.ofFn_get l⟩⟩

variable {mayInvert : Fin m → Prop} {j : Fin m} {Coins : Type}

/-- **Lemma 5.3.** Let an attacker have coins, unlimited time and polynomially many queries, and let it invert
candidates other than `j`. For almost every oracle, no advice of polynomial length makes it break candidate `j`. -/
theorem candidate_hides (secure : ¬ mayInvert j) (p : Party) (coins : ℕ → Law Coins) {a q : ℕ → ℕ} (ha : PolyBounded a)
    (hq : PolyBounded q) {D : Bitstring → Coins → Oracles m → View → Bool}
    (few : ∀ κ advice, advice.length ≤ a κ → ∀ r v, twoMessages.Allows κ v →
      Computes (oracle fun i => mayInvert i.1) (fun π => D advice r π v) (q κ)) (c : ℕ) :
    ∀ᵐ π ∂randomWorld, ∀ᶠ κ : ℕ in atTop, ∀ advice, advice.length ≤ a κ →
      (coins κ).ex (fun r => (candidate π j).advantage p (D advice r π) κ) < 1 / (κ : ℝ) ^ c := by
  choose S card mem using fun κ => exists_finset_short (a κ)
  let wins (κ advice) : Set (Oracles m) :=
    {π | 1 / ((κ ^ c : ℕ) : ℝ) ≤ (coins κ).ex fun r => (candidate π j).advantage p (D advice r π) κ}
  have small : ∀ᶠ κ : ℕ in atTop, 8 * κ ^ c * (κ ^ c * (2 * a κ + κ) * (q κ + 2) + q κ) ≤ 2 ^ κ := by growth
  have rare : Summable fun κ => randomWorld.real (⋃ advice ∈ S κ, wins κ advice) := by
    refine summable_geometric_two.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop 0, small] with κ pos small
    rw [Real.norm_of_nonneg measureReal_nonneg]
    calc _ ≤ ∑ _advice ∈ S κ, 1 / (2 : ℝ) ^ (2 * a κ + κ) :=
          (measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun advice h =>
            measureReal_wins_le (few κ advice ((mem _ _).1 h)) _ p secure (Nat.pow_pos pos) small
      _ ≤ 2 ^ (2 * a κ) * (1 / (2 : ℝ) ^ (2 * a κ + κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card κ
      _ = _ := by rw [pow_add, one_div_pow]; field_simp
  -- By the Borel–Cantelli lemma, almost surely some advice wins at only finitely many lengths.
  filter_upwards [ae_eventually_notMem (μ := randomWorld) (s := fun κ => ⋃ advice ∈ S κ, wins κ advice)
    (by simpa using rare.tsum_ofReal_ne_top)] with π hπ
  filter_upwards [hπ] with κ hκ advice short
  exact not_le.1 fun h => hκ (Set.mem_iUnion₂.2 ⟨advice, (mem _ _).2 short, by simpa [wins] using h⟩)

/-- Lemma 5.3 for reductions. Their oracle `O` gives them the candidates and the adversary, and each of its answers
takes polynomially many queries. There are countably many algorithms and bounds on the advice. -/
theorem no_reduction_breaks (secure : ¬ mayInvert j) (coins : ℕ → Law Coins) {Q : Type} [Coded Q]
    {O : Coins → Oracles m → Q → Bitstring} {q : ℕ → ℕ} (hq : PolyBounded q)
    (few : ∀ r x, ∃ n ≤ codeLength x, Computes (oracle fun i => mayInvert i.1) (fun π => O r π x) (q n)) :
    ∀ᵐ π ∂randomWorld, ∀ (p : Party) (R : Reduction Q),
      ¬ NonNegligible fun κ => (coins κ).ex fun r => (candidate π j).advantage p (R.run (O r π)) κ := by
  obtain ⟨b, hb⟩ := hq
  have one (p : Party) (M : {M : OracleAlgorithm (Bitstring × View) Q Bitstring Bool // M.IsPolyTime}) (d c : ℕ) :
      ∀ᵐ π ∂randomWorld, ∀ᶠ κ : ℕ in atTop, ∀ advice, advice.length ≤ κ ^ d + d →
        (coins κ).ex (fun r => (candidate π j).advantage p (fun v => M.1.run (O r π) (advice, v)) κ) <
          1 / (κ : ℝ) ^ c := by
    have ha : PolyBounded fun κ => κ ^ d + d := by fun_prop
    obtain ⟨t, ht, within⟩ := exists_within_advice M.2 twoMessages_isPolyTime ha
    refine candidate_hides secure p coins ha (q := fun κ => t κ * (t κ ^ b + b)) (by fun_prop)
      (fun κ advice short r v hv => (within κ advice v short hv).computes fun x hx => ?_) c
    obtain ⟨n, hn, answer⟩ := few r x
    exact answer.mono ((hb n).trans (by gcongr; omega))
  simp only [← ae_all_iff] at one
  filter_upwards [one] with π all p R breaks
  obtain ⟨c, often⟩ := nonNegligible_iff.1 breaks
  obtain ⟨d, short⟩ := R.short
  exact often ((all p ⟨_, R.fast⟩ d c).mono fun κ h => not_le.2 (by cases p <;> exact h _ (short κ)))

end OTCombiners
