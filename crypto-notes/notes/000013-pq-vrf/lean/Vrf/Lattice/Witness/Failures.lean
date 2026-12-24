import Vrf.Lattice.Main
import Vrf.Lattice.Witness.Proof.Games
/-! # Pins for the failure of all attempts, and for the search for a failing input -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Vrf.Core

/-- The claim written out, with the rate r, the bound 2^-n on the heaviest value of the binding cells, and the two exponents. Some key
of the right weight and some b are outside the exceptions. -/
def Spelled (P : Params) (r : ℝ) (n e f : ℕ) : Prop :=
  let ok (k : SecretKey P) (b : Vec P.n6) := k.S.Short P.a ∧ claimOf P (dot P b k.S.k) ≠ none ∧
    (∀ claim, ClaimOk P claim → r ≤ rate k.K k.K7 b claim) ∧ heaviest k.K k.K7 ≤ 2⁻¹ ^ n
  (∃ (k : SecretKey P) (b : _), k.S.s0.inner k.S.s0 = P.weight ∧ ok k b) ∧ ∀ rule, Precise P rule → ∀ x rnd,
  let run (E : SecretKey P → Vec P.n6 → Option Bytes → Prop) := (rom P).Pr do
    let k ← expandSeed P (← sample (unif Seed)); let s ← hash P k.pk x 0 []; let p ← prove rule k x rnd; pure (E k (inputVec P s) p.1)
  (∀ (k : SecretKey P) b claim, k.S.s0.inner k.S.s0 = P.weight → ok k b → claimOf P (dot P b k.S.k) = some claim →
    (rom P).Pr ((·.1 = none) <$> untilBody (attempt rule k x rnd b claim) (List.range 4096)) ≤ 1 / 2 ^ e) ∧
  run (fun k b p => ok k b ∧ p = none) ≤ 1 / 2 ^ e ∧ run (fun k b _ => ¬ ok k b) ≤ 1 / 2 ^ f
/-- The four sets, and the page's 2^-900. One bit more does not follow from the rates: 4,096 independent tries at exactly these rates
all fail with a chance above half of each bound. -/
def FailurePins : Prop :=
  (Spelled cat1 0.174 425 1129 132 ∧ Spelled cat3 0.282 680 1957 128 ∧ Spelled cat5 0.175 935 1136 130 ∧ Spelled tight 0.152 425 974 134) ∧
  (Spelled cat1 0.174 425 900 132 ∧ Spelled cat3 0.282 680 900 128 ∧ Spelled cat5 0.175 935 900 130 ∧ Spelled tight 0.152 425 900 134) ∧
  ∀ u ∈ [((0.174 : ℚ), 1129), (0.282, 1957), (0.175, 1136), (0.152, 974)], 1 / 2 ^ (u.2 + 1) < (1 - u.1) ^ 4096

theorem spelled {P : Params} {r : ℝ} {t e e' f : ℕ} (h : Exhausted P r t e f) (l : Streams.Long P) (hf : f ≠ 0) (he : e' ≤ e) :
    Spelled P r ((t - 170) / 2) e' f := by
  have m : (1 / 2 ^ e : ℝ) ≤ 1 / 2 ^ e' := by gcongr; norm_num
  refine ⟨by_contra fun n => ?_, fun rule p x rnd => ?_⟩
  · have a := (h _ (rules.1 P) ⟨[], by simp⟩ 0).2.2
    have b : (rom P).Pr (pure True) ≤ 0 + 1 * proving P (exactRule P) ⟨[], by simp⟩ 0 fun k b _ => ¬ Regular r t k b := by
      refine (Math.steady_random _).le fun g => ?_
      rw [zero_add, one_mul, Math.pr_fixed, Math.pr_fixed]
      refine ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) ((mean_le_one _ ind_le_one).trans ?_)
      simp only [keygen, LawfulMonad.bind_assoc, pure_bind]
      refine le_trans (le_mean _ fun seed _ => ?_) (mean_bind ..).ge
      show 1 ≤ mean (fixed g (prove _ (keyAt g seed) _ _ >>= _)) ind
      rw [Hop.fixed_bind, Gaps.fixed_prove, PMF.pure_bind]
      exact (ind_pos fun R => n ⟨keyAt g seed, _, Gaps.inner_draw l.2.2.1 _, R⟩).ge.trans (mean_pure _ _).ge
    have c : (rom P).Pr (pure True) = 1 := by rw [Env.Pr, Env.law_pure]; simp
    have : (1 / 2 ^ f : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two hf
    linarith
  · obtain ⟨a, b, c⟩ := h rule p x rnd
    simp only [proving, keygen, LawfulMonad.bind_assoc, pure_bind] at b c
    exact ⟨fun k b claim w o c => (a k b w o claim c).trans m, b.trans m, c⟩
theorem failurePins : FailurePins := by
  obtain ⟨a, b, c, d⟩ := failures
  have l := draws.1.1
  simp only [List.forall_mem_cons] at l
  exact ⟨⟨spelled a l.1 (by decide) le_rfl, spelled b l.2.1 (by decide) le_rfl, spelled c l.2.2.1 (by decide) le_rfl,
    spelled d l.2.2.2.1 (by decide) le_rfl⟩, ⟨spelled a l.1 (by decide) (by decide), spelled b l.2.1 (by decide) (by decide),
    spelled c l.2.2.1 (by decide) (by decide), spelled d l.2.2.2.1 (by decide) (by decide)⟩, by decide +kernel⟩

/-- The search written out, for each attacker at the counts that it uses. -/
def Searched (P : Params) (c f : ℝ) : Prop := ∀ rule, Precise P rule → let S := scheme P rule
  ∀ A (q d h N : ℕ), Uses A Sum.isLeft q d h N →
    (open1 P S).chance (rom P) (fun (g : Fin 1 × S.In × S.Aux) s => S.fails true (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2) A.shadow ≤
      2 ^ (-c) + (√(h + N + 1) + 2 * √(q * d)) ^ 2 * 2 ^ (-f)
/-- The four sets, in tenths of a bit and in the page's whole bits. The prover that refuses on its seed loses the claim. -/
def SplitPins : Prop :=
  (Searched cat1 134.4 132.4 ∧ Searched cat3 128 194.4 ∧ Searched cat5 130.9 258.4 ∧ Searched tight 134.4 156.4) ∧
  (Searched cat1 134 132 ∧ Searched cat3 128 194 ∧ Searched cat5 130 258 ∧ Searched tight 134 156) ∧
  ∀ P rule, ∀ c ≥ 2, ∀ f ≥ 2, ¬ GaplessBut P (sulky P rule) c f

theorem searched {P : Params} {c f c' f' : ℝ} (h : NoGapsBut P c f) (hc : c' ≤ c) (hf : f' ≤ f) : Searched P c' f' := fun rule p A q d n N u => by
  have m {x y : ℝ} (l : y ≤ x) : (2⁻¹ : ℝ) ^ x ≤ 2 ^ (-y) := by
    rw [Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg l)
  have := h rule p A _ _ _ _ ((u.1 ..).2 ⟨le_rfl, le_rfl, le_rfl⟩) ((u.2 _).2 le_rfl)
  rw [show Scheme.gaps ((scheme P rule).lasting 1 true) (fun _ _ => True) =
    fun g s => (scheme P rule).fails true (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2 by funext g s; simp [Scheme.gaps]] at this
  exact this.trans (add_le_add (m hc) (mul_le_mul_of_nonneg_left (m hf) (sq_nonneg _)))
theorem splitPins : SplitPins := by
  obtain ⟨a, b, c, d⟩ := gapsSplit
  refine ⟨⟨searched a le_rfl le_rfl, searched b le_rfl le_rfl, searched c le_rfl le_rfl, searched d le_rfl le_rfl⟩,
    ⟨searched a (by norm_num) (by norm_num), searched b le_rfl (by norm_num), searched c (by norm_num) (by norm_num),
      searched d (by norm_num) (by norm_num)⟩, fun P rule c hc f hf n => ?_⟩
  obtain ⟨calls, sends, win⟩ := (spoiled (P := P) rule).1 ⟨[], by simp⟩
  obtain ⟨A, a, cA⟩ := Quantum.covers _ _ _ _ _ (spoiler P rule ⟨[], by simp⟩) 1 0 calls
  have := n A 0 0 0 1 cA (a ▸ sends)
  rw [a, win, Nat.cast_zero, work_zero _ (by positivity)] at this
  have m {x : ℝ} (l : 2 ≤ x) : (2⁻¹ : ℝ) ^ x ≤ 1 / 4 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) l).trans_eq (by norm_num)
  have := m hc; have := m hf
  push_cast at *; linarith
end Vrf.Lattice.Witness
