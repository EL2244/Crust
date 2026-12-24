import Quantum.Textbook.Statement
import Common.Dist
import Vrf.Hash.Lottery.Statement.Model
/-! # The law of the schedule

In the ideal lottery each slot has an independent trial. It succeeds with the chance p of the cap, and then has a uniform
output y, which stands for the value p · y / 2^256. The owner holds the first m successes of each window. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook MeasureTheory
def Rate.real (r : Rate) : ℝ := r.num / r.den
instance (r : Rate) : NeZero r.den := ⟨r.ok.2.1.ne'⟩
namespace Terms
variable (T : Terms)
def trial : PMF (Option Node) := do if (← unif (Fin T.cap.den)).val < T.cap.num then some <$> unif Node else pure none
def trials (k : ℕ) : PMF (List (Option Node)) := (List.replicate k ()).mapM fun _ => T.trial
/-- The successes among the trials of the slots from t on, numbered from n, as long as the number is below m. -/
def pick : (t n : ℕ) → List (Option Node) → List Candidate
  | _, _, [] => []
  | t, n, none :: l => pick (t + 1) n l
  | t, n, some y :: l => if n < T.m then ⟨t, n, y⟩ :: pick (t + 1) (n + 1) l else []
/-- **The ideal lottery** of one key. -/
def lottery : PMF (List Candidate) :=
  List.flatten <$> (List.range (T.slots / T.window)).mapM fun w => T.pick (w * T.window) 0 <$> T.trials T.window
/-- The number of failures before the first success. -/
def geometric : PMF ℕ := PMF.normalize (fun g => .ofReal (1 - T.cap.real) ^ g)
  (fun h => by simpa using ENNReal.tsum_eq_zero.1 h 0) (by
    have := T.inside; have := T.cap.ok
    have : 0 < T.cap.real := by unfold Rate.real; exact div_pos (by exact_mod_cast ‹0 < T.cap.num ∧ _›.1) (by exact_mod_cast this.2.1)
    rw [ENNReal.tsum_geometric]; simpa [tsub_eq_zero_iff_le] using this)
/-- What rounding costs in one gap. -/
def slip : ℝ := 4 * T.epoch * (T.epoch + 1) / 2 ^ 256
end Terms

/-- The gap of a real fraction is geometric. -/
def RealGap : Prop := ∀ (T : Terms) (g : ℕ), T.geometric g = .ofReal ((1 - T.cap.real) ^ g * T.cap.real) ∧
  volume {u ∈ Set.Ioo (0 : ℝ) 1 | ⌊Real.log u / Real.log (1 - T.cap.real)⌋₊ = g} = T.geometric g
/-- With exact gaps, drawn once for each input of the chain tree, the schedule is the ideal lottery. -/
def Exact : Prop := ∀ (T : Terms) (account : Node) (β : Beacons),
  let V := Two (fun _ : T.shape.Pos × Draw => ℕ) fun _ : T.shape.Pos × Draw => Node
  lazy (V := V) (fun | .inl _ => T.geometric | .inr _ => unif Node)
    (T.run (fun s => call (R := V) (.inl (T.input account β false s))) (fun s => call (R := V) (.inr (T.input account β true s)))
      T.slots (T.start 0)) (fun _ => none) = T.lottery
/-- Rounding moves the gap's law, up to any length k of at most an epoch, by less than 2^-200 if epochs have at most 2^26
slots. The schedule reads no more of a gap. The 64-bit search gives the same gap. -/
def Rounding : Prop := ∀ T : Terms,
  (∀ k ≤ T.epoch, statDist ((unif Node).map fun y => min (T.gap y) k) (T.geometric.map (min · k)) ≤ T.slip) ∧
  (T.epoch ≤ 2 ^ 26 → T.slip < 2 ^ (-200 : ℤ)) ∧ ∀ y, T.gapQuick y = T.gap y
/-- **The law.** On random outputs the schedule of the crate is the ideal lottery, up to one slip for each slot. -/
def Law : Prop := ∀ (T : Terms) (account : Node) (β : Beacons),
  statDist (random (T.schedule (M := Program _ Node) call account β T.slots (T.start 0))) T.lottery ≤ T.slots * T.slip
/-- At any rate r up to the cap, a trial wins with the chance r, up to 2^-256. The comparison is that of the reals. -/
def Wins : Prop := ∀ (T : Terms) (r : Rate), (T.allows r ↔ r.real ≤ T.cap.real) ∧
  (∀ y, T.admits r y ↔ T.cap.real * (val y / 2 ^ 256) < r.real) ∧
  (T.allows r → let w := pr T.trial fun v => ∃ y ∈ v, T.admits r y; r.real ≤ w ∧ w ≤ r.real + 2 ^ (-256 : ℤ))

/-- Of the successes in a window whose output passes a test, such as a win at a fixed rate, the mean number that the owner
does not hold is at most the share ε of the mean number of all. -/
def Terms.Forfeits (T : Terms) (ε : ℝ) : Prop := ∀ test : Node → Bool,
  let all (l : List (Option Node)) : ℕ := l.reduceOption.countP test
  mean (T.trials T.window) (fun l => (all l - (T.pick 0 0 l).countP (test ·.output) : ℕ)) ≤
    .ofReal ε * mean (T.trials T.window) (all ·)
/-- **The table.** In the first row the chain also runs out with a chance below 2^-128. One position fewer fails that bound and
the last three shares. -/
def Shares : Prop := oneBeacon.Forfeits (2 ^ (-128 : ℤ)) ∧ oneChain.Forfeits (2 ^ (-21 : ℤ)) ∧
  eightChains.Forfeits (2 ^ (-21 : ℤ)) ∧ sixteenChains.Forfeits (2 ^ (-24 : ℤ)) ∧
  pr (oneBeacon.trials (2 ^ 20)) (1498 < ·.reduceOption.length) < 2 ^ (-128 : ℤ) ∧
  2 ^ (-128 : ℤ) < pr (oneBeacon.trials (2 ^ 20)) (1497 < ·.reduceOption.length) ∧
  ¬ (row 8192 1 23 0).Forfeits (2 ^ (-21 : ℤ)) ∧ ¬ (row 4096 1 15 3).Forfeits (2 ^ (-21 : ℤ)) ∧
  ¬ (row 256 1 5 4).Forfeits (2 ^ (-24 : ℤ))
end Vrf.Hash.Lottery
