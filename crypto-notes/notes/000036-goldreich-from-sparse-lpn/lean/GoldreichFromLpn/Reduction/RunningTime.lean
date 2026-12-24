import GoldreichFromLpn.Background.Sampling
import GoldreichFromLpn.Reduction.Algorithm
import Shared.Cryptography.Efficient

/-!
# The running time of the reduction (Section 5.3)

The reuse maps form a table of constant size. The probabilities of the guesses solve a rational linear system of
constant dimension, so Cramer's rule computes them from the binary digits of the noise rate.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset Matrix

variable {α : Type} {e : α → Tree}

theorem ptime_serve {ι X Y : α → Type} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] [∀ a, DecidableEq (ι a)]
    [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, DecidableEq (Y a)] {c : ℕ} [NeZero c] {key : ∀ a, X a → Y a}
    {pool : ∀ a, ι a × Fin c → X a} {requests : ∀ a, ι a → Y a} {q : ∀ a, ι a} (hι : Listed e ι)
    (hkey : PTime (ext e X) fun p => key p.1 p.2) (hpool : PTime e pool) (hrequests : PTime e requests)
    (hq : PTime e q) : PTime e fun a => serve (key a) (pool a) (requests a) (q a) := by
  unfold serve server
  polytime

/-- A function on a fixed finite type is a table of constant size. -/
theorem ptime_table {I Y : Type} [Coded I] [Finite I] [Coded Y] (f : I → Y) {x : α → I} (hx : PTime e x) :
    PTime e fun a => f (x a) := PTime.constCases (f := fun i _ => f i) (fun _ => .const _) hx

namespace Tolerant
variable {r s t : ℕ} [NeZero s] (F : Tolerant t s r)

/-! ## The guesses -/

/-- The entries of the matrix `Q_η`, as polynomials in `η`. -/
def entry (η : ℚ) (c z : Str t) : ℚ :=
  ∑ e : Drawn t s → F2 with c + (F.reuse c).read e = z, ∏ i, if e i = 1 then η else 1 - η

/-- Cramer's rule for the probability of the guess `c`. -/
def guessMass (η : ℚ) (c : Str t) : ℚ :=
  (of fun c' z => if c' = c then 1 / 2 ^ t else F.entry η c' z).det / (of (F.entry η)).det

theorem mass_guess {η : ℚ} (nonneg : (0 : ℝ) ≤ η) (small : (η : ℝ) ≤ 1 / noiseLimit t s) (c : Str t) :
    (F.guess η).mass c = F.guessMass η c := by
  obtain ⟨invertible, uniform⟩ := F.guess_spec nonneg small
  have entries (c z : Str t) : (F.entry η c z : ℝ) = transition (F.noisy η) c z := by
    rw [transition, of_apply, noisy, ReuseMap.noisy, Law.mass_map, Law.pr_eq_sum]
    simp only [mass_bernoulli nonneg (le_one_of_noiseLimit small), entry, Rat.cast_sum, Rat.cast_prod, apply_ite,
      Rat.cast_sub, Rat.cast_one]
  have rows : ∑ c, (F.guess η).mass c • transition (F.noisy η) c = fun _ => 1 / 2 ^ t := funext fun z => by
    have := congrFun (mass_vecMul_transition (Q := F.noisy η) (F.guess η)) z
    simpa [uniform, mass_unif, vecMul, dotProduct] using this
  have cramer := det_updateRow_sum (transition (F.noisy η)) c (F.guess η).mass
  rw [rows, smul_eq_mul, ← div_eq_iff invertible] at cramer
  rw [← cramer, guessMass, Rat.cast_div, Rat.cast_det, Rat.cast_det]
  congr 2 <;> ext c' z
  · by_cases same : c' = c <;> simp [same, entries]
  · simp [entries]

theorem btime_entry {η : α → ℚ} {c z : α → Str t} (hη : BTime e η) (hc : PTime e c) (hz : PTime e z) :
    BTime e fun a => F.entry (η a) (c a) (z a) := by
  have terms := ptime_table (fun p : Str t × Str t => ({w | p.1 + (F.reuse p.1).read w = p.2} : Finset _)) (hc.pair hz)
  have product : BTime (ext e fun _ => Drawn t s → F2) fun p => ∏ i, if p.2 i = 1 then η p.1 else 1 - η p.1 := by
    polytime
  exact BTime.sumRat (f := fun a (w : Drawn t s → F2) => ∏ i, if w i = 1 then η a else 1 - η a) terms product

theorem papprox_guess {η : α → ℚ} (hη : BTime e η) (nonneg : ∀ a, (0 : ℝ) ≤ η a)
    (small : ∀ a, (η a : ℝ) ≤ 1 / noiseLimit t s) :
    PApprox e fun a => F.guess (η a) := by
  refine papprox_of_mass (w := fun a => F.guessMass (η a)) (fun a => F.mass_guess (nonneg a) (small a)) ?_
  unfold guessMass
  polytime <;> simp only [of_apply] <;> polytime [F.btime_entry]

/-! ## The trials -/

variable {n m : α → ℕ}

theorem ptime_request {start : ∀ a, Str t × (Own t s → Sample (n a) (s + 1))} {q : α → New t s} (hstart : PTime e start)
    (hq : PTime e q) : PTime e fun a => F.request (start a) (q a) := by
  have source := ptime_table (fun p : Str t × Fin t => (F.reuse p.1).source p.2) (hstart.fst.pair hq.fst)
  exact PTime.app _ _ (PTime.app _ _ hstart.snd source).fst hq.snd

theorem ptime_outcome {c : α → Str t} {w : ∀ a, Drawn t s → Sample (n a) (s + 1)} (hc : PTime e c) (hw : PTime e w) :
    PTime e fun a => F.outcome (c a) (w a) := by
  obtain ⟨p, hp, eq⟩ : ∃ p : ∀ a, Place t s → Fin (n a), PTime e p ∧ ∀ a, (positions fun i => (w a i).1) = p a :=
    ⟨_, by unfold positions; polytime, fun _ => rfl⟩
  have labels : PTime e fun a i => (w a i).2 := by polytime
  have readings := ptime_table (fun p : Str t × (Drawn t s → F2) => (F.reuse p.1).read p.2) (hc.pair labels)
  have tuple : PTime e fun a j => p a ((F.reuse (c a)).arrange j) := .lam (.const _) <|
    PTime.app (fun q : Σ _ : α, Fin _ => p q.1) (fun q => (F.reuse (c q.1)).arrange q.2) hp.weaken
      (ptime_table (fun c => (F.reuse c).arrange) hc).unlam
  have distinct : PDec e fun a => Function.Injective (p a) := by unfold Function.Injective; polytime
  simp only [outcome, eq]
  exact (PTime.decide (distinct.and (.eq readings hc))).pair (tuple.pair (ptime_table F.g hc))

/-- **The reduction runs in polynomial time,** to any precision. -/
theorem papprox_algorithm [NeZero t] {η : α → ℚ} {input : ∀ a, Inputs t s (m a) → Sample (n a) (s + 1)} (hm : PTime e m)
    (hη : BTime e η) (hinput : PTime e input) (nonneg : ∀ a, (0 : ℝ) ≤ η a)
    (small : ∀ a, (η a : ℝ) ≤ 1 / noiseLimit t s) :
    PApprox e fun a => F.algorithm (η a) (input a) := by
  have run : PTime (ext e fun a => Trials t (m a) → Str t) fun p => F.runTrials p.2 (input p.1) := by
    unfold runTrials
    polytime [F.ptime_outcome, F.ptime_request, ptime_serve]
  refine (((F.papprox_guess hη nonneg small).iid (by polytime)).map
    (f := fun a guesses => F.runTrials guesses (input a)) run).map (f := fun _ => keepAccepted) ?_
  unfold keepAccepted unzip
  polytime [ptime_serve]

/-- The machine deals its `C m` samples out to the trials and the pool, and draws the guesses from fair coins. It
replaces a noise rate that is out of range by another. -/
theorem exists_machine [NeZero t] {C : ℕ} (enough : Fintype.card (Inputs t s 1) ≤ C) :
    ∃ (A : ∀ n m, ℚ → Samples n (C * m) (s + 1) → Law (Samples n m (t * ((s + 1) * s))))
      (deal : ∀ m, Inputs t s m ↪ Fin (C * m)),
      PPT (fun p : ℕ × ℕ × Binary ℚ => A p.1 p.2.1 p.2.2.val) ∧
      ∀ (n m : ℕ) (η : ℚ), (0 : ℝ) ≤ η → (η : ℝ) ≤ 1 / noiseLimit t s →
        ∀ w, Close (1 / 2 ^ (2 * m)) (A n m η w) (F.algorithm η fun i => (w.1 (deal m i), w.2 (deal m i))) := by
  obtain ⟨deal, hdeal⟩ : ∃ deal : ∀ m, Inputs t s m ↪ Fin (C * m), PTime enc fun m i => deal m i :=
    Listed.exists_embedding (by polytime) (by polytime) fun m => by
      rw [Nat.card_fin, Nat.card_eq_fintype_card, card_inputs]
      exact Nat.mul_le_mul_right m enough
  let Input := Σ p : ℕ × ℕ × Binary ℚ, Samples p.1 (C * p.2.1) (s + 1)
  have dealt : PTime (enc : Input → Tree) fun p i => deal p.1.2.1 i :=
    hdeal.pull (fun p : Input => p.1.2.1) (show PTime (enc : Input → Tree) fun p => p.1.2.1 by polytime)
  have approximate := F.papprox_algorithm (e := (enc : Input → Tree))
    (η := fun p => max 0 (min p.1.2.2.val (1 / noiseLimit t s)))
    (input := fun p i => (p.2.1 (deal _ i), p.2.2 (deal _ i)))
    (by polytime) (by polytime) (by polytime) (by simp) (by simp)
  obtain ⟨A, samples, precise⟩ := approximate.exists_sample (k := fun p => 2 * p.1.2.1) (by polytime)
  refine ⟨fun n m η w => A ⟨(n, m, ⟨η⟩), w⟩, deal, samplable_iff.2 samples, fun n m η nonneg small w => ?_⟩
  have inRange : ((max 0 (min η (1 / noiseLimit t s)) : ℚ) : ℝ) = η := by
    push_cast
    rw [min_eq_left small, max_eq_right nonneg]
  rw [← inRange]
  exact precise ⟨(n, m, ⟨η⟩), w⟩

end Tolerant
end GoldreichFromLpn
