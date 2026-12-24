import NoAdvice.Method.Fair
import NoAdvice.Objects.Notions
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps

/-! # Noisy local generators

Each sample applies the predicate P to k bits of a key and is flipped with probability r/(b + 1). The positions are
computed from a uniform public index. Noisy parities are the main example. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif NoisyParity

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {k r b d : ℕ} {P : V k → F2}
  {u m m' z z' : α → ℕ} {ε ε' : α → ℝ}

/-- Algorithms tell 2^m samples under a key of 2^u bits from a uniform string with advantage at most ε. -/
def NoisySamples (e : α → Unif.Tree) (P : V k → F2) (r b : ℕ) (u m : α → ℕ) (ε : α → ℝ) : Prop :=
  ∃ (W : CoinSpace α) (place : ∀ a, W.T a → V (m a) → Fin k → V (u a)), Fair e W.T ∧
    PTime (ext e W.T) (fun p => place p.1 p.2) ∧
    Advantage e ε (fun a => law fun ω : W.T a × (V (u a) → F2) × (V (m a) → Fin (b + 1)) =>
      (ω.1, lab P r (place a ω.1) ω.2.1 ω.2.2)) fun _ => unif _

/-- At every length 2^u ≥ 2^z that can be written down, 2^(u + u/d) samples have advantage at most ε. -/
def NoisyGenerator (e : α → Unif.Tree) (P : V k → F2) (r b d : ℕ) (z : α → ℕ) (ε : α → ℝ) : Prop :=
  ∀ {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ → ∀ {u : α' → ℕ}, LogSize e' u →
    (∀ a, z (φ a) ≤ u a) → NoisySamples e' P r b u (fun a => u a + u a / d) fun a => ε (φ a)

theorem NoisyGenerator.pull (h : NoisyGenerator e P r b d z ε) {φ : α' → α} (hφ : Extends e' e φ) :
    NoisyGenerator e' P r b d (fun a => z (φ a)) fun a => ε (φ a) := fun hψ => h (hψ.trans hφ)

theorem NoisyGenerator.mono (h : NoisyGenerator e P r b d z ε) (hz : ∀ a, z a ≤ z' a) (hε : ∀ a, ε a ≤ ε' a) :
    NoisyGenerator e P r b d z' ε' := fun hφ _ hu le =>
  let ⟨W, place, hW, time, weak⟩ := h hφ hu fun a => (hz _).trans (le a)
  ⟨W, place, hW, time, weak.mono fun _ => hε _⟩

/-- Samples can be dropped. -/
theorem NoisySamples.fewer (h : NoisySamples e P r b u m ε) (hm : LogSize e m) (hm' : LogSize e m')
    (le : ∀ a, m' a ≤ m a) : NoisySamples e P r b u m' ε := by
  obtain ⟨W, place, hW, time, weak⟩ := h
  have listed := hm'.cube
  obtain ⟨j, hj⟩ := listed.exists_embedding hm.cube fun a => by simpa using Nat.pow_le_pow_right two_pos (le a)
  have := hj.unlam
  refine ⟨W, fun a w i => place a w (j a i), hW, by ptime,
    (weak.map fun a y => (y.1, fun i => y.2 (j a i))).congr (fun a => ?_) fun a => ?_⟩
  · exact (law_comp (law_pair_unif law_id fun _ => law_pair_unif law_id fun _ => law_restrict (j a).injective)
      fun ω : W.T a × (V (u a) → F2) × (V (m' a) → Fin (b + 1)) =>
        (ω.1, lab P r (fun i => place a ω.1 (j a i)) ω.2.1 ω.2.2)).symm
  · exact (law_pair_unif law_id fun _ => law_restrict (j a).injective).symm

theorem Negligible.double_exponent (h : Negligible e fun a => 1 / 2 ^ 2 ^ z a) (le : ∀ a, z a ≤ z' a) :
    Negligible e fun a => 1 / 2 ^ 2 ^ z' a :=
  h.mono fun a =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right two_pos (le a)))

/-- The rule (Hybrid step), for a weak bound. -/
theorem Advantage.draw_map {β γ Ξ Ω Ω' : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (Ξ a)]
    [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (Ω' a)]
    [∀ a, Nonempty (Ω' a)] {X : ∀ a, Ω a → β a} {Y : ∀ a, Ω' a → β a}
    (h : Advantage e ε (fun a => law (X a)) fun a => law (Y a)) (pos : ∀ a, 0 ≤ ε a) (Φ : ∀ a, Ξ a → β a → γ a)
    (hΞ : Coins e Ξ) (hΦ : PTime (ext (ext e Ξ) fun p => β p.1) fun q => Φ q.1.1 q.1.2 q.2) :
    Advantage e ε (fun a => law fun p : Ξ a × Ω a => Φ a p.1 (X a p.2))
      fun a => law fun p : Ξ a × Ω' a => Φ a p.1 (Y a p.2) :=
  (Advantage.bind (μ := fun a ξ => law fun ω => Φ a ξ (X a ω)) (ν := fun a ξ => law fun ω => Φ a ξ (Y a ω)) hΞ pos
    ((h.pull (e' := ext e Ξ) Sigma.fst ptree_ext).map (fun p => Φ p.1 p.2) hΦ)).congr
    (fun _ => law_prod _) fun _ => law_prod _

end NoAdvice
