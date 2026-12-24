import PlantedClique.Tradeoff.RunningTime
import Shared.Complexity.Computability.PartrecTypes
import Shared.Complexity.Machines.SlowGrowth
import Shared.Cryptography.Monotonic
import Shared.LinearAlgebra.GrowthTactic

/-!
# Choosing the number of messages

`Tradeoff` says that one polynomial-time protocol defeats eavesdroppers of any polynomial size, given enough messages.
If the number of messages tends to infinity, however slowly, it defeats them all. This is Step 1 of Constructions 12.3
and 14.18. If the number is a large constant, it defeats those of one large degree, as Section 4.4 remarks.

The explicit running times come from rescaling and from nothing else. Parties who use a high root of λ as their security
parameter take time O(λ) for each message, while a polynomial in λ is still a polynomial in the root. So these times say
nothing about the speed of a protocol in its own parameter. The paper obtains its exponent 10 by counting the operations
of the protocol of Part III, and we do not check that count.

| File | What happens there |
|-|-|
| `Definitions` | The statement `Tradeoff`. |
| `Roots` | A polynomial in a high root of λ is O(λ). |
| `LinearTime` | A Turing machine takes such a root in linear time. |
| `RunningTime` | The parties take polynomial time, or linear time for each message at a root. |
-/

namespace PlantedClique

open Complexity Cryptography Filter

/-! ## Security at a root -/

namespace Family.Outruns

variable {F : Family}

/-- Security is kept when the parties use a root of `n` in place of `n`. It only takes more messages. -/
theorem atSize (h : F.Outruns) (j C : ℕ) : ∃ r₀, ∀ R : ℕ → ℕ, (∀ᶠ k in atTop, r₀ ≤ R k ∧ R k ≤ k) →
    AtSize (· ^ C) fun n S ε => (F.atRoot j R n).error ≤ ε ∧ (F.atRoot j R n).Secure S ε := by
  -- If `n` is at most the power `d` of its root, we ask for security against the exponent `d C`.
  obtain ⟨d, polynomial⟩ := exists_le_root_pow j
  obtain ⟨r₀, good⟩ := h (d * C)
  refine ⟨r₀, fun R enough => ?_⟩
  filter_upwards [(tendsto_root j).eventually (good.and enough), polynomial, eventually_gt_atTop 0]
    with n ⟨good, low, high⟩ le positive
  obtain ⟨correct, secure⟩ := good _ low high
  have size : n ^ C ≤ root j n ^ (d * C) := by rw [pow_mul]; gcongr
  have weaker : 1 / (root j n : ℝ) ^ (d * C) ≤ 1 / (n ^ C : ℕ) := by rw [← Nat.cast_pow]; gcongr 1 / (?_ : ℕ)
  exact ⟨correct.trans weaker, secure.mono size weaker⟩

/-- So a number of messages that tends to infinity defeats every polynomial, at any root. -/
theorem polynomially (h : F.Outruns) (j : ℕ) {R : ℕ → ℕ} (small : ∀ k, R k ≤ k) (grows : Tendsto R atTop atTop) :
    Polynomially fun n S ε => (F.atRoot j R n).error ≤ ε ∧ (F.atRoot j R n).Secure S ε := fun C =>
  have ⟨r₀, secure⟩ := h.atSize j C
  secure R ((grows.eventually_ge_atTop r₀).mono fun k large => ⟨large, small k⟩)

end Family.Outruns

/-! ## Three choices -/

namespace Tradeoff

variable {χ : ℕ → ℕ}

/-- The parties may not have the time to compute χ, but they can compute a function `R ≤ χ` that still tends to
infinity. -/
private theorem exists_slower (computable : Computable χ) (mono : Monotone χ) (unbounded : Tendsto χ atTop atTop) :
    ∃ R : ℕ → ℕ, PolyTime R ∧ (∀ n, R n ≤ χ n) ∧ (∀ n, R n ≤ n) ∧ Tendsto R atTop atTop := by
  simpa only [tendsto_atTop_atTop]
    using computable.turingComputable.exists_polyTime_below mono (mono.tendsto_atTop_atTop_iff.1 unbounded)

/-- **A slowly growing number of messages defeats every polynomial.** The parties send `R n` messages. They need no
root, so its order is `2 ^ 0`. -/
theorem keyAgreement (h : Tradeoff) (computable : Computable χ) (mono : Monotone χ)
    (unbounded : Tendsto χ atTop atTop) : KeyAgreementIn χ Polynomially := by
  obtain ⟨F, outruns⟩ := h
  obtain ⟨R, fast, below, small, grows⟩ := exists_slower computable mono unbounded
  have few (n : ℕ) : (F.protocol (R n, n)).messages ≤ χ n := (F.messages_eq _ _).trans_le (below n)
  exact ⟨_, _, _, fun n => F.protocol (R n, n), F.isEfficient fast, few, outruns.polynomially 0 small grows⟩

/-- **The same in time O(λ^e), for any e ≥ 2.** At a high root of λ there are at most λ messages, and each takes
time O(λ). -/
theorem fastKeyAgreement (h : Tradeoff) {e : ℕ} (quadratic : 2 ≤ e) (computable : Computable χ) (mono : Monotone χ)
    (unbounded : Tendsto χ atTop atTop) : KeyAgreementInTime (· ^ e) χ Polynomially := by
  obtain ⟨F, outruns⟩ := h
  obtain ⟨R, fast, below, small, grows⟩ := exists_slower computable mono unbounded
  obtain ⟨j, linear⟩ := (F.partiesTake_atRoot (R := fun _ k => R k) (fast.ptime.pull _ PTime.self.snd).polyTime).exists
  obtain ⟨c, linear⟩ := linear 0
  have few (n : ℕ) : (F.atRoot j R n).messages ≤ χ n :=
    (F.messages_eq _ _).trans_le ((below _).trans (mono (root_le j n)))
  have time : ∀ᶠ n in atTop, ((F.atRoot j R n).messages + 1) * (c * (n + 1)) ≤ 4 * c * n ^ e := by
    filter_upwards [eventually_ge_atTop 1] with n positive
    have few := (small (root j n)).trans (root_le j n)
    calc _ ≤ 2 * n * (c * (2 * n)) := by rw [F.messages_eq]; gcongr <;> omega
      _ = 4 * c * n ^ 2 := by ring
      _ ≤ 4 * c * n ^ e := by gcongr
  exact ⟨_, _, _, F.atRoot j R, linear, .of_bound (4 * c : ℕ) (mod_cast time), few, outruns.polynomially j small grows⟩

/-- **A constant number of messages gives any polynomial gap.** The root that makes the parties' time linear is chosen
first, because the degree of their time does not depend on the number of messages. That number is then chosen to defeat
Eve. -/
theorem polynomialGap (h : Tradeoff) (C : ℕ) :
    ∃ messages : ℕ, KeyAgreementInTime (fun n => n) (fun _ => messages) (AtSize (· ^ C)) := by
  obtain ⟨F, outruns⟩ := h
  obtain ⟨j, linear⟩ := (F.partiesTake_atRoot (R := fun r _ => r) PTime.self.fst.polyTime).exists
  obtain ⟨r, secure⟩ := outruns.atSize j C
  obtain ⟨c, linear⟩ := linear r
  exact ⟨r, _, _, _, F.atRoot j fun _ => r, linear, by simp only [F.messages_eq]; growth,
    fun n => (F.messages_eq _ _).le, secure _ ((eventually_ge_atTop r).mono fun _ large => ⟨le_rfl, large⟩)⟩

end Tradeoff

end PlantedClique
