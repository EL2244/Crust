import Shared.Probability.Concentration.Hoeffding
import TensorIsomorphism.Definitions.Walk
import TensorIsomorphism.Walk.Fools

/-!
# Signed cancellation (Lemma 7.3)

This file knows nothing about ladders. It is about any run in which Bob draws Stop, Relay and Read with the weights of
the protocol. Count each transcript with a plus sign if he guesses `1` and with a minus sign if he guesses `0`. The sum
telescopes, and what is left at the top shows both that his guess leans towards Alice's bit and that Eve cannot predict
it.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Finset Real

/-- The sign `σ = 2 s - 1` of a guess. -/
def sign (s : F2) : ℝ := if s = 1 then 1 else -1

@[simp] theorem sign_zero : sign 0 = -1 := ite_eq_right (by decide)
@[simp] theorem sign_one : sign 1 = 1 := ite_eq_left rfl

/-- Hoeffding's inequality for a majority vote. -/
theorem pr_majority_ne_le {vote : Law F2} {κ : F2} {η : ℝ} (nonneg : 0 ≤ η) (h : 1 / 2 + η ≤ vote.pr (· = κ)) (N : ℕ) :
    (vote.iid (Fin N)).pr (majority · ≠ κ) ≤ exp (-(2 * N * η ^ 2)) := by
  have bound := Law.hoeffding_majority (fun _ : Fin N => vote) (fun _ b => b = κ) (fun _ => h) nonneg
  rw [Fintype.card_fin] at bound
  refine (Law.pr_mono _ fun b wrong => ?_).trans bound
  have total : #{r | b r = 0} + #{r | b r = 1} = N := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    exact (sum_congr rfl (g := fun _ => 1) fun r _ => by generalize b r = c; revert c; decide).trans (by simp)
  by_contra most
  rcases F2.eq_zero_or_one κ with rfl | rfl
  exacts [wrong (ite_eq_right (by omega)), wrong (ite_eq_left (by omega))]

/-- The weights of the strategies, as Construction 7.2 lists them. -/
theorem ex_randomStrategy {L : ℕ} (pos : 1 ≤ L) (f : Strategy → ℝ) : (4 * L - 3 : ℕ) * (randomStrategy L).ex f =
    f .read + ∑ i ∈ range (L - 1), (f (.stop i) + f (.stop (i + 1)) + 2 * f (.relay (i + 1))) := by
  have tickets : Fintype.card (Option (Fin (L - 1) × Fin 4)) = 4 * L - 3 := by simp; omega
  rw [randomStrategy, Law.ex_map, ex_unif, tickets, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)),
    Fintype.sum_option, Fintype.sum_prod_type, sum_range]
  refine congrArg (f .read + ·) (sum_congr rfl fun i _ => ?_)
  rw [Fin.sum_univ_four, two_mul, ← add_assoc]
  rfl

/-- A run with `L` rounds and transcripts in `T`. For each bit of Alice's it gives the laws of the transcript under Stop
and Relay, and the joint law of the transcript and the guess under Read. -/
structure Run (T : Type) where
  L : ℕ
  stop : F2 → ℕ → Law T
  relay : F2 → ℕ → Law T
  read : F2 → Law (T × F2)

namespace Run
variable {T : Type} (R : Run T)

/-- The transcript and Bob's guess, given Alice's bit and his strategy. -/
def play (a : F2) : Strategy → Law (T × F2)
  | .stop j => (R.stop a j).map (·, 1)
  | .relay j => (R.relay a j).map (·, 0)
  | .read => R.read a

/-- The same, given only her bit. -/
def given (a : F2) : Law (T × F2) := (randomStrategy R.L).bind (R.play a)

/-- Her bit, the transcript and his guess. -/
def outcome : Law (F2 × T × F2) := (unif F2).bind fun a => (R.given a).map (a, ·)

/-- What Eve sees of the run if the key is `κ`. -/
def seen (κ : F2) : Law (T × F2) := R.outcome.map fun o => (o.2.1, κ + o.2.2)

/-- The total weight of the strategies. -/
def Λ : ℕ := 4 * R.L - 3

/-- What she sees of `N = 8 λ Λ²` runs, together with the key. -/
def session (lam : ℕ) : Law ((Fin (8 * lam * R.Λ ^ 2) → T × F2) × F2) :=
  (unif F2).bind fun κ => ((R.seen κ).iid _).map (·, κ)

/-- The signed measure `Δ(τ) = Pr[τ, s = 1] - Pr[τ, s = 0]`, applied to a function of the transcript. -/
def Δ (φ : T → ℝ) : ℝ := R.outcome.ex fun o => sign o.2.2 * φ o.2.1

/-- The part of the transcripts on which Read guesses `1` although `a = 0`. -/
def err (φ : T → ℝ) : ℝ := (R.read 0).ex fun p => if p.2 = 1 then φ p.1 else 0

/-- The conditions of Lemma 7.3 that involve no adversary. -/
structure Balanced (δ : ℝ) : Prop where
  one_le : 1 ≤ R.L
  read_requests : ∀ a, (R.read a).map Prod.fst = R.stop a (R.L - 1)
  /-- (i) -/
  read_one : ∀ p ∈ (R.read 1).support, p.2 = 1
  read_zero : (R.read 0).pr (·.2 = 1) ≤ δ
  le_half : δ ≤ 1 / 2
  /-- (ii) -/
  relay_one : ∀ i, i + 1 < R.L → R.relay 1 (i + 1) = R.stop 1 (i + 1)

namespace Balanced
variable {R} {δ : ℝ} (h : R.Balanced δ)
include h

theorem Λ_pos : (0 : ℝ) < R.Λ := Nat.cast_pos.2 (by have := h.one_le; unfold Λ; omega)

theorem abs_err_le {φ : T → ℝ} (bounded : ∀ τ, |φ τ| ≤ 1) : |R.err φ| ≤ δ := by
  refine (Law.abs_ex_le ..).trans (le_trans ?_ h.read_zero)
  rw [Law.pr_eq]
  exact Law.ex_mono _ fun p => by split_ifs; exacts [bounded _, abs_zero.le]

/-! ## The identity -/

theorem sum_over_strategies (a : F2) (φ : T → ℝ) : R.Λ * (R.given a).ex (fun p => sign p.2 * φ p.1) =
    (R.read a).ex (fun p => sign p.2 * φ p.1) +
      ∑ i ∈ range (R.L - 1), ((R.stop a i).ex φ + (R.stop a (i + 1)).ex φ - 2 * (R.relay a (i + 1)).ex φ) := by
  simp only [Λ, given, Law.ex_bind, ex_randomStrategy h.one_le, play, Law.ex_map, sign_zero, sign_one,
    one_mul, neg_one_mul, Law.ex_neg, mul_neg, sub_eq_add_neg]

/-- For `a = 1` a relay is a stop one level down, and everything cancels but the stop at the top. -/
theorem signed_one (φ : T → ℝ) : R.Λ * (R.given 1).ex (fun p => sign p.2 * φ p.1) = (R.stop 1 0).ex φ := by
  have read : (R.read 1).ex (fun p => sign p.2 * φ p.1) = (R.stop 1 (R.L - 1)).ex φ := by
    rw [← h.read_requests]
    exact Law.ex_congr_support _ fun p hp => by simp [h.read_one p hp]
  rw [h.sum_over_strategies, read, sum_congr rfl (g := fun i => (R.stop 1 i).ex φ - (R.stop 1 (i + 1)).ex φ)
    fun i hi => by rw [h.relay_one i (by have := mem_range.1 hi; omega)]; ring, sum_range_sub', add_sub_cancel]

/-- For `a = 0` a relay only looks like a stop, and Read can be wrong. -/
theorem signed_zero (φ : T → ℝ) : R.Λ * (R.given 0).ex (fun p => sign p.2 * φ p.1) =
    -(R.stop 0 0).ex φ + 2 * ∑ i ∈ range (R.L - 1), ((R.stop 0 i).ex φ - (R.relay 0 (i + 1)).ex φ) + 2 * R.err φ := by
  have read : (R.read 0).ex (fun p => sign p.2 * φ p.1) = 2 * R.err φ - (R.stop 0 (R.L - 1)).ex φ := by
    rw [← h.read_requests, err, Law.ex_map, ← Law.ex_const_mul, ← Law.ex_sub]
    exact Law.ex_congr _ fun p => by unfold sign; split_ifs <;> ring
  rw [h.sum_over_strategies, read, sum_congr rfl
    (g := fun i => ((R.stop 0 (i + 1)).ex φ - (R.stop 0 i).ex φ) + 2 * ((R.stop 0 i).ex φ - (R.relay 0 (i + 1)).ex φ))
    fun i _ => by ring, sum_add_distrib, sum_range_sub fun i => (R.stop 0 i).ex φ, ← mul_sum]
  ring

/-- **Equation (7.1).** -/
theorem cancellation (φ : T → ℝ) : 2 * R.Λ * R.Δ φ = (R.stop 1 0).ex φ - (R.stop 0 0).ex φ +
    2 * ∑ i ∈ range (R.L - 1), ((R.stop 0 i).ex φ - (R.relay 0 (i + 1)).ex φ) + 2 * R.err φ := by
  simp only [Δ, outcome, Law.ex_bind, Law.ex_map, ex_unif_F2]
  linarith [h.signed_one φ, h.signed_zero φ]

/-! ## Alice learns the key -/

theorem guess_leans : 1 / 2 + 1 / (4 * R.Λ) ≤ R.outcome.pr fun o => o.2.2 = o.1 := by
  have right (a : F2) : (R.given a).pr (·.2 = a) = 1 / 2 + sign a / 2 * (R.given a).ex fun p => sign p.2 * 1 := by
    rw [Law.pr_eq, ← Law.ex_const_mul, ← (R.given a).ex_const (1 / 2), ← Law.ex_add]
    exact Law.ex_congr _ fun p => by
      rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one p.2 with e | e <;> norm_num [e]
  have rare := (le_abs_self _).trans ((h.abs_err_le (φ := fun _ => 1) fun _ => abs_one.le).trans h.le_half)
  have cancel : (R.Λ : ℝ) * (1 / (4 * R.Λ)) = 1 / 4 := by have := h.Λ_pos.ne'; field_simp
  refine le_of_mul_le_mul_left ?_ h.Λ_pos
  simp only [outcome, Law.pr_bind, Law.pr_map, ex_unif_F2, right, sign_zero, sign_one]
  have one := h.signed_one fun _ => 1
  have zero := h.signed_zero fun _ => 1
  simp only [Law.ex_const, sub_self, sum_const_zero] at one zero
  linarith

/-- **The first half of Lemma 7.3.** Alice's majority over `8 λ Λ²` runs is wrong with probability at most
`e ^ (-λ)`. -/
theorem error_le (κ : F2) (lam : ℕ) :
    ((R.outcome.iid (Fin (8 * lam * R.Λ ^ 2))).pr fun o => (majority fun r => κ + (o r).2.2 + (o r).1) ≠ κ) ≤
      exp (-lam) := by
  have pos := h.Λ_pos
  have votes : ∀ κ a s : F2, s = a → κ + s + a = κ := by decide
  have bound := pr_majority_ne_le (vote := R.outcome.map fun o => κ + o.2.2 + o.1) (κ := κ) (by positivity)
    (h.guess_leans.trans (Law.pr_mono _ fun _ => votes κ _ _)) (8 * lam * R.Λ ^ 2)
  rw [Law.iid, Law.pi_map] at bound
  exact bound.trans_eq (congrArg (fun x => exp (-x)) (by push_cast; field_simp; ring))

/-! ## Eve does not -/

variable [Bits T] {V : Type} [Bits V] {Eve : V → Law F2} {w : ℕ} {ε₀ ε₁ : ℝ}

/-- Under conditions (iii) and (iv), Eve does not notice if the guess of one run is flipped. -/
theorem flip_unnoticed (relays : ∀ i, i + 1 < R.L → Fools Eve w ε₁ (R.relay 0 (i + 1)) (R.stop 0 i))
    (top : Fools Eve w ε₀ (R.stop 1 0) (R.stop 0 0)) :
    Fools Eve w ((ε₀ + 2 * (R.L - 1) * ε₁ + δ) / R.Λ) (R.seen 0) (R.seen 1) := by
  intro C circuit
  let accept (b : F2) (τ : T) : ℝ := (Eve (C (τ, b))).pr (· = 1)
  let φ (τ : T) := accept 1 τ - accept 0 τ
  have flipping : advantage (fun x => Eve (C x)) (R.seen 0) (R.seen 1) = |R.Δ φ| := by
    refine congrArg abs ((R.outcome.ex_sub _ _).symm.trans (Law.ex_congr _ fun ⟨_, τ, s⟩ => ?_))
    rcases F2.eq_zero_or_one s with rfl | rfl
    · exact (neg_sub (accept 1 τ) (accept 0 τ)).symm.trans (by simp [φ])
    · exact show φ τ = _ by simp
  have fooled {ε μ ν} (h : Fools Eve w ε μ ν) : |μ.ex φ - ν.ex φ| ≤ 2 * ε := by
    have each (b : F2) : |μ.ex (accept b) - ν.ex (accept b)| ≤ ε := h.map_proj (IsProj.id.prodMk (.const b)) C circuit
    rw [Law.ex_sub, Law.ex_sub, sub_sub_sub_comm, two_mul]
    exact (abs_sub _ _).trans (add_le_add (each 1) (each 0))
  have middle := (abs_sum_le_sum_abs _ (range (R.L - 1))).trans
    (sum_le_sum fun i hi => fooled (relays i (by have := mem_range.1 hi; omega)).symm)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pred h.one_le] at middle
  have read : |R.err φ| ≤ δ := h.abs_err_le fun τ => abs_sub_le_iff.2
    ⟨(sub_le_self _ (Law.pr_nonneg ..)).trans (Law.pr_le_one ..),
      (sub_le_self _ (Law.pr_nonneg ..)).trans (Law.pr_le_one ..)⟩
  rw [flipping, le_div_iff₀ h.Λ_pos, ← abs_of_pos h.Λ_pos, ← abs_mul, abs_le]
  have identity := h.cancellation φ
  constructor
  · linarith [(abs_le.1 (fooled top)).1, (abs_le.1 middle).1, (abs_le.1 read).1]
  · linarith [(abs_le.1 (fooled top)).2, (abs_le.1 middle).2, (abs_le.1 read).2]

/-- Her views for the two keys differ by flipping all `N` guesses. Flip them one at a time, and halve the sum. -/
theorem key_hidden (relays : ∀ i, i + 1 < R.L → Fools Eve w ε₁ (R.relay 0 (i + 1)) (R.stop 0 i))
    (top : Fools Eve w ε₀ (R.stop 1 0) (R.stop 0 0)) (lam : ℕ) :
    Fools Eve w (4 * lam * R.Λ * (ε₀ + 2 * (R.L - 1) * ε₁ + δ)) (R.session lam)
      (((R.session lam).map Prod.fst).prod (unif F2)) := by
  have allRuns := Fools.pi fun _ : Fin (8 * lam * R.Λ ^ 2) => h.flip_unnoticed relays top
  refine (Fools.key (view := fun κ => (R.seen κ).iid _) allRuns (session := R.session lam) rfl).mono le_rfl
    (le_of_eq ?_)
  have pos := h.Λ_pos
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The second half of Lemma 7.3.** The other runs are wired into the circuit, so a classical reduction has no gates
of its own. -/
theorem secure {𝒜 : Adversaries} {S S' lam : ℕ} (le : S + 𝒜.cost 0 (len ((Fin (8 * lam * R.Λ ^ 2) → T × F2) × F2)) ≤ S')
    (relays : ∀ i, i + 1 < R.L → R.relay 0 (i + 1) ≈[𝒜, S', ε₁] R.stop 0 i) (top : R.stop 1 0 ≈[𝒜, S', ε₀] R.stop 0 0) :
    R.session lam ≈[𝒜, S, 4 * lam * R.Λ * (ε₀ + 2 * (R.L - 1) * ε₁ + δ)]
      ((R.session lam).map Prod.fst).prod (unif F2) :=
  Adversaries.cannotTell_iff.2 fun _ small =>
    (h.key_hidden (fun i lt => ((relays i lt).mono le le_rfl).fools small) ((top.mono le le_rfl).fools small)
      lam).advantage_le

end Balanced
end Run
end TensorIsomorphism
