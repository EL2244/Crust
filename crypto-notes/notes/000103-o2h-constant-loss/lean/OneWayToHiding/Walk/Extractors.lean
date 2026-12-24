import OneWayToHiding.Walk.Cutting
import OneWayToHiding.Walk.FalseAlarms
import OneWayToHiding.Walk.Finding
import OneWayToHiding.Circuits.Layers
import OneWayToHiding.Circuits.Unpredictable

/-! # Programs that carry out the walk are extractors with its loss -/

noncomputable section
namespace OneWayToHiding.Blocks
open Matrix Shared.Quantum Walk
variable {a b : ℕ} {A : Attacker a b} {h n t : ℕ}

theorem advantage_eq (B : Blocks A h n) (μ : Law (Setting A)) : advantage μ = (μ.map B.setting).ex (·.gap n) := by
  refine μ.ex_congr fun s => ?_
  have gates (i) : (B.block i).queries = 0 := List.countP_eq_zero.2 fun o ho => by
    rcases (B.mem_block i o ho).2 with ⟨g, rfl⟩ | ⟨m, rfl⟩ <;> simp
  simp only [Attacker.accepts, B.op_eq, ← mulVec_mulVec, Circuit.op_of_no_queries (gates _) s.O₀ s.O,
    Circuit.op_of_no_queries (gates _) s.O₁ s.O]
  rfl

/-- If `S` is unpredictable, then the walk without mirrors is seldom next to a crucial query. -/
theorem ex_crucialPart_le [NeZero n] (B : Blocks A h n) {μ : Law (Setting A)} {p : ℝ} (rare : Unpredictable μ p) (t : ℕ) :
    (μ.ex fun s => ‖crucialPart (B.setting s) n (unwatched (B.setting s) n t)‖ ^ 2) ≤ p := by
  classical
  obtain ⟨Φ, blind⟩ : ∃ Φ : _ → _ → _ → History (A.Qubit → Bool) n,
      ∀ s : Setting A, unwatched (B.setting s) n t = Φ s.start s.O s.side :=
    ⟨fun ψ O side => if h : IsState ψ then unwatched (B.setting ⟨⟨ψ, h, O, side, ∅⟩, O, O, fun _ _ => ⟨rfl, rfl⟩⟩) n t else 0,
      fun s => by simp only [dite_eq_left s.start_isState]; rfl⟩
  have next (c : Clock) : ∃ read : (A.Qubit → Bool) → Bits a, ∀ (s : Setting A) ψ,
      normSq (crucialAt (B.setting s) n c *ᵥ ψ) ≤ outcomeProb ψ (read · ∈ s.S) := by
    have query (i) : ∃ read : (A.Qubit → Bool) → Bits a, ∀ (s : Setting A) ψ,
        normSq (crucialAt (B.setting s) n (.endOf i) *ᵥ ψ) ≤ outcomeProb ψ (read · ∈ s.S) := by
      refine ⟨(B.query i).elim (fun _ _ => false) (input ·.2), fun s ψ => ?_⟩
      simp only [crucialAt, setting]
      split_ifs
      · rw [← outcomeProb_eq_normSq]
        refine outcomeProb_mono ψ fun z => ?_
        rcases B.query i with _ | ⟨_ | _, w⟩
        exacts [False.elim, id, False.elim]
      · simpa using outcomeProb_nonneg ..
    rcases c with (_ | i) | i
    exacts [⟨fun _ _ => false, fun s ψ => by simpa [crucialAt] using outcomeProb_nonneg ..⟩, query i, query i]
  have total : (μ.ex fun s => ‖unwatched (B.setting s) n t‖ ^ 2) = 1 := by
    simp only [unwatched_eq_orbit, (isMirror_pass _ n (isOracle _)).norm_orbit, one_pow, Law.ex_const]
  rw [← mul_one p, ← total]
  simp only [blind, History.norm_sq, sumClock, Law.ex_sum, Law.ex_add, Finset.mul_sum, mul_add, crucialPart_apply]
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_ <;>
    exact Finset.sum_le_sum fun x _ => (μ.ex_mono fun s => (next _).choose_spec s _).trans
      (rare.outcomeProb_le (fun ψ O side => Φ ψ O side _ x) _)

variable {B : Blocks A h n}

namespace Programs
variable (K : B.Programs t)

/-- The extractor of Theorem 10.2, for a fixed number of steps. -/
def detector : Extractor A := ⟨K.Ancilla, .pure K.detect⟩

/-- The extractor of Theorem 10.4, for a fixed number of steps. -/
def finder (l : ℕ) : Extractor A := ⟨K.Ancilla, (lingerLaw l).map K.find⟩

theorem falseAlarms : K.detector.FalseAlarms (4 * t ^ 2) := fun μ p rare => by
  have : NeZero n := ⟨B.pos.ne'⟩
  refine (μ.ex_mono fun s => (K.detect_eq s).trans_le (flagProb_le _ n t)).trans ?_
  rw [Law.ex_const_mul, Law.ex_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => B.ex_crucialPart_le rare j) (by positivity)).trans_eq ?_
  simp; ring

variable {K} {p : Prices} {cost : ℝ} {memory : ℕ}

theorem Uses.detector (uses : K.Uses p cost memory) : K.detector.Uses p cost memory := fun P hP => by
  obtain rfl := Finset.mem_singleton.1 (Law.support_pure K.detect ▸ hP)
  exact uses.1

theorem Uses.finder (uses : K.Uses p cost memory) (l : ℕ) : (K.finder l).Uses p cost memory := fun P hP => by
  obtain ⟨u, -, rfl⟩ := Law.mem_support_map.1 hP
  exact uses.2 u

end Programs

theorem detector_loss (K : ∀ t, B.Programs t) (large : 128 ≤ n) (μ : Law (Setting A)) :
    LossAtMost 30.7 n (advantage μ) fun t => (K t).detector.detects μ := by
  have same (t) : (K t).detector.detects μ = (μ.map B.setting).ex (·.flagProb n t) := μ.ex_congr (K t).detect_eq
  simpa only [same, B.advantage_eq] using constant_loss _ (μ.map B.setting) n large

theorem finder_loss (K : ∀ t, B.Programs t) {l : ℕ} (le : n ≤ 2 ^ l) (μ : Law (Setting A)) :
    LossAtMost (12 * l + 50) n (advantage μ) fun t => ((K t).finder l).finds μ := by
  rw [B.advantage_eq]
  refine (logarithmic_loss _ (μ.map B.setting) n l B.pos le).mono (by positivity) (fun t => ?_)
    (fun t => μ.ex_nonneg _ fun _ => Extractor.outputs_nonneg ..) fun t => μ.ex_le_const fun _ => Extractor.outputs_le_one ..
  exact ((lingerLaw l).ex_comm μ _).trans_le (μ.ex_mono fun s => (lingerLaw l).ex_mono fun u => (K t).le_find u s)

end OneWayToHiding.Blocks
