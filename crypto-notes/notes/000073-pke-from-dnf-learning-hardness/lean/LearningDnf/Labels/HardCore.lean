import LearningDnf.Background.Minimax
import LearningDnf.Labels.Boosting
import LearningDnf.Labels.Defs
import LearningDnf.Labels.NextBit

/-! # The hard-core lemma for learners -/

noncomputable section
namespace LearningDnf.HardCore
open Pke Chance

variable {N S : ℕ} {𝒯 : Target N → Prop} (hard : ∀ A : Learner N (Fin S) S, ¬∀ τ, 𝒯 τ → A.error τ ≤ 1 / N)
include hard

/-- By boosting, no small learner has an edge on all smooth reweightings of the targets. By the minimax theorem, one
mixture of them defeats all small predictors. -/
theorem exists_hard_targets {s k : ℕ} (N_pos : 0 < N) (N_le : N ≤ s) (two_le : 2 ≤ k) (k_le : k ≤ s) (log : 2 * s ≤ 2 ^ k)
    (size : s ^ 150 ≤ S) :
    ∃ (Ω : Coins) (τ : Ω → Target N), (∀ ω, ∃ τ₀, 𝒯 τ₀ ∧ (τ ω).Reweights τ₀ (4 * N * k)) ∧
      ∀ P : Predictor N (Fin s), HasCirc P s → 1 / 2 - 1 / s ≤ (unif Ω).ex fun ω => (τ ω).error P := by
  let Small := {P : Predictor N (Fin s) // HasCirc P s}
  let Smooth := {τ : Target N // ∃ τ₀, 𝒯 τ₀ ∧ τ.Reweights τ₀ (4 * N * k)}
  have : Nonempty Small := ⟨⟨fun _ => 0, (IsProj.const _).hasCirc⟩⟩
  have s_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have no_weak_learner : ¬∃ (Ω : Coins) (P : Ω → Small), ∀ τ : Smooth,
      1 / 2 + 1 / (s : ℝ) / 2 ≤ (unif Ω).ex fun ω => 1 - τ.1.error (P ω).1 := by
    rintro ⟨Ω, P, edge⟩
    obtain ⟨A, learns⟩ := Boosting.boost ⟨Ω, fun ω => (P ω).1, fun ω => (P ω).2⟩ N_pos N_le two_le k_le log
    obtain ⟨A', same⟩ := A.enlarge ((Fintype.card_fin _).trans_le size) size
    refine hard A' fun τ₀ mem => (same τ₀).trans_le (learns τ₀ fun τ smooth => ?_)
    have := edge ⟨τ, τ₀, mem, smooth⟩
    rw [Law.ex_sub, Law.ex_const] at this
    unfold Learner.error
    dsimp only at this ⊢
    linarith
  obtain ⟨Ω, τ, defeats⟩ := exists_hard_mixture_of_bounded (fun (P : Small) (τ : Smooth) => 1 - τ.1.error P.1)
    (δ := 1 / (s : ℝ) / 2) (fun _ _ => sub_nonneg.2 (Target.error_le_one _ _))
    (fun _ _ => sub_le_self _ (Target.error_nonneg _ _)) no_weak_learner (by positivity)
  refine ⟨Ω, fun ω => (τ ω).1, fun ω => (τ ω).2, fun P small => ?_⟩
  have := defeats ⟨P, small⟩
  rw [Law.ex_sub, Law.ex_const] at this
  dsimp only at this ⊢
  linarith

/-- **The hard-core lemma.** If the targets are hard to learn, then the labels look random for some mixture of smooth
reweightings of them. -/
theorem exists_hard_labels {L : ℕ} {C : Class N} (mem : ∀ τ, 𝒯 τ → C τ.f) (N_pos : 0 < N) (L_pos : 0 < L) (N_le : N ≤ 2 ^ L)
    (size : 2 ^ (300 * L) ≤ S) :
    ∃ d : HardLabels C L, ∀ ω, ∃ τ₀, 𝒯 τ₀ ∧ Target.Reweights ⟨d.f ω, d.Ξ, d.point ω⟩ τ₀ (4 * N * (2 * L + 1)) := by
  have room : 2 ^ L < 2 ^ (2 * L) := Nat.pow_lt_pow_right one_lt_two (by omega)
  obtain ⟨Ω, τ, smooth, defeats⟩ := exists_hard_targets hard (s := 2 ^ (2 * L)) (k := 2 * L + 1) N_pos (N_le.trans room.le)
    (by omega) Nat.lt_two_pow_self (pow_succ' 2 _).ge (le_trans (le_of_eq (by rw [← pow_mul]; congr 1; omega)) size)
  -- One space of coins serves all the distributions.
  let Ξ : Coins := .of (∀ ω, (τ ω).Ξ)
  let point (ω : Ω) (ξ : Ξ) : V N := (τ ω).point (ξ ω)
  have own (ω : Ω) : (law fun ξ : Ξ => ξ ω) = unif (τ ω).Ξ := law_apply (K := fun ω => (τ ω).Ξ) ω
  refine ⟨⟨Ω, Ξ, fun ω => (τ ω).f, point, fun ω => ?_, fun A _ few => ?_⟩, fun ω => ?_⟩
  · obtain ⟨τ₀, h, same, -⟩ := smooth ω
    exact same ▸ mem τ₀ h
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((few.trans room.le).trans_eq (Fintype.card_fin _).symm)
    refine Indist.mono (labels_look_random (s := 2 ^ L) (ε := 1 / (2 ^ (2 * L) : ℕ)) (fun ω => (τ ω).f) point
      fun P small => ?_) le_rfl ?_
    · refine (defeats (fun p => P (fun a => p.1 (e a), p.2)) ((small.mono room).comp_proj (by fun_prop))).trans_eq
        (ex_congr _ fun ω => ((τ ω).error_restrict P e).trans ?_)
      rw [Target.error, ← law_pi_unif fun _ : A => own ω, ← own ω]
      rfl
    · have few : (Fintype.card A : ℝ) ≤ 2 ^ L := by exact_mod_cast few
      refine (mul_le_mul_of_nonneg_right few (by positivity)).trans_eq ?_
      push_cast
      rw [two_mul, pow_add]
      field_simp
  · obtain ⟨τ₀, h, same, bounded⟩ := smooth ω
    exact ⟨τ₀, h, same, fun E => (congrArg (Law.pr · E) (law_comp (own ω) (τ ω).point)).trans_le (bounded E)⟩

end LearningDnf.HardCore
