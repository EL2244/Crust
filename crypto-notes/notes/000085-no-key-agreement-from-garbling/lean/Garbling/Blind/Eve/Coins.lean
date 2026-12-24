import Garbling.Blind.Requests
import Garbling.Common.Locality

/-!
# The coins of an iteration can be tossed in advance

The attack by requests samples its decoys as it goes, from laws that depend on the transcript and on earlier answers. To
say that one iteration is independent of the others, we turn it into a random choice of a deterministic *strategy*, made
before anything is known.
-/

noncomputable section
namespace Garbling.Blind.Eve
open Cryptography Classical

variable {α : Type} (σ : Setting)

/-- The value of `ψ` at the output, or 1 if a request is harmful. This is `Setting.regret` for a deterministic
algorithm. -/
def score (H : Table) (K : Finset Query) (ψ : α → ℝ) (A : QueryAlg Request Answer α) : ℝ :=
  if ∀ r ∈ A.asked (Request.answer σ.F H), r.Harmless σ.n H K then ψ (A.run (Request.answer σ.F H)) else 1

/-- A law of deterministic algorithms that keep within the budget does as well as the randomized algorithm `A`. -/
def Imitates (μ : Law (QueryAlg Request Answer α)) (A : RandAlg Request Answer α) (b : ℕ) : Prop :=
  (∀ alg ∈ μ.support, alg.CostsAtMost (Request.price σ.Λ) b) ∧
    ∀ H ∈ σ.table.support, ∀ K ψ, (∀ a, ψ a ≤ 1) → μ.ex (score σ H K ψ) ≤ σ.regret H K ψ A b

/-- At each request, toss in advance the coins for every answer that it can have. -/
theorem exists_imitates [Inhabited α] (A : RandAlg Request Answer α) (b : ℕ) : ∃ μ, Imitates σ μ A b := by
  induction A generalizing b with
  | ret a => exact ⟨.pure (.ret a), by simp, by simp [score, Setting.regret]⟩
  | ask r k ih =>
    by_cases cheap : r.price σ.Λ ≤ b
    case neg =>
      exact ⟨.pure (.ret default), by simp, fun H _ K ψ h => by simpa [score, Setting.regret, cheap] using h _⟩
    choose μ hμ using fun a => ih a (b - r.price σ.Λ)
    obtain ⟨ν, mem, ex⟩ := exists_joint μ (σ.table.support.image fun H => r.answer σ.F H)
    refine ⟨ν.map (.ask r), fun alg h => ?_, fun H hH K ψ h => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 h
      exact ⟨cheap, fun a => (hμ a).1 _ (mem f hf a)⟩
    rw [Setting.regret, Law.ex_map]
    by_cases harmless : r.Harmless σ.n H K
    · rw [ite_eq_left ⟨harmless, cheap⟩]
      refine le_trans (le_of_eq ?_) ((hμ _).2 H hH K ψ h)
      rw [← ex _ (Finset.mem_image_of_mem _ hH)]
      exact Law.ex_congr _ fun f => if_congr (by simp [harmless]) rfl rfl
    · simp [score, harmless]
  | sample ν k ih =>
    choose μ hμ using fun i => ih i b
    refine ⟨ν.bind μ, fun alg mem => ?_, fun H hH K ψ h => ν.ex_mono fun i => (hμ i).2 H hH K ψ h⟩
    obtain ⟨i, -, mem⟩ := Law.mem_support_bind.1 mem
    exact (hμ i).1 alg mem

/-- The attack by requests, with its coins fixed. -/
abbrev Strategy : Type := List σ.C.Msg → QueryAlg Request Answer σ.C.Key

/-- A real execution is given by the table and the parties' coins. -/
abbrev Execution : Type := Table × (Party → σ.C.Mem)

/-- The law of the real execution. -/
def executions : Law (Execution σ) := σ.table.prod (Law.pi σ.C.start)

variable {σ}

/-- The transcript and the two keys. -/
def outcomeOf (ω : Execution σ) : σ.C.Outcome := (σ.C.rest σ.n [] ω.2).run (oracle σ.F ω.1)

/-- The parties' queries. -/
def realOf (ω : Execution σ) : List Query := (σ.C.rest σ.n [] ω.2).asked (oracle σ.F ω.1)

/-- By how much the test `T` prefers Alice's key to that of the strategy, if its requests are served faithfully. It
counts as 1 if they disturb an entry of `K`. -/
def idealGap (T : σ.C.Outcome → Prop) (K : Finset Query) (ω : Execution σ) (f : Strategy σ) : ℝ :=
  score σ ω.1 K (σ.gap T (outcomeOf ω)) (f (outcomeOf ω).1)

/-- A strategy drawn from `ν` keeps within the budget and has loss `δ`, whichever `n` entries have to be left alone. -/
structure Breaks (ν : Law (Strategy σ)) (budget : ℕ) (δ : ℝ) : Prop where
  cheap : ∀ f ∈ ν.support, ∀ tr, (f tr).CostsAtMost (Request.price σ.Λ) budget
  loss : ∀ T (K : Execution σ → Finset Query), (∀ ω, (K ω).card ≤ σ.n) →
    ((executions σ).ex fun ω => ν.ex (idealGap T (K ω) ω)) ≤ δ

/-- An attack by requests is as good with its coins tossed in advance. -/
theorem exists_strategies {budget : ℕ} {δ : ℝ} (h : σ.BrokenByRequests budget δ) :
    ∃ ν : Law (Strategy σ), Breaks ν budget δ := by
  obtain ⟨A, breaks⟩ := h
  choose μ imitates using fun tr => exists_imitates σ (A tr) budget
  obtain ⟨ν, mem, ex⟩ := exists_joint μ ((executions σ).support.image fun ω => (outcomeOf ω).1)
  refine ⟨ν, fun f hf tr => (imitates tr).1 _ (mem f hf tr), fun T K card => ?_⟩
  refine le_trans
    (b := (executions σ).ex fun ω => σ.regret ω.1 (K ω) (σ.gap T (outcomeOf ω)) (A (outcomeOf ω).1) budget)
    (Law.ex_mono_support _ fun ω hω => ?_) (breaks T (fun H m => K (H, m)) fun _ _ => card _)
  refine (ex _ (Finset.mem_image_of_mem _ hω) (score σ ω.1 (K ω) (σ.gap T (outcomeOf ω)))).trans_le ?_
  exact (imitates _).2 _ (Law.mem_support_prod.1 hω).1 _ _ (σ.gap_le_one _ _)

/-- A list of independent samples. -/
def samples (ν : Law α) : ℕ → Law (List α)
  | 0 => .pure []
  | i + 1 => (samples ν i).bind fun l => ν.map (· :: l)

theorem of_mem_samples {ν : Law α} {i : ℕ} {l : List α} (h : l ∈ (samples ν i).support) :
    l.length = i ∧ ∀ a ∈ l, a ∈ ν.support := by
  induction i generalizing l with
  | zero => simp_all [samples]
  | succ i ih =>
    obtain ⟨l, hl, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨a, ha, rfl⟩ := Law.mem_support_map.1 h
    exact ⟨congrArg (· + 1) (ih hl).1, List.forall_mem_cons.2 ⟨ha, (ih hl).2⟩⟩

end Garbling.Blind.Eve
