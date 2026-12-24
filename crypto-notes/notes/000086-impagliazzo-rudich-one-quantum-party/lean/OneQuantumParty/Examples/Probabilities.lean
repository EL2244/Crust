import Shared.Quantum.Mixed.Laws
import OneQuantumParty.NormalForm.Runs

/-!
# A check on the definition of a protocol

`Protocol.prob` is defined by a recursion on unnormalized states. It is indeed a probability distribution. The same fact
for two quantum machines is `QuantumProtocol.exists_law`.
-/

noncomputable section
namespace OneQuantumParty
open Matrix Shared.Quantum NormalForm
variable {X Y W B M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype W] [DecidableEq W] [Fintype M] [Fintype K]

theorem Steps.isLinear_prob (S : Steps X Y (Memory X Y W) B M K) (H : X → Y) (b : B) (E : Event M K) :
    IsLinearMap ℝ fun ρ => S.prob H ρ b E := by
  classical
  induction S generalizing b E with
  | aliceComputes Φ valid next ih => exact (ih b E).comp_kraus valid.hasKraus
  | aliceSends Φ valid next ih => exact .sum fun m => (ih m b _).comp_kraus (valid.hasKraus m)
  | aliceQueries next ih => exact (ih b E).comp_kraus (isChannel_quantumQuery H).hasKraus
  | bobComputes step next ih =>
    exact ⟨by simp [prob, (ih _ E).map_add, Law.ex_add], by simp [prob, (ih _ E).map_smul, Law.ex_const_mul]⟩
  | bobSends message next ih => exact ih _ b _
  | bobQueries point store next ih => exact ih _ E
  | finish aliceKey _ bobKey =>
    exact .sum fun a => ⟨by simp [expectation_add_right, ite_add_ite], by simp [expectation_smul_right]⟩

theorem Steps.exists_law (S : Steps X Y (Memory X Y W) B M K) (H : X → Y) (ρ : State (Memory X Y W)) (b : B) :
    ∃ μ : Law (List M × K × K), ∀ E, S.prob H ρ b E = μ.pr fun z => E z.1 z.2.1 z.2.2 := by
  induction S generalizing ρ b with
  | aliceComputes Φ valid next ih => exact ih ⟨_, valid.isDensity ρ.2⟩ b
  | aliceSends Φ valid next ih =>
    choose μ hμ using ih
    refine ⟨(measure valid ρ).bind fun z => (μ z.1 z.2 b).map fun o => (z.1 :: o.1, o.2), fun E => Eq.symm ?_⟩
    rw [Law.pr_bind]
    exact ex_measure valid ρ (fun m => (next m).isLinear_prob H b _) fun m τ => (hμ m τ b fun t => E (m :: t)).symm
  | aliceQueries next ih => exact ih ⟨_, (isChannel_quantumQuery H).isDensity ρ.2⟩ b
  | bobComputes step next ih =>
    choose μ hμ using ih ρ
    exact ⟨(step b).bind μ, fun E => (step b).ex_congr fun b' => hμ b' E⟩
  | bobSends message next ih =>
    obtain ⟨μ, hμ⟩ := ih (message b) ρ b
    exact ⟨μ.map fun o => (message b :: o.1, o.2), fun E => hμ _⟩
  | bobQueries point store next ih => exact ih ρ _
  | finish aliceKey valid bobKey =>
    exact ⟨(valid.law ρ.2).map fun a => ([], a, bobKey b), fun E => by simp [prob, Law.pr, valid.ex_law]⟩

/-- For each oracle, the transcript and the keys have a probability distribution. -/
theorem Protocol.exists_law (P : Protocol X Y M K) (H : X → Y) :
    ∃ μ : Law (List M × K × K), ∀ E, P.prob H E = μ.pr fun z => E z.1 z.2.1 z.2.2 :=
  P.steps.exists_law H ⟨_, P.aliceStart_isDensity⟩ _

end OneQuantumParty
