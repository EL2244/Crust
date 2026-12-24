import BackdooredHashes.OneBit.Model
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# Tossing the simulator's coins in advance

The paper's simulator tosses fresh coins as it goes, whereas a `Simulator` has all its coins in its initial state. The
two come to the same thing: draw at the start a *plan*, which says what the simulator will do for every sequence of `n`
questions and every table of the oracle. After `n` questions the plan is used up, and all further answers are `0`.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography

variable {I State α β : Type}

/-! ## Running a distinguisher against a simulator whose coins are fixed -/

section
variable (S : Simulator (Question I) Bit I Bit) (z : I → Bit)

/-- The distinguisher's output in the ideal world, when the table of the random oracle is `z`. -/
def verdict : BitTest I → S.State → Bool
  | .ret b, _ => b
  | .ask (.inl j) k, s => verdict (k (z j)) s
  | .ask (.inr f) k, s => verdict (k ((S.step s f).run z).1) ((S.step s f).run z).2

/-- The number of bits of `z` that the simulator looks up in that run. -/
def lookups : BitTest I → S.State → ℕ
  | .ret _, _ => 0
  | .ask (.inl j) k, s => lookups (k (z j)) s
  | .ask (.inr f) k, s => ((S.step s f).asked z).length + lookups (k ((S.step s f).run z).1) ((S.step s f).run z).2

theorem verdict_map (g : Bool → Bool) (d : BitTest I) (s : S.State) :
    verdict S z (d.map g) s = g (verdict S z d s) := by
  induction d generalizing s with
  | ret b => rfl
  | ask query k ih => cases query <;> exact ih _ _

end

/-! ## Plans -/

/-- A plan for `n` questions says how to answer the first one, and which plan to follow after that. -/
@[reducible] def Plan (I : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Question I → QueryAlg I Bit (Bit × Plan I n)

/-- The simulator that draws a plan from `μ` and follows it. -/
abbrev followPlan (μ : Law (Σ n, Plan I n)) : Simulator (Question I) Bit I Bit where
  State := Σ n, Plan I n
  init := μ
  step
    | ⟨0, plan⟩, _ => .ret (0, ⟨0, plan⟩)
    | ⟨n + 1, plan⟩, f => (plan f).map fun result => (result.1, ⟨n, result.2⟩)

/-- Replace each output `a` of a decision tree by an independent draw from `next a`. -/
def drawLeaves (next : α → Law β) : QueryAlg I Bit α → Law (QueryAlg I Bit β)
  | .ret a => (next a).map .ret
  | .ask j k => (Law.pi fun b => drawLeaves next (k b)).map (.ask j)

/-- Running the resulting tree is the same as running the old one and drawing afterwards. -/
theorem drawLeaves_map (next : α → Law β) (A : QueryAlg I Bit α) (z : I → Bit) :
    ((drawLeaves next A).map fun B => (B.run z, B.asked z)) = (next (A.run z)).map fun b => (b, A.asked z) := by
  induction A with
  | ret a => rfl
  | ask j k ih =>
    have branch := congrArg (Law.map · fun p => (p.1, j :: p.2)) (ih (z j))
    rw [← Law.pi_map_apply (fun b => drawLeaves next (k b)) (z j)] at branch
    exact branch

variable [Finite I] (S : BitSimulator I State)

instance : Finite (Question I) :=
  Finite.of_surjective (Sum.elim .aboutX .aboutY) fun
    | .aboutX f => ⟨.inl f, rfl⟩
    | .aboutY f => ⟨.inr f, rfl⟩

namespace BitSimulator

/-- Draw everything that `S`, in the state `s`, might do in reply to its next `n` questions. -/
def drawPlan : (n : ℕ) → State → Law (Plan I n)
  | 0, _ => Law.pure ()
  | n + 1, s => Law.pi fun f => (S.step s f).bind (drawLeaves fun result => (drawPlan n result.2).map (result.1, ·))

/-- The first step of a random plan is a step of `S`, and what remains is a random plan for the new state. -/
theorem drawPlan_map (n : ℕ) (s : State) (f : Question I) (z : I → Bit) :
    ((S.drawPlan (n + 1) s).map fun plan => ((plan f).run z, (plan f).asked z)) =
      (S.step s f).bind fun A => (S.drawPlan n (A.run z).2).map fun plan => (((A.run z).1, plan), A.asked z) := by
  rw [← Law.map_map _ (fun plan : Plan I (n + 1) => plan f) fun B => (B.run z, B.asked z), drawPlan, Law.pi_map_apply]
  simp only [Law.bind_map, drawLeaves_map, Law.map_map]

variable (μ : Law (Σ n, Plan I n)) (z : I → Bit) {d : BitTest I} {n : ℕ} {s : State}

/-- A distinguisher that does not outlast the plan cannot tell it from `S`. -/
theorem pr_verdict_drawPlan (short : d.AtMost n) :
    ((S.drawPlan n s).pr fun plan => verdict (followPlan μ) z d ⟨n, plan⟩ = true) = S.accepts z d s := by
  induction d generalizing n s with
  | ret b => cases b <;> simp [verdict, accepts]
  | ask query k ih =>
    obtain _ | n := n
    · simp at short
    rw [QueryAlg.atMost_ask_succ] at short
    obtain j | f := query
    · exact ih _ ((short _).mono n.le_succ)
    have first := congrArg (Law.pr · fun p => verdict (followPlan μ) z (k p.1.1) ⟨n, p.1.2⟩ = true)
      (S.drawPlan_map n s f z)
    simpa only [verdict, accepts, QueryAlg.run_map, Law.pr_map, Law.pr_bind, ih _ (short _)] using first

/-- Against any distinguisher, a plan stays within the budget of `S`. -/
theorem lookups_drawPlan_le {plan : Plan I n} (drawn : plan ∈ (S.drawPlan n s).support) :
    lookups (followPlan μ) z d ⟨n, plan⟩ ≤ S.budget s := by
  induction d generalizing n s with
  | ret b => exact Nat.zero_le _
  | ask query k ih =>
    obtain j | f := query
    · exact ih _ drawn
    obtain _ | n := n
    · simpa [lookups] using ih 0 drawn
    have first := S.drawPlan_map n s f z ▸ Law.mem_support_map.2 ⟨plan, drawn, rfl⟩
    simp only [Law.mem_support_bind, Law.mem_support_map, Prod.mk.injEq] at first
    obtain ⟨A, possible, rest, drawn', same_run, same_asked⟩ := first
    simp only [lookups, QueryAlg.run_map, QueryAlg.asked_map, ← same_run, ← same_asked]
    exact (Nat.add_le_add_left (ih _ drawn') _).trans (S.pays s f A possible z)

/-- **The coins can be tossed in advance.** -/
theorem exists_coins_in_advance (s : State) (q : ℕ) :
    ∃ S' : Simulator (Question I) Bit I Bit, (∀ z d, ∀ coins ∈ S'.init.support, lookups S' z d coins ≤ S.budget s) ∧
      ∀ z d, d.AtMost q → S'.init.pr (verdict S' z d · = true) = S.accepts z d s := by
  refine ⟨followPlan ((S.drawPlan q s).map (⟨q, ·⟩)), fun z d coins drawn => ?_, fun z d => S.pr_verdict_drawPlan _ z⟩
  obtain ⟨plan, possible, rfl⟩ := Law.mem_support_map.1 drawn
  exact S.lookups_drawPlan_le _ z possible

end BitSimulator
end BackdooredHashes
