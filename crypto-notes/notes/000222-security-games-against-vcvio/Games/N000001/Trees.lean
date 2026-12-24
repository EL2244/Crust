import Shared.QueryTrees.Alg
import LowerBounds.Common.Oracle
import LowerBounds.Seeds.Statement.Stock
import LowerBounds.Votes.Statement.Certificate
import LowerBounds.Timelock.Statement.Kem
import Games.N000009.Alg
/-! The five types of query trees under the lower bounds of note 000001 are the algorithms of note 000009, hence programs without coins. -/
open Sylvanite OneRound Function
namespace Games.N000001
variable {L I O α : Type}

section
open Shared.QueryTrees
def shared : Shared.QueryTrees.Alg I O α → OneRound.Alg (fun _ : I => O) α | .ret a => .ret a | .ask i k => .ask i fun o => shared (k o)
def shared' : OneRound.Alg (fun _ : I => O) α → Shared.QueryTrees.Alg I O α | .ret a => .ret a | .ask i k => .ask i fun o => shared' (k o)

/-- `Shared.QueryTrees.Alg`: the type, the run, the count and the lazy oracle. -/
theorem shared_eq : Bijective (shared : Shared.QueryTrees.Alg I O α → _) ∧ ∀ A : Shared.QueryTrees.Alg I O α, (∀ G, A.run G = (shared A).run G) ∧
    (∀ (p : I → Bool) n, A.Bound (p ·) n ↔ (N000009.up (shared A)).AtMost p n) ∧
    ∀ [DecidableEq I] [Fintype O] [Nonempty O], (A.lazy []).map Prod.fst = rom (unif _) (dice (N000009.up (shared A))) := by
  refine ⟨bijective_iff_has_inverse.2 ⟨shared', fun A => ?_, fun A => ?_⟩, fun A => ⟨fun G => ?_, fun p n => ?_, ?_⟩⟩
  · induction A <;> simp_all [shared, shared']
  · induction A <;> simp_all [shared, shared']
  · induction A <;> simp_all [shared, Shared.QueryTrees.Alg.run, OneRound.Alg.run]
  · induction A generalizing n with
    | ret => exact .rfl
    | ask i k ih => cases h : p i <;> cases n <;> simp [Alg.Bound, shared, N000009.up, Faest.Prog.AtMost, h, ih]
  · intro _ _ _
    suffices ∀ (D : Table I O) (T : Log I fun _ => O), (∀ i, D.lookup i = T.get i) →
      (A.lazy D).map Prod.fst = ((dice (N000009.up (shared A))).run (ro (unif _)) T).map Prod.fst from this [] [] fun _ => rfl
    induction A with
    | ret => intros; simp [Alg.lazy, shared, N000009.up, dice, Comp.run, PMF.pure_map]
    | ask i k ih =>
      intro D T h
      simp only [Alg.lazy, shared, N000009.up, dice, Comp.run, ro, h, PMF.map_bind]
      cases e : T.get i with
      | some o => simpa using ih o D T h
      | none =>
        simp only [PMF.map_bind, PMF.bind_map]
        refine congrArg _ (funext fun o => ih o _ _ fun j => ?_)
        by_cases c : j = i
        · subst c; simp [Log.get]
        · rw [List.lookup_cons, beq_false_of_ne c, h]; exact (List.dlookup_cons_ne T ⟨i, o⟩ c).symm
end

section
open LowerBounds
def tagged : Oracle.Tree L I O α → Alg (fun _ : I => O) α | .ret a => .ret a | .ask _ i k => .ask i fun o => tagged (k o)

/-- `LowerBounds.Oracle.Tree`, without its tags. -/
theorem tagged_eq [Nonempty L] : Surjective (tagged : Oracle.Tree L I O α → _) ∧ ∀ (A : Oracle.Tree L I O α) G, A.run G = (tagged A).run G := by
  refine ⟨fun A => ?_, fun A G => by induction A <;> simp_all [tagged, Oracle.Tree.run, Alg.run]⟩
  induction A with
  | ret a => exact ⟨.ret a, rfl⟩
  | ask i k ih => choose f hf using ih; exact ⟨.ask (Classical.arbitrary L) i f, congrArg (Alg.ask i) (funext hf)⟩

def seeds {X : I → Type} : Seeds.Stock.Tree I X α → Alg X α | .leaf a => .ret a | .node i k => .ask i fun o => seeds (k o)
def seeds' {X : I → Type} : Alg X α → Seeds.Stock.Tree I X α | .ret a => .leaf a | .ask i k => .node i fun o => seeds' (k o)

/-- `LowerBounds.Seeds.Stock.Tree`. -/
theorem seeds_eq {X : I → Type} : Bijective (seeds : Seeds.Stock.Tree I X α → _) ∧ ∀ (A : Seeds.Stock.Tree I X α) G, A.eval G = (seeds A).run G := by
  refine ⟨bijective_iff_has_inverse.2 ⟨seeds', fun A => ?_, fun A => ?_⟩, fun A G => ?_⟩ <;>
    induction A <;> simp_all [seeds, seeds', Seeds.Stock.Tree.eval, Alg.run]

def votes : Votes.Cert.Alg I O α → Alg (fun _ : I => O) α | .ret a => .ret a | .ask i k => .ask i fun o => votes (k o)
def votes' : Alg (fun _ : I => O) α → Votes.Cert.Alg I O α | .ret a => .ret a | .ask i k => .ask i fun o => votes' (k o)

/-- `LowerBounds.Votes.Cert.Alg`. -/
theorem votes_eq : Bijective (votes : Votes.Cert.Alg I O α → _) ∧ ∀ A : Votes.Cert.Alg I O α,
    (∀ G, A.run G = (votes A).run G) ∧ ∀ n, A.Bound n ↔ (votes A).Queries n := by
  refine ⟨bijective_iff_has_inverse.2 ⟨votes', fun A => ?_, fun A => ?_⟩, fun A => ⟨fun G => ?_, fun n => ?_⟩⟩
  iterate 3 induction A <;> simp_all [votes, votes', Votes.Cert.Alg.run, Alg.run]
  induction A generalizing n <;> cases n <;> simp_all [votes, Votes.Cert.Alg.Bound, Alg.Queries]

def timelock : Timelock.Tree I O α → Alg (fun _ : I => O) α | .ret a => .ret a | .ask i k => .ask i fun o => timelock (k o)
def timelock' : Alg (fun _ : I => O) α → Timelock.Tree I O α | .ret a => .ret a | .ask i k => .ask i fun o => timelock' (k o)

/-- `LowerBounds.Timelock.Tree`. -/
theorem timelock_eq : Bijective (timelock : Timelock.Tree I O α → _) ∧ ∀ A : Timelock.Tree I O α,
    (∀ G, A.run G = (timelock A).run G) ∧ ∀ n, Timelock.Kem.AtMost A n ↔ (timelock A).Queries n := by
  refine ⟨bijective_iff_has_inverse.2 ⟨timelock', fun A => ?_, fun A => ?_⟩, fun A => ⟨fun G => ?_, fun n => ?_⟩⟩
  iterate 3 induction A <;> simp_all [timelock, timelock', Timelock.Tree.run, Alg.run]
  induction A generalizing n <;> cases n <;> simp_all [timelock, Timelock.Kem.AtMost, Alg.Queries]
end

end Games.N000001
