import SumOfPermutations.Statements
import SumOfPermutations.Programming.Steps

/-!
# A simulator program is a simulator in the usual sense

The usual simulator is a deterministic decision tree whose coins are part of its initial state. To get one from a program,
toss in advance the coins for every way in which the next `q` queries, and the answers of `F`, could go.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography

section
variable {X Y Q R α : Type}

/-- Toss all the coins of a procedure in advance. -/
def Proc.tossed [Finite Y] : Proc X Y α → Law (QueryAlg X Y α)
  | .ret a => .pure (.ret a)
  | .tick next => next.tossed
  | .ask x next => (Law.pi fun y => (next y).tossed).map (.ask x)
  | .draw μ next => μ.bind fun b => (next b).tossed

theorem Proc.ex_tossed [Finite Y] (F : X → Y) (C : ℕ) (p : Proc X Y α) (φ : α → ℕ → ℝ) (c : Cost) :
    (p.tossed.ex fun A => φ (A.run F) (c.queries + (A.asked F).length)) = (p.tally F C).mean (fun a c => φ a c.queries) c := by
  induction p generalizing c with
  | ret a => rfl
  | tick next ih => exact ih ⟨c.steps + C, c.queries⟩
  | draw μ next ih => exact μ.ex_congr fun b => ih b c
  | ask x next ih =>
    refine Eq.trans ?_ (ih (F x) ⟨c.steps, c.queries + 1⟩)
    rw [← Law.ex_pi_apply (fun y => (next y).tossed) (F x)]
    exact Law.ex_congr (Law.pi _) fun A => congrArg _ (Nat.add_right_comm _ 1 _).symm

/-- A deterministic plan for the next `q` primitive queries. -/
def Plan (X Y Q R : Type) : ℕ → Type
  | 0 => Unit
  | q + 1 => Q → QueryAlg X Y (R × Plan X Y Q R q)

/-- Follow a plan. When it has run out, give the answer `junk`. -/
def Plan.follow (junk : Q → R) : (Σ q, Plan X Y Q R q) → Q → QueryAlg X Y (R × Σ q, Plan X Y Q R q)
  | ⟨0, plan⟩, a => .ret (junk a, ⟨0, plan⟩)
  | ⟨q + 1, plan⟩, a => (plan a).bind fun r => .ret (r.1, ⟨q, r.2⟩)

/-- A simulator may query `F` to set up its state: it puts these queries off until its first answer. -/
abbrev withSetup (U : Simulator Q R X Y) (setup : Law (QueryAlg X Y U.State)) : Simulator Q R X Y :=
  ⟨QueryAlg X Y U.State, setup, fun pending a => pending.bind fun s => (U.step s a).bind fun r => .ret (r.1, .ret r.2)⟩

theorem run_withSetup (U : Simulator Q R X Y) (setup) (F : X → Y) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α) (A : QueryAlg X Y U.State) :
    (withSetup U setup).run F D A = U.run F D (A.run F) ∧
      (withSetup U setup).queries F D A ≤ (A.asked F).length + U.queries F D (A.run F) := by
  induction D generalizing A with
  | ret b => exact ⟨rfl, Nat.zero_le _⟩
  | ask query next ih =>
    obtain x | a := query
    · exact ih _ A
    have result : ((withSetup U setup).step A a).run F =
        (((U.step (A.run F) a).run F).1, .ret ((U.step (A.run F) a).run F).2) := by simp
    have asked : ((withSetup U setup).step A a).asked F = A.asked F ++ (U.step (A.run F) a).asked F := by simp
    rw [Simulator.run, Simulator.queries, result, asked, List.length_append, add_assoc]
    exact (ih _ _).imp id fun le => Nat.add_le_add_left (Nat.add_le_add_left (le.trans_eq (Nat.zero_add _)) _) _

end

namespace SimulatorProgram
variable {X Y Q R : Shape} (S : SimulatorProgram X Y Q R) {G K : Type} [AddGroup G] [Fintype G] [Finite (Y.Value G K)]
  [Finite (Q.Value G K)]

/-- The random plan of the program, from the memory `m`. -/
def plan : ∀ q, S.memory.Value G K → Law (Plan (X.Value G K) (Y.Value G K) (Q.Value G K) (R.Value G K) q)
  | 0, _ => .pure ()
  | q + 1, m => Law.pi fun a => (S.answer.toProc G K (m, a) >>= fun r => .sample ((plan q r.2).map (r.1, ·))).tossed

/-- Following the plan gives the same output and the same number of queries as running the program. -/
theorem ex_plan (init junk) (F : X.Value G K → Y.Value G K) (φ : Bool → ℕ → ℝ) {D} {q : ℕ} (hD : D.AtMost q)
    (m : S.memory.Value G K) (c : Cost) :
    let usual : Simulator (Q.Value G K) (R.Value G K) (X.Value G K) (Y.Value G K) := ⟨_, init, Plan.follow junk⟩
    ((S.plan q m).ex fun plan => φ (usual.run F D ⟨q, plan⟩) (c.queries + usual.queries F D ⟨q, plan⟩)) =
      (S.interact G K F D m).mean (fun b c => φ b c.queries) c := by
  intro usual
  induction D generalizing q m c with
  | ret b => exact (S.plan q m).ex_const (φ b c.queries)
  | ask query next ih =>
    obtain _ | q := q
    · exact hD.elim
    obtain x | a := query
    · exact ih _ ((hD _).mono q.le_succ) m c
    let rest (r : R.Value G K × Plan _ _ _ _ q) (asked : ℕ) : ℝ :=
      φ (usual.run F (next (.inr r.1)) ⟨q, r.2⟩) (asked + usual.queries F (next (.inr r.1)) ⟨q, r.2⟩)
    let answer (a : Q.Value G K) := S.answer.toProc G K (m, a) >>= fun r => .sample ((S.plan q r.2).map (r.1, ·))
    calc _ = (Law.pi fun a => (answer a).tossed).ex fun plan => rest ((plan a).run F) (c.queries + ((plan a).asked F).length) :=
          Law.ex_congr _ fun plan => by simp [rest, usual, Simulator.run, Simulator.queries, Plan.follow, add_assoc]
      _ = ((answer a).tally F S.answer.size).mean (fun r c => rest r c.queries) ⟨c.steps + S.answer.size, c.queries⟩ :=
          (Law.ex_pi_apply (fun a => (answer a).tossed) a fun A => rest (A.run F) (c.queries + (A.asked F).length)).trans
            ((answer a).ex_tossed F S.answer.size rest ⟨c.steps + S.answer.size, c.queries⟩)
      _ = (S.answer.run G K F (m, a)).mean (fun r c => (S.plan q r.2).ex fun plan => rest (r.1, plan) c.queries) c := by
          rw [S.answer.mean_run_queries F _ fun r asked => (S.plan q r.2).ex fun plan => rest (r.1, plan) asked,
            Proc.mean_tally_bind]
          rfl
      _ = _ := ((S.answer.run G K F (m, a)).run c).ex_congr fun out => ih (.inr out.1.1) (hD _) out.1.2 out.2

end SimulatorProgram

theorem programs_are_simulators : ProgramsAreSimulators := by
  intro X Y Q R S G K _ _ _ _ _ _ C q n c ε fast secure
  have junk (a : Q.Value G K) : R.Value G K :=
    ((S.start.toProc G K () >>= fun m => S.answer.toProc G K (m, a)).run fun _ => Classical.arbitrary _).nonempty.some.1
  let usual : Simulator (Q.Value G K) (R.Value G K) (X.Value G K) (Y.Value G K) := ⟨_, .pure ⟨0, ()⟩, Plan.follow junk⟩
  let setup : Proc _ _ usual.State := S.start.toProc G K () >>= fun m => .sample ((S.plan q m).map (⟨q, ·⟩))
  refine ⟨withSetup usual setup.tossed, fun D hD => ?_⟩
  have same (F) : (setup.tossed.map fun A => (usual.run F D (A.run F), 0 + (A.asked F).length + usual.queries F D (A.run F))) =
      (S.play G K F D).map fun out => (out.1, out.2.queries) := Law.ext' fun φ => by
    let rest (s : usual.State) (asked : ℕ) : ℝ := φ (usual.run F D s, asked + usual.queries F D s)
    calc _ = (setup.tally F S.start.size).mean (fun s c => rest s c.queries) ⟨0 + S.start.size, 0⟩ :=
          Proc.ex_tossed F _ _ rest ⟨_, 0⟩
      _ = (S.start.run G K F ()).mean (fun m c => (S.plan q m).ex fun plan => rest ⟨q, plan⟩ c.queries) ⟨0, 0⟩ := by
          rw [S.start.mean_run_queries F _ fun m asked => (S.plan q m).ex fun plan => rest ⟨q, plan⟩ asked,
            Proc.mean_tally_bind]
          rfl
      _ = _ := ((S.start.run G K F ()).run _).ex_congr fun out =>
          S.ex_plan _ junk F (fun b asked => φ (b, asked)) hD out.1 out.2
  constructor
  · intro F _ A mem
    obtain ⟨out, mem, e⟩ := Law.mem_support_map.1 (same F ▸ Law.mem_support_map.2 ⟨A, mem, rfl⟩)
    have count := (Prod.mk.inj e).2
    rw [Nat.zero_add] at count
    exact (run_withSetup usual _ F D A).2.trans (count ▸ Nat.le_floor (fast F D q hD out mem).1)
  · refine le_trans (le_of_eq (congrArg (|_ - ·|) (Law.ex_congr _ fun F => ?_))) (secure D hD)
    exact (setup.tossed.pr_congr fun A => by rw [(run_withSetup usual _ F D A).1]).trans (congrArg (·.pr (·.1 = true)) (same F))

end SumOfPermutations
