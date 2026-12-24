import QuantumMerkle.Security.Runs
import QuantumMerkle.Security.Repetition

/-! # Sampling the transcript first (Lemma 5.8)

By Lemma 5.2(a), the targets of each puzzle can be drawn before its table. So a run is a frame followed by planted tables. -/

noncomputable section
namespace QuantumMerkle.Setup
variable {ℓ : ℕ} (S : Setup ℓ)

/-- The run with the frame `ξ` and the tables `ω`. -/
def Frame.run {S : Setup ℓ} (ξ : S.Frame) (ω : S.Tables) : S.Run := ⟨fun i => ξ.choice i (ω i), ω, ξ.rest, ξ.tags⟩

/-- The law of the frame. -/
def frames : Law S.Frame :=
  (S.exists_reverse_sampling.choose.iid S.Index).bind fun v => (unif _).bind fun G => (unif _).map fun τ =>
    ⟨fun i => (v i).1, fun i => (v i).2, τ, G⟩

theorem runs_eq : S.runs = S.frames.bind fun ξ => ξ.tables.map ξ.run := by
  have one := congrArg (Law.map · Prod.snd) S.exists_reverse_sampling.choose_spec
  simp only [Law.bind_map, Law.map_map, law_map, law_id, ← unif_prod_unif] at one
  refine Law.ext' fun φ => ?_
  have all := congrArg (fun μ => (Law.iid μ S.Index).ex fun y =>
    (unif _).ex fun G => (unif _).ex fun τ => φ ⟨fun i => (y i).2, fun i => (y i).1, G, τ⟩) one
  simp only [Law.iid, Law.pi_bind, Law.pi_map, Law.pi_prod, ← unif_pi, Law.ex_bind, Law.ex_map] at all
  rw [Law.ex_prod'] at all
  simp only [runs, frames, Frame.tables, Frame.run, Law.ex_bind, Law.ex_map, Law.ex_comm (unif _) (Law.pi _)]
  exact all.symm

/-- The tuples that a frame chooses are solutions. -/
theorem targetsOf_solution {ξ : S.Frame} {ω : S.Tables} (frame : ξ ∈ S.frames.support) (tables : ω ∈ ξ.tables.support)
    (i : S.Index) : S.targetsOf ((ξ.run ω).solution i) = ξ.targets i := by
  simp only [frames, Law.mem_support_bind, Law.mem_support_map] at frame
  obtain ⟨v, drawn, G, -, τ, -, rfl⟩ := frame
  have mem : ((v i).1, ω i, (v i).2 (ω i)) ∈
      (S.exists_reverse_sampling.choose.bind fun v => (S.planted v.1).map fun F => (v.1, F, v.2 F)).support :=
    Law.mem_support_bind.2
      ⟨v i, Law.mem_support_pi.1 drawn i, Law.mem_support_map.2 ⟨ω i, Law.mem_support_pi.1 tables i, rfl⟩⟩
  rw [S.exists_reverse_sampling.choose_spec, mem_support_law] at mem
  obtain ⟨r, eq⟩ := mem
  obtain ⟨targets, rfl⟩ := Prod.mk.inj eq
  exact targets

theorem Frame.oracle_run {S : Setup ℓ} {ξ : S.Frame} {ω : S.Tables}
    (solves : ∀ i, S.targetsOf ((ξ.run ω).solution i) = ξ.targets i) : (ξ.run ω).oracle = ξ.oracle ω := by
  have makers (i C) : ξ.IsMakers ω i C ↔ C = (ξ.run ω).solution i := ⟨And.left, fun eq => ⟨eq, eq ▸ solves i⟩⟩
  funext K x
  cases x <;> simp only [Run.oracle, Frame.oracle, makers] <;> rfl

/-- **Lemma 5.8**, for the real execution: Bob may abort. -/
def resampling : S.protocol.Resampling S.Tables where
  Frame := S.Frame
  frames := S.frames
  hidden := Frame.tables
  oracle := Frame.oracle
  Aborts ξ ω := (ξ.run ω).BobAborts
  messages ξ := (fun i => (ξ.targets (some i), ξ.tags (some i)), some (ξ.targets none, ξ.tags none))
  messagesOnAbort ξ := (fun i => (ξ.targets (some i), ξ.tags (some i)), none)
  same_law := by
    simp only [execution_eq, runs_eq, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map]
    refine Law.bind_congr_support _ fun ξ frame => Law.bind_congr_support _ fun ω tables => ?_
    have solves := S.targetsOf_solution frame tables
    have puzzle (i) : (ξ.run ω).puzzle i = (ξ.targets i, ξ.tags i) := Prod.ext (solves i) rfl
    by_cases abort : (ξ.run ω).BobAborts <;> simp only [abort, ite_true, ite_false, puzzle, Frame.oracle_run solves]

end QuantumMerkle.Setup
