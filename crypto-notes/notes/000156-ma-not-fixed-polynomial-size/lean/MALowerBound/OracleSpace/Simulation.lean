import MALowerBound.OracleSpace

/-!
# An oracle in PSPACE adds nothing to PSPACE

This is a test of the definition of oracle machines. An ordinary machine keeps the configuration of the oracle machine,
and answers its questions itself.
-/

noncomputable section

namespace MALowerBound

open Complexity TuringMachine

variable {A : Lang}

namespace OracleMachine

variable {M : OracleMachine} {x : List Bool} {s : ℕ}

/-- Cells that no head visits stay blank. -/
theorem tape_runWith_eq_none (heads : ∀ t k, ((M.runWith A x t).head k).natAbs ≤ s) (t : ℕ) (k : Fin M.tapes) (i : ℤ)
    (far : ¬i.natAbs ≤ s) : (M.runWith A x t).tape k i = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runWith_succ, stepWith, TuringMachine.step]
    repeat' split
    exacts [ih, ih, (ite_eq_right fun at_head : i = _ => far (at_head ▸ heads t k)).trans ih]

/-- A snapshot loses nothing of a run that keeps within the space `s`. -/
theorem config_snapshot_runWith
    (within : ∀ t, (M.runWith A x t).output.length ≤ s ∧ ∀ k, ((M.runWith A x t).head k).natAbs ≤ s) (t : ℕ) :
    ((M.runWith A x t).snapshot x.length s s).config = M.runWith A x t := by
  have input := inputHead_runWith_le (M := M) (A := A) (x := x) t
  have blank := tape_runWith_eq_none (fun t => (within t).2) t
  obtain ⟨short, heads⟩ := within t
  generalize M.runWith A x t = c at input blank short heads
  obtain ⟨q, j, tape, head, out⟩ := c
  simp only [Config.snapshot, Snapshot.config, Config.mk.injEq] at input heads ⊢
  refine ⟨trivial, by omega, funext₂ fun k i => ?_, funext fun k => ?_, List.take_of_length_le short⟩
  · split
    exacts [congrArg _ (by omega), (blank k i ‹_›).symm]
  · have := heads k
    omega

/-- One step takes polynomial space. -/
theorem spaceFun_stepWith {α : Type} {e : α → Tree} {x : α → List Bool} {s : α → ℕ}
    {p : ∀ a, M.Snapshot (x a).length (s a) (s a)} (hA : A ∈ PSPACE) (hx : PTime e x) (hs : PTime e s)
    (hp : PTime e p) : SpaceFun e fun a => (M.stepWith A (x a) (p a).config).snapshot (x a).length (s a) (s a) := by
  classical
  have parts := pConfig_config (e := ext e fun _ => Bool) hp.weaken hs.weaken
  let next (q : Option (Fin M.states) × Bool) := (q.1.bind M.query).map (· q.2)
  have state : PTime (ext e fun _ => Bool) fun v => next ((p v.1).config.state, v.2) :=
    PTime.subst (f := fun _ => next) (.of_finite next) (parts.state.pair .var)
  have answered := PConfig.snapshot (e := ext e fun _ => Bool)
    (c := fun v => { (p v.1).config with state := next ((p v.1).config.state, v.2), output := [] })
    { parts with state, output := .nil } hx.length.weaken hs.weaken hs.weaken
  have both := PTime.ite (PDec.eq state .none) (ptime_snapshot_step hx hs hs hp).weaken answered
  refine SpaceFun.congr (SpaceTree.pull both.space (fun a => ⟨a, decide ((p a).config.output ∈ A)⟩)
    (PTree.self.space.node (spaceDec_mem hA (pConfig_config hp hs).output))) fun a => ?_
  unfold stepWith
  split <;> simp [next, Snapshot.step, -Option.map_bind, *]

end OracleMachine

/-- With an oracle in PSPACE, polynomial space decides just the languages of PSPACE. -/
theorem PSPACEWith_eq_PSPACE (hA : A ∈ PSPACE) : PSPACEWith A = PSPACE := by
  classical
  refine Set.Subset.antisymm ?_ (PSPACE_subset_PSPACEWith A)
  rintro L ⟨k, M, c, h⟩
  let s (x : List Bool) := c * x.length ^ k + c
  have hs : PTime enc s := ((PTime.const c).mulNat (PTime.self.length.powConst k)).addNat (.const c)
  obtain ⟨b, hb, small⟩ := M.bounded_snapshot PTime.self.length hs hs
  -- Run the machine until it first halts.
  have halts (x) : ∃ t, (M.runWith A x t).state = none := (h x).1.imp fun _ h => h.1
  have last := SpaceFun.loop (e := enc) (σ := fun x t => (M.runWith A x t).snapshot x.length (s x) (s x))
    (n := fun x => Nat.find (halts x)) (next := fun x p => (M.stepWith A x p.config).snapshot x.length (s x) (s x))
    (stop := fun _ p => p.1.1 = none) ((M.pConfig_run .self (.const 0)).snapshot PTime.self.length hs hs).space
    (M.spaceFun_stepWith hA PTime.self.weaken hs.weaken .var) (PDec.eq PTime.var.fst.fst .none).space hb
    (fun _ _ _ => small ..)
    (fun x t early => ⟨Nat.find_min (halts x) early, by
      rw [OracleMachine.config_snapshot_runWith (h x).2, OracleMachine.runWith_succ]⟩)
    fun x => Nat.find_spec (halts x)
  refine mem_PSPACE_iff.2 ((last.test (fun _ p => p.2.1 = [true]) (.eq PTime.var.snd.subtypeVal (.const _))).congr ?_)
  intro x
  obtain ⟨t, halted, verdict⟩ := (h x).1
  rw [OracleMachine.runWith_eq_of_halted halted (Nat.find_spec (halts x)),
    ← OracleMachine.config_snapshot_runWith (h x).2] at verdict
  exact Iff.trans (by simp) (Eq.congr_left verdict).symm

theorem PSPACEWith_empty : PSPACEWith ∅ = PSPACE := PSPACEWith_eq_PSPACE (mem_PSPACE_iff.2 (PDec.const False).space)

end MALowerBound
