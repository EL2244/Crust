import Shared.Complexity.Machines.Basic
import Shared.Complexity.PolyTime.Calculus.Types

/-! The calculus simulates a Turing machine: `t` steps take time polynomial in `t` and in the input. -/

noncomputable section

namespace Complexity.TuringMachine

universe u

variable {α : Type u} {e : α → Tree} {M : TuringMachine}

/-- All parts of the configuration are computed in polynomial time. -/
structure PConfig (e : α → Tree) (c : α → M.Config) : Prop where
  state : PTime e fun a => (c a).state
  inputHead : PTime e fun a => (c a).inputHead
  tape : ∀ k, PTime (ext e fun _ => ℤ) fun p => (c p.1).tape k p.2
  head : ∀ k, PTime e fun a => (c a).head k
  output : PTime e fun a => (c a).output

/-- The action in any state. A halted machine rewrites what it sees. -/
def totalAction (M : TuringMachine) (v : Option (Fin M.states) × Option Bool × (Fin M.tapes → Option Bool)) :
    Action M.states M.tapes :=
  v.1.elim ⟨none, .stay, v.2.2, fun _ => .stay, none⟩ fun q => M.action q v.2.1 v.2.2

/-- The state and the cells under the heads. -/
def Config.view (c : M.Config) (x : List Bool) : Option (Fin M.states) × Option Bool × (Fin M.tapes → Option Bool) :=
  (c.state, inputCell x c.inputHead, fun k => c.tape k (c.head k))

theorem step_eq {c : M.Config} {x : List Bool} (h : c.inputHead ≤ x.length + 1) : M.step x c =
    { state := (M.totalAction (c.view x)).next
      inputHead := min (c.inputHead + (M.totalAction (c.view x)).inputMove.offset).toNat (x.length + 1)
      tape := fun k i => if i = c.head k then (M.totalAction (c.view x)).write k else c.tape k i
      head := fun k => c.head k + ((M.totalAction (c.view x)).move k).offset
      output := c.output ++ (M.totalAction (c.view x)).print.toList } := by
  obtain ⟨_ | q, i, tape, head, o⟩ := c
  · simp only [step, totalAction, Config.view, Option.elim_none, Move.offset, Config.mk.injEq]
    dsimp only at h
    exact ⟨trivial, by omega, by funext k i; split <;> simp [*], by simp, by simp⟩
  · rfl

theorem PConfig.step {c : α → M.Config} {x : α → List Bool} (h : PConfig e c) (hx : PTime e x)
    (le : ∀ a, (c a).inputHead ≤ (x a).length + 1) : PConfig e fun a => M.step (x a) (c a) := by
  have cell : PTime e fun a => inputCell (x a) (c a).inputHead :=
    (PTime.ite (.eq h.inputHead (.const 0)) (.const none) (hx.getElem? (h.inputHead.subNat (.const 1)))).congr fun a => by
      cases (c a).inputHead <;> simp [inputCell]
  have view : PTime e fun a => (c a).view (x a) :=
    h.state.pair (cell.pair (.pi_const fun k => (h.tape k).subst (f := fun a => (c a).tape k) (h.head k)))
  have part {Y : Type} [Coded Y] (g : Action M.states M.tapes → Y) : PTime e fun a => g (M.totalAction ((c a).view (x a))) :=
    .app (fun _ v => g (M.totalAction v)) _ (.const _) view
  simp only [step_eq (le _)]
  exact ⟨part (·.next), (h.inputHead.natCastInt.addInt (part (·.inputMove.offset))).toNat.minNat hx.length.succ,
    fun k => .ite (.eq .var (h.head k).weaken) (part (·.write k)).weaken (h.tape k),
    fun k => (h.head k).addInt (part fun a => (a.move k).offset), h.output.append (part (·.print.toList))⟩

/-- A configuration without its output, for an input of length `n` and heads within `s` cells of the origin. -/
abbrev Window (M : TuringMachine) (n s : ℕ) : Type :=
  Option (Fin M.states) × Fin (n + 2) × (Fin M.tapes → Fin (2 * s + 1) → Option Bool) × (Fin M.tapes → Fin (2 * s + 1))

/-- The same with an output of at most `o` bits. -/
abbrev Snapshot (M : TuringMachine) (n s o : ℕ) : Type := M.Window n s × {l : List Bool // l.length ≤ o}

def Config.snapshot (c : M.Config) (n s o : ℕ) : M.Snapshot n s o :=
  ((c.state, ⟨min c.inputHead (n + 1), by omega⟩, fun k i => c.tape k ((i.val : ℤ) - s),
    fun k => ⟨min (c.head k + s).toNat (2 * s), by omega⟩), ⟨c.output.take o, List.length_take_le ..⟩)

def Snapshot.config {n s o : ℕ} (p : M.Snapshot n s o) : M.Config where
  state := p.1.1
  inputHead := p.1.2.1
  tape k i := if i.natAbs ≤ s then p.1.2.2.1 k ⟨min (i + s).toNat (2 * s), by omega⟩ else none
  head k := ((p.1.2.2.2 k).val : ℤ) - s
  output := p.2.1

/-- A snapshot loses nothing of a run that has kept within its bounds. -/
theorem config_snapshot_run {x : List Bool} {s o t : ℕ} (space : ∀ u ≤ t, ∀ k, ((M.run x u).head k).natAbs ≤ s)
    (short : (M.run x t).output.length ≤ o) : ((M.run x t).snapshot x.length s o).config = M.run x t := by
  have le := M.inputHead_le x t
  have heads := space t le_rfl
  have blank (k) (i : ℤ) (h : ¬i.natAbs ≤ s) : (M.run x t).tape k i = none :=
    tape_eq_none fun u hu e => h (e ▸ space u hu.le k)
  generalize M.run x t = c at *
  obtain ⟨q, j, tape, head, out⟩ := c
  simp only [Config.snapshot, Snapshot.config, Config.mk.injEq] at *
  refine ⟨trivial, by omega, ?_, ?_, List.take_of_length_le short⟩
  · funext k i
    split
    · exact congrArg _ (by omega)
    · exact (blank k i ‹_›).symm
  · funext k
    have := heads k
    omega

variable {n s o : α → ℕ}

theorem PConfig.snapshot {c : α → M.Config} (h : PConfig e c) (hn : PTime e n) (hs : PTime e s) (ho : PTime e o) :
    PTime e fun a => (c a).snapshot (n a) (s a) (o a) :=
  have place : PTime (ext e fun a => Fin (2 * s a + 1)) fun p => (p.2.val : ℤ) - (s p.1 : ℤ) := by ptime
  (h.state.pair ((h.inputHead.minNat hn.succ).finMk.pair
    (.pair (.pi_const fun k => .lam (.fin ((PTime.const 2).mulNat hs).succ)
        ((h.tape k).substAlong (f := fun a => (c a).tape k) Sigma.fst ptree_ext place))
      (.pi_const fun k => (((h.head k).addInt hs.natCastInt).toNat.minNat ((PTime.const 2).mulNat hs)).finMk)))).pair
    (show PTime e fun a => ((c a).snapshot (n a) (s a) (o a)).2 from PTime.take ho h.output)

theorem pConfig_config {p : ∀ a, M.Snapshot (n a) (s a) (o a)} (hp : PTime e p) (hs : PTime e s) :
    PConfig e fun a => (p a).config := by
  refine ⟨hp.fst.fst, hp.fst.snd.fst, fun k => ?_, fun k => ?_, hp.snd⟩ <;> dsimp only [Snapshot.config] <;> ptime

theorem bounded_snapshot (M : TuringMachine) (hn : PTime e n) (hs : PTime e s) (ho : PTime e o) :
    Bounded e fun a => M.Snapshot (n a) (s a) (o a) :=
  .prod (by ptime) (.list (.const Bool) ho.pbound)

/-- One step, on snapshots. -/
def Snapshot.step {s o : ℕ} (x : List Bool) (p : M.Snapshot x.length s o) : M.Snapshot x.length s o :=
  (M.step x p.config).snapshot x.length s o

theorem ptime_snapshot_step {x : α → List Bool} {p : ∀ a, M.Snapshot (x a).length (s a) (o a)} (hx : PTime e x)
    (hs : PTime e s) (ho : PTime e o) (hp : PTime e p) : PTime e fun a => (p a).step (x a) :=
  ((pConfig_config hp hs).step hx fun a => Nat.le_of_lt_succ (p a).1.2.1.2).snapshot hx.length hs ho

variable {x : α → List Bool} {t : α → ℕ}

theorem pConfig_run (M : TuringMachine) (hx : PTime e x) (ht : PTime e t) : PConfig e fun a => M.run (x a) (t a) := by
  have exact (a) (i) (hi : i ≤ t a) : ((M.run (x a) i).snapshot (x a).length (t a) (t a)).config = M.run (x a) i :=
    config_snapshot_run (fun u hu k => (M.natAbs_head_le _ u k).trans (hu.trans hi)) ((M.length_output_le _ i).trans hi)
  have := PTime.recurrence (σ := fun a i => (M.run (x a) i).snapshot (x a).length (t a) (t a))
    (f := fun a _ p => p.step (x a)) (M.bounded_snapshot hx.length ht ht)
    (fun a i hi => by rw [Snapshot.step, exact a i hi.le]; rfl) ht
    (PConfig.snapshot ⟨.const _, .const _, fun _ => .const _, fun _ => .const _, .const _⟩ hx.length ht ht)
    (ptime_snapshot_step hx.weaken.weaken ht.weaken.weaken ht.weaken.weaken .var)
  simpa only [exact _ _ le_rfl] using pConfig_config this ht

/-- **Running a machine for a computed number of steps** (written in unary) takes polynomial time. -/
@[ptime] theorem ptime_result (M : TuringMachine) (hx : PTime e x) (ht : PTime e t) :
    PTime e fun a => M.result (x a) (t a) :=
  have h := M.pConfig_run hx ht
  .ite (.eq h.state .none) h.output.some .none

@[ptime] theorem pdec_outputs (M : TuringMachine) {y : α → List Bool} (hx : PTime e x) (hy : PTime e y) (ht : PTime e t) :
    PDec e fun a => M.Outputs (x a) (y a) (t a) :=
  (PDec.eq (M.ptime_result hx ht) hy.some).congr fun _ => result_eq_some.symm

/-- The output of a machine that halts within a polynomial number of steps. -/
theorem ptime_of_outputs {y : α → List Bool} (hx : PTime e x) (ht : PBound e t) (h : ∀ a, M.Outputs (x a) (y a) (t a)) :
    PTime e y :=
  let ⟨_, hT, le⟩ := ht.exists_ptime
  .of_some ((M.ptime_result hx hT).congr fun a => (result_eq_some.2 ((h a).mono (le a))).symm)

end Complexity.TuringMachine
