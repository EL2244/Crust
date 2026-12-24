import EKEX.Processor.Access
import EKEX.Processor.Quantum
import EKEX.Processor.Classical

/-! # Keeping the banks on wires

The simplest keeper has a place on its wires for every cell of every bank, and visits them all at each access. It works for all formats
and for addresses in superposition, at 2¹⁰⁰ gates a step. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {G : EKEX.GateSet} {n k L T a q g U : ℕ} {In Shown K W Slot : Type} [Bits In] [Bits Shown] [Bits K] [Fintype W] [Fintype Slot]
  [DecidableEq Slot]

/-- A classical access, if the flag is set. If it goes to a bank, the machine's own access is a read whose result it ignores. -/
theorem Decides.fetch {V : Hash → K → (W → Bool) × Store k Slot → Bool} {flag : K → Bool} {home : K → Address k → Address k ⊕ Slot}
    (h : Decides (n := n) a q g fun H _ m (x : K × (W → Bool) × (Slot → Cell)) => V H x.1 (x.2.1, Sum.elim m x.2.2))
    (sized : Sized U W K Slot) (port : Port k ↪ W) (locates : Locates U flag home) :
    Decides (n := n) (a + 1) q (g + 900 * U) fun H _ m (x : K × (W → Bool) × (Slot → Cell)) =>
      V H x.1 (if flag x.1 then accessVia port (home x.1) (x.2.1, Sum.elim m x.2.2) else (x.2.1, Sum.elim m x.2.2)) := by
  obtain ⟨own, σ, _, select, test, -, selects, cheap, right⟩ := locates
  obtain ⟨large, few, -, slots⟩ := sized
  -- First we find the two flags, and for each cell of a bank whether it is meant.
  obtain ⟨aim, aims, aimed⟩ : ∃ aim : K × (W → Bool) × (Slot → Cell) → (Bool × Bool) × (Slot → Bool), HasCirc aim (0 + U * 59 + 130 * U) ∧ ∀ x,
      aim x = ((flag x.1, flag x.1 && (home x.1 (addressOf port x.2.1)).isLeft),
        fun y => decide (flag x.1 ∧ home x.1 (addressOf port x.2.1) = .inr y)) :=
    ⟨_, Circuit.after (Circuit.pair Circuit.fst (Circuit.table (fun y x => test x (Prod.snd y)) slots fun x => (cheap x).comp_proj IsProj.id.snd)) _
      (selects.comp_proj (f := fun x : K × (W → Bool) × (Slot → Cell) => (x.1, addressOf port x.2.1)) (by unfold addressOf; fun_prop)),
      fun x => Prod.ext (right _ _).1 (funext fun y => Bool.eq_iff_iff.2 (((right _ _).2 y).trans decide_eq_true_iff.symm))⟩
  obtain ⟨fetch, fetches, fetched⟩ : ∃ fetch : (Slot → Bool) → (Slot → Cell) → Cell, HasCirc (fun y : _ × _ => fetch y.1 y.2) (64 * (U * (5 + 2) + 1)) ∧
      ∀ meant cells, fetch meant cells = fun i => decide (∃ x, meant x ∧ cells x i) :=
    ⟨fun meant cells i => decide (∃ x, meant x ∧ cells x i),
      Circuit.table _ (Fintype.card_fin 64).le fun _ => Circuit.decide (Circuit.any slots fun _ => by circuit), fun _ _ => rfl⟩
  have puts : HasCirc (fun (y : (Slot → Bool) × (W → Bool) × (Slot → Cell)) x =>
    if y.1 x && exchanges port y.2.1 then dataOf port y.2.1 else y.2.2 x) (U * 212) :=
    Circuit.table _ slots fun _ => by unfold dataOf; circuit [exchanges]
  have works := hasCirc_work port few
  have sets := hasCirc_setData port
  have registers : HasCirc (fun y : ((Bool × Bool) × (W → Bool) × Cell) × Cell =>
    if y.1.1.2 then setData port y.1.2.1 y.1.2.2 else if y.1.1.1 then (work port y.1.2.1 y.2).1 else y.1.2.1) (2 ^ 46) := by circuit
  have kind : HasCirc (fun y : (K × (W → Bool) × (Slot → Cell)) × (Bool × Bool) × (Slot → Bool) => (y, y.2.1.2 && exchanges port y.1.2.1)) 100 := by
    circuit [exchanges]
  have all := IsProj.id (α := (((K × (W → Bool) × (Slot → Cell)) × (Bool × Bool) × (Slot → Bool)) × Bool) × Cell)
  have state := all.fst.fst.fst
  have target := all.fst.fst.snd
  have after := Circuit.pair (state.fst.hasCirc (s := 0)) (Circuit.pair (Circuit.after registers _
    (Circuit.pair ((target.fst.prodMk (state.snd.fst.prodMk all.snd)).hasCirc (s := 0)) (fetches.comp_proj (target.snd.prodMk state.snd.snd))))
    (puts.comp_proj (target.snd.prodMk state.snd)))
  refine ((((Decides.circuit h after).access (port := fun y => Sum.elim (addressOf port y.1.1.2.1) (Sum.elim (fun _ => y.2) (dataOf port y.1.1.2.1)))
    (by unfold addressOf dataOf; fun_prop)).circuit (Circuit.share _ _ aims kind)).mono (by omega)).congr fun H _ m ⟨c, z, cells⟩ => congrArg _ ?_
  simp only [aimed, fetched, Memory.access, Sum.elim_inl, Sum.elim_inr]
  cases flag c
  · simp
  rcases at' : home c (addressOf port z) with b | x
  · obtain rfl := own _ _ _ at'
    cases kind : exchanges port z <;> simp [accessVia, work, at', kind, addCells.eq_unfold, -Sum.elim_update_left]
  · cases kind : exchanges port z <;> simp [accessVia, work, at', kind, -Sum.elim_update_right]
    exact congrArg _ (funext fun y => by simp [update_apply, eq_comm])

variable (n k L) in
@[reducible] def wired : Keeper n k L k (Fin n × Fin L → Bool) ((Fin n × Fin L → Bool) × (Fin n × Fin L → Cell)) where
  present present := present
  wires present store := (present, fun x => store (.inr x))
  memory _ store a := store (.inl a)
  faithful _ _ _ e := funext (Sum.rec (congrFun (Prod.ext_iff.1 e).2) (congrFun (congrArg Prod.snd (qubits_injective (Prod.ext_iff.1 e).1))))
  file d x := (d x.1 x.2).isSome
  banks d x := (d x.1 x.2).getD fun _ => false
  table m := m
  memory_start _ _ := rfl

theorem wired_holds (d : Fin n → Delivery L) : (wired n k L).Holds d := fun j i =>
  (by rintro (_ | _) <;> rfl : ∀ o : Option Cell, o = if o.isSome then some (o.getD fun _ => false) else none) (d j i)

namespace InRange
variable (range : InRange n k T) (E : Processor k In)
include range

theorem sized : Sized (unit n) (Fin E.wires) ((Fin n × Fin E.cells → Bool) × Control n k) (Fin n × Fin E.cells) := by
  have pos := range.pos
  have control := range.len_control
  have cells := Nat.mul_le_mul_left n E.room
  refine ⟨?_, (Fintype.card_fin _).trans_le E.few, len_prod.trans_le ?_, ?_⟩ <;>
    simp only [unit, len_fun, len_bool, Fintype.card_prod, Fintype.card_fin] <;> linarith

theorem locates : Locates (unit n) (fun c : (Fin n × Fin E.cells → Bool) × Control n k => c.2.1) fun c => home c.1 c.2.2.2.2 :=
  Unrolling.locates range.short range.pos range.few E.room (by fun_prop)

theorem wired_loads : (wired n k E.cells).Loads (n * 2 ^ 81) := fun _ =>
  have slots := (range.sized E).slots
  (Circuit.pair (Circuit.table (s := 2 ^ 10) (wired n k E.cells).file slots fun x => by dsimp only; circuit)
    (Circuit.table (s := 2 ^ 10) (wired n k E.cells).banks slots fun x => by dsimp only; circuit)).mono (by unfold unit; omega)

theorem wired_serves (addressing : Addressing) : (wired n k E.cells).Serves G addressing E.port (920 * unit n) := by
  rintro a q g w V ⟨r, plays, same⟩ room
  have sized := range.sized E
  have control := range.len_control
  have slots := sized.slots
  have few := E.few
  simp only [len_prod, len_fun, len_bool, Fintype.card_fin] at control
  have before : Plays G addressing a q g w layout r :=
    plays.shuffle (x := fun c (s : Frame k (Fin E.wires) (Fin n × Fin E.cells)) => (layout c s).1) (by lengths)
  have after := (Plays.fetch before sized (by omega) range.short E.port (range.locates E)).mono (w' := w + 2 ^ 43) ⟨le_rfl, le_rfl, le_rfl, by omega⟩
  have whole := after.shuffle (x := fun c s => ((wired n k E.cells).layout c s).1) (by lengths)
  refine ⟨_, whole, fun H keys c Ψ χ one => ?_⟩
  exact measureThen_beside (addressing := addressing) (same H keys c · χ one) (plays.zero H keys c) E.port c.2.1
    (accessVia E.port (home c.1 c.2.2.2.2)) (idle E.port (fun c : (Fin n × Fin E.cells → Bool) × Control n k => c.2.1) (fun c => home c.1 c.2.2.2.2) c)
    (fun s d => by simp only [idle]; split_ifs <;> simp) (fun _ _ => rfl) Ψ

theorem wired_answers : (wired n k E.cells).Answers E.port (900 * unit n) := by
  rintro a q g V ⟨r, decides, same⟩
  have before := (decides.circuit (s := 0) (F := fun x : (_ × _) × _ × _ => ((x.1.2, x.2.1), x.1.1, x.2.2)) (IsProj.hasCirc (by fun_prop))).congr
    fun H _ m x => same H x.1 (x.2.1, Sum.elim m x.2.2)
  refine ⟨_, ((Decides.fetch before (range.sized E) E.port (range.locates E)).circuit (s := 0)
    (F := fun x : (_ × _) × _ × _ => ((x.2.1, x.1.1), x.1.2, x.2.2)) (IsProj.hasCirc (by fun_prop))).mono (by omega), fun H c s => ?_⟩
  simp only [show Sum.elim (fun a => s.2 (.inl a)) (fun x => s.2 (.inr x)) = s.2 from Sum.elim_comp_inl_inr s.2]

theorem ticks_le : T * unit n ≤ (2 ^ 89 + 2 ^ 82) * T := by
  have := Nat.mul_le_mul_left T (Nat.mul_le_mul_right (2 ^ 57 + 2 ^ 50) range.few)
  unfold unit; omega

end InRange

/-- **A quantum processor is a machine** with as many accesses as it has steps, and 2¹⁰⁰ gates for each. -/
theorem unroll_quantum (range : InRange n k T) (short : len Shown ≤ 2 ^ 64) (E : QuantumProcessor G k (Shown × Option Key)) (addressing : Addressing) :
    ∃ M : QuantumMachine G k (Fin n → Shown) n, M.table = E.table ∧ M.accesses ≤ T ∧ 2 ^ 10 * M.queries ≤ T ∧ M.size ≤ 2 ^ 100 * T ∧
      ∀ H x keys deliver, Delivers T (fun j => E.format (x j, keys j true)) deliver →
        E.run addressing H deliver T 0 (ket (fun _ => false, E.table)) = M.strategy addressing H x keys := by
  obtain ⟨M, table, ⟨accesses, queries, steps, wires⟩, same⟩ := Keeper.unroll_quantum range short E _
    (range.wired_serves E.toProcessor addressing) (range.wired_loads E.toProcessor)
    (by have := (range.sized E.toProcessor).slots; unfold unit at *; lengths)
  have := And.intro range.ticks_le range.steps
  rw [mul_left_comm] at steps
  exact ⟨M, table, accesses, by omega, by rw [Machine.size]; omega, fun H x keys _ delivers => same H x keys _ delivers (wired_holds _)⟩

/-- **A classical processor is a random machine** of that kind. -/
theorem unroll_classical (range : InRange n k T) (short : len Shown ≤ 2 ^ 64) (E : ClassicalProcessor k (Shown × Option Key)) :
    ∃ μ : Law (ClassicalMachine k (Fin n → Shown) n),
      (∀ M ∈ μ.support, M.table = E.table ∧ M.accesses ≤ T ∧ 2 ^ 10 * M.queries ≤ T ∧ M.size ≤ 2 ^ 100 * T) ∧
      ∀ H x keys deliver, Delivers T (fun j => E.format (x j, keys j true)) deliver →
        E.run H deliver T 0 (fun _ => false, E.table) = μ.ex (·.strategy H x keys) := by
  obtain ⟨μ, bounded, same⟩ := Keeper.unroll_classical range short E _ (range.wired_answers E.toProcessor) (range.wired_loads E.toProcessor) le_rfl
  refine ⟨μ, fun M mem => ?_, fun H x keys _ delivers => same H x keys _ delivers (wired_holds _)⟩
  obtain ⟨table, accesses, queries, size⟩ := bounded M mem
  have := And.intro range.ticks_le range.steps
  rw [mul_left_comm] at size
  exact ⟨table, accesses, by omega, by rw [Machine.size]; omega⟩

end EKEX.Unrolling
