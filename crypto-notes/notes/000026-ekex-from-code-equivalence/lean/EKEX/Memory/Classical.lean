import EKEX.Definitions.Machines
import EKEX.Memory.ClassicalSteps

/-! # A circuit simulates a classical machine

Each access leaves its address, and its change to the cell, on wires of their own. To look up an address, the circuit compares it
with all earlier ones and adds up the changes of those that match. -/

noncomputable section
namespace EKEX.RAM
open Complexity Function Shared.Quantum
variable {n k s : ℕ} {α In W : Type} [Bits α] [Bits In] [Fintype W] [DecidableEq W]

/-- The memory with `change` added to the cell at `b`. -/
def changed (m : Memory k) (b : Address k) (change : Cell) : Memory k := fun a i => m a i ^^ (decide (a = b) && change i)

/-- One more entry costs two gates for each of its bits. -/
theorem lookup_changed {m : α → Memory k} {a b : α → Address k} {v : α → Cell} (h : HasCirc (fun x => m x (a x)) s) (ha : IsProj a)
    (hb : IsProj b) (hv : IsProj v) : HasCirc (fun x => changed (m x) (b x) (v x) (a x)) (s + (2 * k + 128)) := by
  have all := IsProj.id (α := α × Cell × Bool)
  have add : HasCirc (fun (x : α × Cell × Bool) i => x.2.1 i ^^ (x.2.2 && v x.1 i)) _ := .pi_const fun i =>
    .boolOp xor (((IsProj.apply i).comp all.snd.fst).hasCirc (s := 0))
      (.boolOp and (all.snd.snd.hasCirc (s := 0)) (((IsProj.apply i).comp (hv.comp all.fst)).hasCirc (s := 0)))
  exact ((h.prodMk ((ha.hasCirc (s := 0)).decideEq (hb.hasCirc (s := 0)))).share add).mono (by
    simp only [len_fun, len_bool, Fintype.card_fin]; omega)

theorem lookup_table (m : Memory k) : HasCirc m (m.used * (2 * k + 128)) := by
  suffices ∀ (S : Finset (Address k)) (m : Memory k), (∀ a ∉ S, m a = fun _ => false) → HasCirc m (S.card * (2 * k + 128)) from
    this _ m (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun m h => (IsProj.const _).hasCirc.congr fun a => h a (by simp)
  | insert b S hb ih =>
    intro m h
    have older := ih (update m b fun _ => false) fun a ha => by by_cases e : a = b <;> simp [e, h, ha]
    refine ((lookup_changed (m := fun _ => update m b fun _ => false) older .id (.const b) (.const (m b))).mono ?_).congr
      fun a => funext fun i => by by_cases e : a = b <;> simp [changed, e]
    rw [Finset.card_insert_of_notMem hb, Nat.succ_mul _ (2 * k + 128)]

/-- The gates for an operation, apart from the search through the log. -/
def plainCost : ClassicalOperation n k W → ℕ
  | .step s => s.cost
  | .access .. => k + 2 ^ 10

/-- The simulation from a log `L` with `t` entries on. -/
theorem simulate_classical (out : W) (T : ℕ) (ops : List (ClassicalOperation n k W)) :
    ∀ (t : ℕ) (L : Type) [Fintype L] (memory : (L → Bool) → Memory k),
      HasCirc (fun p : (L → Bool) × Address k => memory p.1 p.2) (t * (2 * k + 128)) →
      t + ops.countP (fun | .access .. => true | _ => false) = T →
      ∃ g, g + (k + 64) * t ^ 2 ≤ (k + 64) * T ^ 2 + (ops.map plainCost).sum ∧
        Answers g (ops.countP fun | .step (.hash ..) => true | _ => false) fun H keys (z : W ⊕ L → Bool) =>
          ClassicalOperation.run H ops keys (memory (z ∘ .inr)) (z ∘ .inl) out := by
  induction ops with
  | nil => rintro t L _ memory - rfl; exact ⟨0, by simp, .wire (Sum.inl out)⟩
  | cons op ops ih =>
    intro t L _ memory lookup count
    let := Classical.decEq L
    have own {L μ : Type} (target : μ ↪ W) (v : μ → Bool) (z : W ⊕ L → Bool) :
        extend (target.trans .inl) v z ∘ Sum.inl = extend target v (z ∘ .inl) := overwrite_trans target .inl v z
    have log {L μ : Type} (target : μ ↪ W) (v : μ → Bool) (z : W ⊕ L → Bool) : extend (target.trans .inl) v z ∘ Sum.inr = z ∘ .inr :=
      overwrite_comp_of_disjoint (target.trans .inl) v z fun _ _ => Sum.inl_ne_inr
    rw [List.map_cons, List.sum_cons]
    cases op with
    | step s =>
      obtain ⟨g, few, h⟩ := ih t L memory lookup (by simpa using count)
      refine ⟨s.cost + g, by rw [plainCost]; omega, ?_⟩
      cases s with
      | gate f a b target =>
        rw [List.countP_cons_of_neg (by simp)]
        refine (Leads.gate f (Sum.inl a) (.inl b) (.inl target) _ _ _ h).congr fun H keys z => ?_
        rw [Sum.update_inl_comp_inl, Sum.update_inl_comp_inr]; rfl
      | hash source target =>
        rw [List.countP_cons_of_pos rfl, add_comm _ 1]
        exact (h.hash (.inl ∘ source) (target.trans .inl)).congr fun H keys z => by simp only [own, log]; rfl
      | key j source target =>
        rw [List.countP_cons_of_neg (by simp), ← zero_add (List.countP _ ops)]
        exact (h.key j (.inl ∘ source) (target.trans .inl)).congr fun H keys z => by simp only [own, log]; rfl
    | access source target =>
      have : Nonempty W := ⟨out⟩
      -- The new entry holds the address, the change to the cell and the new data.
      let memory' (l : L ⊕ Fin k ⊕ Fin 64 ⊕ Fin 64 → Bool) : Memory k :=
        changed (memory fun i => l (.inl i)) (fun i => l (.inr (.inl i))) fun i => l (.inr (.inr (.inl i)))
      obtain ⟨g, few, h⟩ := ih (t + 1) _ memory'
        ((lookup_changed (lookup.comp_proj (f := fun p : (L ⊕ Fin k ⊕ Fin 64 ⊕ Fin 64 → Bool) × Address k =>
          (fun i => p.1 (.inl i), p.2)) (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop)).mono (Nat.succ_mul _ _).ge)
        (by rw [← count, List.countP_cons_of_pos rfl]; omega)
      let address (z : W ⊕ L → Bool) : Address k := fun i => z (.inl (source (.inl i)))
      let data (z : W ⊕ L → Bool) : Cell := fun i => z (.inl (source (.inr (.inr i))))
      let after (z : W ⊕ L → Bool) := (memory (z ∘ .inr)).access ((z ∘ .inl) ∘ source)
      let change (z : W ⊕ L → Bool) : Cell := fun i => z (.inl (source (.inr (.inl ())))) && (data z i ^^ memory (z ∘ .inr) (address z) i)
      have entry : HasCirc (fun z => Sum.elim (address z) (Sum.elim (change z) (after z).1)) (t * (2 * k + 128) + 512) := by
        have all := IsProj.id (α := (W ⊕ L → Bool) × Cell)
        have wires {μ : Type} [Finite μ] (w : μ → W ⊕ L) : IsProj fun (z : W ⊕ L → Bool) i => z (w i) := .pi fun _ => .apply _
        have sum : HasCirc (fun (x : (W ⊕ L → Bool) × Cell) i => data x.1 i ^^ x.2 i) _ := .pi_const fun i =>
          .boolOp xor (((IsProj.apply _).comp all.fst).hasCirc (s := 0)) (((IsProj.apply i).comp all.snd).hasCirc (s := 0))
        have choice := HasCirc.ifThenElse (u := 0) (p := fun x : (W ⊕ L → Bool) × Cell => x.1 (.inl (source (.inr (.inl ())))) = true)
          (by simpa only [Bool.decide_eq_true] using ((IsProj.apply _).comp all.fst).hasCirc)
          (sum.prodMk (all.snd.hasCirc (s := 0))) (((IsProj.const fun _ : Fin 64 => false).hasCirc (s := 0)).prodMk sum)
        have last := IsProj.id (α := (W ⊕ L → Bool) × Cell × Cell)
        refine ((((lookup.comp_proj ((wires .inr).prodMk (wires fun i => .inl (source (.inl i))))).share choice).share
          ((((wires fun i => .inl (source (.inl i))).comp last.fst).sumElim (last.snd.fst.sumElim last.snd.snd)).hasCirc
            (s := 0))).mono (by simp [len_prod, len_fun, len_bool])).congr fun z => ?_
        cases e : z (.inl (source (.inr (.inl ())))) <;> simp [after, address, data, change, Memory.access, e, comp_def]
      have next := (((Leads.circuit entry).trans (.drop (Equiv.sumAssoc W L _).symm.toEmbedding)).trans
        (.overwrite (s := 0) (f := fun z i => z (.inr (.inr (.inr (.inr i))))) (IsProj.hasCirc (by fun_prop))
          (target.trans .inl))) _ _ _ h
      rw [List.countP_cons_of_neg (by simp)]
      refine ⟨_, ?_, next.congr fun H keys z => ?_⟩
      · simp only [Fintype.card_sum, Fintype.card_fin, plainCost]; nlinarith
      · have same : changed (memory (z ∘ .inr)) (address z) (change z) = (after z).2 := by
          ext a i
          by_cases h : a = fun i => z (.inl (source (.inl i))) <;> cases e : z (.inl (source (.inr (.inl ())))) <;>
            simp [changed, after, address, data, change, Memory.access, e, h, Bool.xor_left_comm]
        simp only [own, log]
        exact congrArg (fun m => ClassicalOperation.run H ops keys m (extend target (after z).1 (z ∘ .inl)) out) same

/-- **A classical machine with `T` accesses is a circuit with about `(k + 64) T²` gates and no more queries.** -/
theorem _root_.EKEX.ClassicalMachine.exists_circuit (M : ClassicalMachine k In n) : ∃ E : ClassicalEve In n,
    E.strategy = M.strategy ∧ (E.steps.map ClassicalStep.hashes).sum = M.queries ∧
      E.gates ≤ (k + 64) * (M.table.used + M.accesses) ^ 2 + M.steps.length +
        (k + 2 ^ 11) * (M.accesses + M.queries + M.requests) := by
  have plain : (M.steps.map plainCost).sum ≤ M.steps.length + (k + 2 ^ 11) * (M.accesses + M.queries + M.requests) := by
    simp only [ClassicalMachine.accesses, ClassicalMachine.queries, ClassicalMachine.requests, Nat.mul_add]
    induction M.steps with
    | nil => simp
    | cons op ops ih =>
      rcases op with (_ | _ | _) | _ <;>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, plainCost, ClassicalStep.cost, ite_true,
          Bool.false_eq_true, ite_false, Nat.mul_add] <;> omega
  obtain ⟨g, few, N, h⟩ := simulate_classical M.output (M.table.used + M.accesses) M.steps M.table.used Unit (fun _ => M.table)
    ((lookup_table M.table).comp_proj IsProj.id.snd) (congrArg (_ + ·) (List.countP_congr fun op _ => by cases op <;> rfl))
  obtain ⟨e⟩ : Nonempty (Fin M.wires ⊕ Unit ↪ Fin (N + (M.wires + 1))) := Embedding.nonempty_of_card_le (by simp)
  obtain ⟨steps, out, cost, queries, same⟩ := h _ e (by simp)
  let E : ClassicalEve In n := ⟨_, extend e (Sum.elim M.input fun _ => none) fun _ => none, steps, out⟩
  refine ⟨E, ?_, queries.trans (List.countP_congr fun op _ => by rcases op with (_ | _ | _) | _ <;> rfl), cost.trans (by omega)⟩
  ext H x keys
  have start : (E.start x ∘ e) ∘ .inl = M.start x :=
    funext fun j => congrArg (Option.elim · false (wiresOf x))
      (e.injective.extend_apply (Sum.elim M.input fun _ => none) (fun _ => none) (.inl j))
  have := same H keys (E.start x)
  simp only [start] at this
  exact congrArg (fun b : Bool => if b then (1 : ℝ) else 0) this

end EKEX.RAM
