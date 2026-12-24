import EKEX.Sessions.Quantum.Deferred
import EKEX.Sessions.KeyBits
import EKEX.Sessions.Requests

/-! # A quantum Eve as a plain circuit

The qubits that she never touches are dropped. The keys are kept in further qubits, and a request measures its two wires,
adds the answer, and erases the session's keys. -/

noncomputable section
namespace EKEX
open Complexity Function Matrix Shared.Quantum Watching

/-- Eve is a circuit with `q` queries that measures only at the end, on qubits that are wired from her input and the keys.
Running it there and back, with every query watched, takes at most `size` gates and qubits. -/
structure Strategy.Circuit {In : Type} [Bits In] {n : ℕ} (G : EKEX.GateSet) (eve : Strategy In n) (q size : ℕ) : Type 1 where
  Qubit : Type
  [finite : Fintype Qubit]
  [decEq : DecidableEq Qubit]
  start : In × Keys n → Qubit → Bool
  wired : IsProj start
  op : Hash → (Block → ℝ) → Op (Qubit → Bool)
  (gates ancillas : ℕ)
  program : Watching.Program G ancillas op q gates
  room : 1713 ≤ ancillas
  small : 2 * (16659 * q + gates + Fintype.card Qubit) + ancillas ≤ size
  out : Qubit
  accepts : ∀ H v, uncurry (eve H) v = outcomeProb (op H 1 *ᵥ ket (start v)) fun z => z out

attribute [instance] Strategy.Circuit.finite Strategy.Circuit.decEq

namespace QuantumStep
variable {G : EKEX.GateSet} {n : ℕ} {W W' : Type}

def session : QuantumStep G n W → Option (Fin n)
  | .key j _ => some j
  | _ => none

def queries : QuantumStep G n W → ℕ
  | .hash _ => 1
  | _ => 0

/-- The gates and fresh qubits that a step takes in one direction of the watched circuit. -/
def watchedCost : QuantumStep G n W → ℕ
  | .gate _ => 1
  | .hash _ => 16659
  | .key _ _ => 28219

theorem sums_le (steps : List (QuantumStep G n W)) :
    2 ^ 10 * (steps.map queries).sum ≤ (steps.map cost).sum ∧ 2 * (steps.map watchedCost).sum ≤ 33 * (steps.map cost).sum := by
  induction steps with
  | nil => simp
  | cons s steps ih => cases s <;> simp only [List.map_cons, List.sum_cons, queries, watchedCost, cost] <;> omega

def touched : QuantumStep G n W → Finset W
  | .gate g => Finset.univ.map g.wires
  | .hash w => Finset.univ.map w
  | .key _ w => Finset.univ.map w

def relabel (e : W ↪ W') : QuantumStep G n W → QuantumStep G n W'
  | .gate g => .gate (g.relabel e)
  | .hash w => .hash (w.trans e)
  | .key j w => .key j (w.trans e)

theorem exists_touched [DecidableEq W] (out : W) (steps : List (QuantumStep G n W)) :
    ∃ S : Finset W, out ∈ S ∧ S.card ≤ 3 * (steps.map cost).sum + 1 ∧ ∀ s ∈ steps, s.touched ⊆ S := by
  induction steps with
  | nil => exact ⟨{out}, by simp⟩
  | cons s steps ih =>
    obtain ⟨S, mem, few, all⟩ := ih
    have own : s.touched.card ≤ 3 * s.cost := by
      cases s with
      | gate g => simpa [touched, cost] using (G.small g.mem).1
      | hash w => rw [touched, Finset.card_map, Finset.card_univ]; simp [cost]
      | key j w => rw [touched, Finset.card_map, Finset.card_univ]; simp [cost]
    have := Finset.card_union_le s.touched S
    exact ⟨s.touched ∪ S, Finset.mem_union_right _ mem, by rw [List.map_cons, List.sum_cons]; omega,
      List.forall_mem_cons.2 ⟨Finset.subset_union_left, fun s' h => (all s' h).trans Finset.subset_union_right⟩⟩

theorem exists_restriction {S : Finset W} (steps : List (QuantumStep G n W)) (all : ∀ s ∈ steps, s.touched ⊆ S) :
    ∃ steps' : List (QuantumStep G n S), steps'.map (relabel (Embedding.subtype _)) = steps := by
  induction steps with
  | nil => exact ⟨[], rfl⟩
  | cons s steps ih =>
    rw [List.forall_mem_cons] at all
    obtain ⟨steps', same⟩ := ih all.2
    let within {K : Type} [Fintype K] (w : K ↪ W) (h : Finset.univ.map w ⊆ S) : K ↪ S :=
      w.codRestrict S fun k => h (Finset.mem_map_of_mem w (Finset.mem_univ k))
    cases s with
    | gate g => exact ⟨.gate ⟨g.gate, g.mem, within g.wires all.1⟩ :: steps', congrArg₂ List.cons rfl same⟩
    | hash w => exact ⟨.hash (within w all.1) :: steps', congrArg₂ List.cons rfl same⟩
    | key j w => exact ⟨.key j (within w all.1) :: steps', congrArg₂ List.cons rfl same⟩

variable [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

theorem run_relabel (e : W ↪ W') (b : W' → Bool) (H : Hash) (out : W) (steps : List (QuantumStep G n W)) (keys : Keys n)
    (ψ : Ket (W → Bool)) : run H (e out) (steps.map (relabel e)) keys (embedKet e b ψ) = run H out steps keys ψ := by
  induction steps generalizing keys ψ with
  | nil => exact outcomeProb_embedKet e b ψ fun z => z out
  | cons s steps ih =>
    cases s with
    | gate g => rw [List.map_cons, relabel, run, run, PlacedGate.op_relabel, onWires_mulVec_embedKet, ih]
    | hash w => rw [List.map_cons, relabel, run, run, ← onWires_onWires, onWires_mulVec_embedKet, ih]
    | key j w =>
      rw [List.map_cons, relabel, run, run]
      refine Finset.sum_congr rfl fun request _ => ?_
      rw [← ih, ← onWires_mulVec_embedKet, ← onWires_mulVec_embedKet, onWires_onWires, proj, proj, onWires_diagonal]
      rfl

/-- What is left of `ψ` when the wires `w` are found to hold `request` and get the answer `a`. -/
def respond {A B : Type} [Fintype A] (w : A ⊕ B ↪ W) (request : A → Bool) (a : B → Bool) (ψ : Ket (W → Bool)) : Ket (W → Bool) :=
  fun z => ψ (addAnswer w a z) * ket (queryInput w z) request

theorem run_key (H : Hash) (out : W) (j : Fin n) (w : Fin 2 ⊕ Option (Fin 512) ↪ W) (steps : List (QuantumStep G n W))
    (keys : Keys n) (ψ : Ket (W → Bool)) : run H out (.key j w :: steps) keys ψ =
      ∑ request, run H out steps (keys.after j request) (respond w request (keys.answer j request) ψ) := by
  rw [run]
  refine Finset.sum_congr rfl fun request _ => congrArg (run H out steps _) (funext fun z => ?_)
  have same (y : W → Bool) : (∀ i, y (w (.inl i)) = request i) ↔ queryInput w y = request := funext_iff.symm
  rw [← dampedQuery_one, dampedQuery_mulVec, proj_mulVec, respond]
  simp only [same, queryInput_addAnswer]
  by_cases h : queryInput w z = request
  · simp [h]
  · simp [h, ket_of_ne (Ne.symm h)]

theorem asks {asked : Finset (Fin n)} (H : Hash) (out : W) (steps : List (QuantumStep G n W))
    (all : ∀ s ∈ steps, ∀ j, s.session = some j → j ∈ asked) (ψ : Ket (W → Bool)) :
    Asks asked fun keys => run H out steps keys ψ := by
  induction steps generalizing ψ with
  | nil => exact .const (outcomeProb ψ fun z => z out)
  | cons s steps ih =>
    rw [List.forall_mem_cons] at all
    cases s with
    | gate => exact ih all.2 _
    | hash => exact ih all.2 _
    | key j w =>
      simp only [run_key]
      exact .sum _ fun request => Asks.request (Φ := fun a keys => run H out steps keys (respond w request a ψ))
        (fun _ => ih all.2 _) (all.1 j rfl) _

section Request
variable (j : Fin n) (w : Fin 2 ⊕ Option (Fin 512) ↪ W)

/-- Eve's state `ψ`, beside the qubits that hold the keys. -/
def withKeys (keys : Keys n) (ψ : Ket (W → Bool)) : Ket (W ⊕ Fin n × Keys.Bit → Bool) :=
  sideBySide ψ (ket fun r => keys.stored r.1 r.2)

/-- A request measures its two wires and the keys of its session. -/
def measured : Fin 2 ⊕ Keys.Bit → W ⊕ Fin n × Keys.Bit := Sum.map (fun i => w (.inl i)) (j, ·)

/-- Then it adds the answer to Eve's wires, and the keys to themselves. -/
def added (v : Fin 2 ⊕ Keys.Bit → Bool) : W ⊕ Fin n × Keys.Bit → Bool :=
  Sum.elim (overwrite w (Sum.elim (fun _ => false) fun i => v (.inl 0) && v (.inr (v (.inl 1), i))) fun _ => false)
    fun r => if r.1 = j then v (.inl 0) && v (.inr r.2) else false

omit [DecidableEq W] in
theorem hasCirc_added : HasCirc (added j w) 3078 := by
  have read (k : Fin 2 ⊕ Keys.Bit) := IsProj.apply (δ := fun _ => Bool) k
  have answer := Keys.hasCirc_answer (request := fun (v : Fin 2 ⊕ Keys.Bit → Bool) i => v (.inl i)) (held := fun v b => v (.inr b))
    (fun i => read (.inl i)) fun b => read (.inr b)
  have erase := HasCirc.pi_const (f := fun (v : Fin 2 ⊕ Keys.Bit → Bool) (b : Keys.Bit) => v (.inl 0) && v (.inr b)) fun b =>
    HasCirc.boolOp and ((read (.inl 0)).hasCirc (s := 0)) ((read (.inr b)).hasCirc (s := 0))
  have all := IsProj.id (α := (Option (Fin 512) → Bool) × (Keys.Bit → Bool))
  have place := IsProj.sumElim
    (IsProj.extend w (IsProj.sumElim (.const fun _ : Fin 2 => false) all.fst) (.const fun _ : W => false))
    (IsProj.pi fun r : Fin n × Keys.Bit => IsProj.ite (r.1 = j) ((IsProj.apply r.2).comp all.snd) (.const false))
  exact (place.comp_circ (answer.prodMk erase)).mono (by simp)

theorem request_eq (keys : Keys n) (ψ : Ket (W → Bool)) (request : Fin 2 → Bool) (held : Keys.Bit → Bool) :
    (fun b : W ⊕ Fin n × Keys.Bit → Bool => withKeys keys ψ (fun r => xor (b r) (added j w (Sum.elim request held) r)) *
      ket (fun k => xor (b (measured j w k)) (added j w (Sum.elim request held) (measured j w k))) (Sum.elim request held)) =
    if held = keys.stored j then withKeys (keys.after j request) (respond w request (keys.answer j request) ψ) else 0 := by
  have seen (y : W ⊕ Fin n × Keys.Bit → Bool) : withKeys keys ψ y * ket (fun k => y (measured j w k)) (Sum.elim request held) =
      if held = keys.stored j then ψ (y ∘ Sum.inl) * ket (queryInput w (y ∘ Sum.inl)) request *
        ket (fun r : Fin n × Keys.Bit => keys.stored r.1 r.2) (y ∘ Sum.inr) else 0 := by
    rw [withKeys, sideBySide]
    by_cases e : y ∘ Sum.inr = fun r => keys.stored r.1 r.2
    · have split : (Sum.elim request held = fun k => y (measured j w k)) ↔
          request = queryInput w (y ∘ Sum.inl) ∧ held = keys.stored j := by
        simp only [funext_iff, Sum.forall]
        exact and_congr Iff.rfl (forall_congr' fun b => Eq.congr_right (congrFun e (j, b)))
      simp only [ket_apply, split, e, ite_true]
      by_cases h : held = keys.stored j <;> simp only [h, and_true, and_false, ite_true, ite_false, mul_one, mul_zero]
    · simp only [ket_of_ne e, mul_zero, zero_mul, ite_self]
  funext b
  refine (seen _).trans ?_
  split_ifs with h
  · subst h
    have wires : (fun r => xor (b r) (added j w (Sum.elim request (keys.stored j)) r)) ∘ Sum.inl =
        addAnswer w (keys.answer j request) (b ∘ Sum.inl) := by rw [Keys.answer_eq]; rfl
    rw [wires, queryInput_addAnswer]
    refine congrArg (respond w request (keys.answer j request) ψ (b ∘ Sum.inl) * ·) ?_
    have cancel : ∀ x y z : Bool, xor x y = z ↔ x = xor z y := by decide
    simp only [ket_apply, Keys.stored_after]
    exact if_congr (funext_iff.trans ((forall_congr' fun _ => cancel _ _ _).trans funext_iff.symm)) rfl rfl
  · rfl

end Request

theorem realizes (out : W) (steps : List (QuantumStep G n W)) :
    ∃ p q s, Realizes G 3078 p q s ∧ q = (steps.map queries).sum ∧ 16659 * q + s ≤ (steps.map watchedCost).sum ∧
      ∀ H keys ψ, run H out steps keys ψ = p H (withKeys keys ψ) := by
  induction steps with
  | nil =>
    refine ⟨_, _, _, Realizes.read (B := W ⊕ Fin n × Keys.Bit) (Sum.inl out), by simp, by simp, fun _ keys ψ => ?_⟩
    rw [run, withKeys]
    exact (outcomeProb_sideBySide_left ψ (isState_ket fun r : Fin n × Keys.Bit => keys.stored r.1 r.2) fun z => z out).symm
  | cons step steps ih =>
    obtain ⟨p, q, s, h, few, small, same⟩ := ih
    simp only [List.map_cons, List.sum_cons]
    cases step with
    | gate g =>
      refine ⟨_, _, _, h.after (.gates ((Implementable.gate g.mem g.wires).onWires Embedding.inl)),
        by simp only [queries]; omega, by simp only [watchedCost]; omega, fun H keys ψ => (same H keys _).trans ?_⟩
      exact congrArg (p H) (onWires_inl_sideBySide ..).symm
    | hash w =>
      refine ⟨_, _, _, h.after ((Watching.Program.query w).embed Embedding.inl),
        by simp only [queries]; omega, by simp only [watchedCost]; omega, fun H keys ψ => (same H keys _).trans ?_⟩
      simp only [dampedQuery_one, withKeys, onWires_inl_sideBySide]
    | key j w =>
      obtain ⟨changed, size, mem⟩ : ∃ changed : Finset (W ⊕ Fin n × Keys.Bit), changed.card ≤ 1539 ∧
          ∀ k : Option (Fin 512) ⊕ Keys.Bit, Sum.map (fun i => w (.inr i)) (j, ·) k ∈ changed :=
        ⟨Finset.univ.image (Sum.map (fun i => w (.inr i)) (j, ·)),
          Finset.card_image_le.trans (by rw [Finset.card_univ]; simp), fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      have only (v) : ∀ r ∉ changed, added j w v r = false := by
        rintro (r | r) hr
        · rw [added, Sum.elim_inl]
          by_cases used : r ∈ Set.range w
          · obtain ⟨i | i, rfl⟩ := used
            exacts [overwrite_apply w _ _ (.inl i), (hr (mem (.inl i))).elim]
          · exact overwrite_of_notMem w _ _ used
        · exact ite_eq_right fun e => hr (by subst e; exact mem (.inr r.2))
      refine ⟨_, _, _, h.feedback (measured j w) (hasCirc_added j w) le_rfl changed only, by simp only [queries]; omega,
        by simp only [watchedCost, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]; omega,
        fun H keys ψ => ?_⟩
      rw [run_key, sum_sumElim]
      refine Finset.sum_congr rfl fun request _ => ?_
      rw [Fintype.sum_eq_single (keys.stored j) fun held ne => by rw [request_eq, ite_eq_right ne, h.at_zero],
        request_eq, ite_eq_left rfl, same]

end QuantumStep

namespace QuantumEve
variable {G : EKEX.GateSet} {In : Type} [Bits In] {n : ℕ} (E : QuantumEve G In n)

def queries : ℕ := (E.steps.map QuantumStep.queries).sum

/-- The size of the circuit that runs her there and back, with every query watched. -/
def watchedSize : ℕ := 2 * (E.steps.map QuantumStep.watchedCost).sum + 2 * min E.wires (3 * E.gates + 1) + 2052 * n + 3078

theorem queries_le : 2 ^ 10 * E.queries ≤ E.gates := (QuantumStep.sums_le E.steps).1

theorem watchedSize_le (hn : n ≤ 2 ^ 32) : E.watchedSize ≤ 39 * E.gates + 2 ^ 44 := by
  have := (QuantumStep.sums_le E.steps).2
  unfold watchedSize gates
  omega

theorem asks : ∃ asked : Finset (Fin n), 2 ^ 11 * asked.card ≤ E.gates ∧ ∀ H x, Asks asked (E.strategy H x) := by
  obtain ⟨asked, few, all⟩ := exists_asked QuantumStep.session QuantumStep.cost
    (fun s j h => by cases s <;> cases h; exact le_rfl) E.steps
  exact ⟨asked, few, fun H x => QuantumStep.asks H E.output E.steps all _⟩

theorem compiled : Nonempty (E.strategy.Circuit G E.queries E.watchedSize) := by
  obtain ⟨S, output, narrow, inside⟩ := QuantumStep.exists_touched E.output E.steps
  obtain ⟨steps, restricted⟩ := QuantumStep.exists_restriction E.steps inside
  obtain ⟨p, q, s, ⟨R, _, _, e, U, g, out, program, size, accepts⟩, few, small, same⟩ :=
    QuantumStep.realizes (⟨E.output, output⟩ : S) steps
  have same_queries : steps.map QuantumStep.queries = E.steps.map QuantumStep.queries := by
    rw [← restricted, List.map_map]
    exact List.map_congr_left fun s _ => by cases s <;> rfl
  have same_cost : steps.map QuantumStep.watchedCost = E.steps.map QuantumStep.watchedCost := by
    rw [← restricted, List.map_map]
    exact List.map_congr_left fun s _ => by cases s <;> rfl
  rw [same_queries] at few
  rw [same_cost] at small
  subst few
  have both := IsProj.id (α := In × Keys n)
  refine ⟨⟨R, _, IsProj.extend e (IsProj.sumElim (IsProj.pi fun w : S => (IsProj.apply w.1).comp ((Eve.isProj_start E).comp both.fst))
    (IsProj.pi fun r : Fin n × Keys.Bit => (Keys.isProj_stored r.1 r.2).comp both.snd)) (.const fun _ => false),
    U, g, _, program, by norm_num, ?_, out, fun H v => ?_⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe] at size
    have := S.card_le_univ.trans_eq (Fintype.card_fin _)
    unfold watchedSize queries gates
    omega
  · have dropped := QuantumStep.run_relabel (Embedding.subtype (· ∈ S)) (E.start v.1) H ⟨E.output, output⟩ steps v.2
      (ket (E.start v.1 ∘ Embedding.subtype (· ∈ S)))
    rw [restricted, embedKet_ket, overwrite_self, same, accepts, QuantumStep.withKeys, sideBySide_ket, embedKet_ket] at dropped
    exact dropped

end QuantumEve
end EKEX
