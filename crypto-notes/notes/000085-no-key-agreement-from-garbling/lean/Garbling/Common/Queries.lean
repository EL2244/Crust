import Garbling.Definitions.Oracle
import Shared.Cryptography.Ideal.Basic

/-! # First facts about queries and the oracle -/

noncomputable section
namespace Garbling
open Cryptography Classical

variable {α : Type} {P : α → Prop} {a : α}

theorem first_eq_none : first P = none ↔ ∀ a, ¬P a := by
  unfold first; split_ifs with h <;> simpa using h

theorem of_first_eq_some (h : first P = some a) : P a := by
  unfold first at h; split_ifs at h with hP
  exact Option.some.inj h ▸ hP.choose_spec

theorem first_eq_some (h : P a) (unique : ∀ b, P b → b = a) : first P = some a := by
  cases e : first P with
  | none => exact absurd h (first_eq_none.1 e a)
  | some b => rw [unique b (of_first_eq_some e)]

theorem first_congr {P' : α → Prop} (h : ∀ a, P a ↔ P' a) : first P = first P' :=
  congrArg first (funext fun a => propext (h a))

theorem Shape.four_le_u (τ : Shape) : 4 ≤ τ.u := by
  have := τ.proper
  have := Nat.mul_pos this.2.1 this.1
  unfold Shape.u; omega

theorem Shape.size_le_u (τ : Shape) : τ.size ≤ τ.u := Nat.le_add_right _ _

theorem Query.four_le_length : ∀ q : Query, 4 ≤ q.length
  | .hash _ => le_max_left _ _
  | .garble z => by have := z.shape.four_le_u; simp only [Query.length]; omega
  | .eval e => by have := e.shape.four_le_u; simp only [Query.length]; omega

/-- A hash or a garbling. -/
def Query.IsPlain (q : Query) : Prop := ∀ e, q ≠ .eval e

@[simp] theorem Query.isPlain_hash (v : List Bool) : (Query.hash v).IsPlain := fun _ h => nomatch h
@[simp] theorem Query.isPlain_garble (z : LabeledCircuit) : (Query.garble z).IsPlain := fun _ h => nomatch h
@[simp] theorem Query.not_isPlain_eval (e : GarbledPair) : ¬(Query.eval e).IsPlain := fun h => h e rfl

variable {e : GarbledPair} {z z' : LabeledCircuit} {r r' : Answer} {F : Format} {H : Table} {q : Query}

theorem encode_injective {G G' : Word (4 * z.shape.u)} {x x' : Word z.shape.inputs}
    (h : z.encode G x = z.encode G' x') : x = x' :=
  funext fun i => Bool.injective_iff.2 (z.distinct i) (congrFun (eq_of_heq (GarbledPair.mk.inj h).2.2) i)

theorem decode_encode (z : LabeledCircuit) (G x) : z.decode (z.encode G x) = x :=
  let ⟨_, same⟩ := epsilon_spec (p := fun x' => ∃ G', z.encode G x = z.encode G' x') ⟨x, G, rfl⟩
  (encode_injective same).symm

theorem GarbledPair.Matches.shape_eq (h : e.Matches z r) : e.shape = z.shape := by
  obtain ⟨G, x, -, rfl⟩ := h; rfl

theorem GarbledPair.Matches.answer_eq (h : e.Matches z r) : r = .word e.circuit := by
  obtain ⟨G, x, rfl, rfl⟩ := h; rfl

theorem GarbledPair.Matches.length_eq (h : e.Matches z r) : (Query.eval e).length = (Query.garble z).length := by
  simp only [Query.length, h.shape_eq]

/-- A run of a circuit costs at most a quarter of the query that garbles it. This is (1) of the paper. -/
theorem Format.start_cost (F : Format) (z : LabeledCircuit) (e : GarbledPair) :
    (F.start z e).CostsAtMost Query.length z.shape.u :=
  (F.cost _ _ _).mono z.shape.size_le_u

theorem cost_le_of_mem_asked {Q R : Type} {cost : Q → ℕ} {L : ℕ} {A : QueryAlg Q R α} (h : A.CostsAtMost cost L)
    {O : Q → R} {q : Q} (mem : q ∈ A.asked O) : cost q ≤ L :=
  (List.le_sum_of_mem (List.mem_map_of_mem mem)).trans (h.sum_le O)

theorem Format.length_le_of_asked {O : Table} (h : q ∈ (F.start z e).asked O) : q.length ≤ z.shape.u :=
  cost_le_of_mem_asked (F.start_cost z e) h

theorem Format.EvaluationFree.isPlain (free : F.EvaluationFree) {O : Table}
    (h : q ∈ (F.start z e).asked O) : q.IsPlain :=
  fun e' eq => free _ _ _ O e' (eq ▸ h)

@[simp] theorem oracle_hash (v : List Bool) : oracle F H (.hash v) = H (.hash v) := by unfold oracle; rfl

@[simp] theorem oracle_garble (z : LabeledCircuit) : oracle F H (.garble z) = H (.garble z) := by unfold oracle; rfl

theorem oracle_plain (h : q.IsPlain) : oracle F H q = H q := by cases q <;> simp_all

/-- The oracle satisfies the equation of Definition 5.2: circuits are run with the oracle itself. -/
theorem oracle_eval (F : Format) (H : Table) (e : GarbledPair) :
    oracle F H (.eval e) =
      (first (e.ValidFor H)).elim (H (.eval e)) fun z => .word ((F.start z e).run (oracle F H)) := by
  rw [oracle]
  cases h : first (e.ValidFor H) with
  | none => rfl
  | some z =>
    refine congrArg Answer.word (QueryAlg.run_congr fun q hq => ite_eq_left ?_)
    have := Format.length_le_of_asked hq
    have := z.shape.four_le_u
    have valid : e.ValidFor H z := of_first_eq_some h
    rw [GarbledPair.Matches.length_eq valid]
    show _ < 4 * z.shape.u
    omega

end Garbling
