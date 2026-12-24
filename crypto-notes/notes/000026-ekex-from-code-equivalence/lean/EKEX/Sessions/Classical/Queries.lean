import EKEX.Sessions.Classical.HashCirc
import EKEX.Sessions.KeyBits
import EKEX.Sessions.Requests

/-! # An attacker whose queries are classical

Her queries can be listed, and her output depends on the hash function only through them. So she learns nothing about a key
unless Bob's string is in the list. -/

noncomputable section
namespace EKEX
open Complexity Function
variable {In : Type} {n N : ℕ}

/-- Eve's output depends on the hash function only at her `queries`. -/
def Strategy.Lists (eve : Strategy In n) (queries : Hash → In × Keys n → Fin N → Block) : Prop :=
  ∀ H H' v, (∀ i, H' (queries H v i) = H (queries H v i)) → uncurry (eve H') v = uncurry (eve H) v

section
variable {eve : Strategy In n} {queries : Hash → In × Keys n → Fin N → Block} {asked : Finset (Fin n)}

theorem Strategy.Lists.ordinary (lists : eve.Lists queries) (nonneg : ∀ H x keys, 0 ≤ eve H x keys)
    (le_one : ∀ H x keys, eve H x keys ≤ 1) (asks : ∀ H x, Asks asked (eve H x)) : eve.Ordinary N asked := by
  refine ⟨nonneg, le_one, fun H x => (asks H x).separable, fun H x => (asks H x).ignores, fun H x keys changed δ δ0 δ1 rare => ?_⟩
  refine (changed.ex_le_add_pr (bad := fun H' => ∃ i, H' (queries H (x, keys) i) ≠ H (queries H (x, keys) i)) le_rfl
    (fun _ => abs_sub_le_of_nonneg_of_le (nonneg ..) (le_one ..) (nonneg ..) (le_one ..)) fun H' same =>
      (abs_eq_zero.2 (sub_eq_zero.2 (lists H H' (x, keys) fun i => by_contra fun ne => same ⟨i, ne⟩))).le).trans ?_
  rw [zero_add]
  refine (Law.pr_exists_le_card_mul_const _ fun i => rare _).trans ?_
  have : (0 : ℝ) ≤ N * δ := by positivity
  rw [Fintype.card_fin]
  linarith [mul_le_mul_of_nonneg_left δ1 this]

variable [Bits In] {P : Protocol} (hW : P.runs ≤ 696) (C : Setting P In n)

/-- The strings that Eve tries, if she is shown the messages `m` with the unrelated tags and key `y`. -/
def Setting.guesses (queries : Hash → In × Keys n → Fin N → Block) (y : Block) (m : P.Messages) :
    Law (List (Fin P.runs → Bool)) :=
  law fun H : Hash => List.ofFn fun i => stringIn hW (queries H (C.view H m y) i)

theorem Strategy.Lists.gain_le {q e : ℝ} (lists : eve.Lists queries) (ordinary : eve.Ordinary q asked)
    (unlikely : ∀ y, (P.onAccepted fun m x => (C.guesses hW queries y m).pr (x ∈ ·)) ≤ e) :
    (P.onAccepted fun m x => |C.gain eve m x|) ≤ e := by
  refine le_trans (P.onAccepted_mono fun m x => ?_) ((P.onAccepted_ex (unif Block) _).trans_le (Law.ex_le_const _ unlikely))
  rw [C.gain_eq, Law.ex_comm]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun y => (Law.abs_ex_le _ _).trans ?_)
  rw [Setting.guesses, pr_law]
  refine (Law.ex_le_add_pr _ le_rfl (fun H => Law.abs_ex_le_const _ fun k => ?_)
    fun H missed => Law.abs_ex_le_const _ fun k => ?_).trans_eq (zero_add _)
  · exact abs_sub_le_of_nonneg_of_le (ordinary.nonneg ..) (ordinary.le_one ..) (ordinary.nonneg ..) (ordinary.le_one ..)
  · have same (z : Block) := lists H (update H (C.target x) z) (C.view H m y) fun i =>
      update_of_ne (fun e => missed (List.mem_ofFn.2 ⟨i, by rw [e, Setting.target, stringIn_keyInput]⟩)) _ _
    rw [same, same, sub_self, abs_zero]

end

namespace ClassicalStep
variable {W : Type} [DecidableEq W]

def session : ClassicalStep n W → Option (Fin n)
  | .key j .. => some j
  | _ => none

def queryCount : ClassicalStep n W → ℕ
  | .hash .. => 1
  | _ => 0

/-- The gates that a step takes in the circuit that lists the queries. -/
def listedCost : ClassicalStep n W → ℕ
  | .gate .. => 1
  | .hash .. => 1568
  | .key .. => 3078

omit [DecidableEq W] in
theorem sums_le (steps : List (ClassicalStep n W)) :
    2 ^ 10 * (steps.map queryCount).sum ≤ (steps.map cost).sum ∧ 32 * (steps.map listedCost).sum ≤ 49 * (steps.map cost).sum := by
  induction steps with
  | nil => simp
  | cons s steps ih => cases s <;> simp only [List.map_cons, List.sum_cons, queryCount, listedCost, cost] <;> omega

theorem asks {asked : Finset (Fin n)} (H : Hash) (φ : (W → Bool) → ℝ) (steps : List (ClassicalStep n W))
    (all : ∀ s ∈ steps, ∀ j, s.session = some j → j ∈ asked) (z : W → Bool) : Asks asked fun keys => φ (run H steps keys z) := by
  induction steps generalizing z with
  | nil => exact .const (φ z)
  | cons s steps ih =>
    rw [List.forall_mem_cons] at all
    cases s with
    | gate => exact ih all.2 _
    | hash => exact ih all.2 _
    | key j source target =>
      exact Asks.request (Φ := fun a keys => φ (run H steps keys (extend target a z))) (fun _ => ih all.2 _) (all.1 j rfl) _

/-- A circuit lists her queries, and a hash function that agrees on them gives the same run. -/
theorem exists_queries [Finite W] (steps : List (ClassicalStep n W)) :
    ∃ (N s : ℕ) (queries : Hash → Keys n × (W → Bool) → Fin N → Block), HashCirc queries s ∧
      N = (steps.map queryCount).sum ∧ s = (steps.map listedCost).sum ∧
      ∀ H H' v, (∀ i, H' (queries H v i) = H (queries H v i)) → run H' steps v.1 v.2 = run H steps v.1 v.2 := by
  induction steps with
  | nil => exact ⟨0, 0, _, .gates (IsProj.const fun _ _ => false).hasCirc, by simp, by simp, fun _ _ _ _ => rfl⟩
  | cons step steps ih =>
    obtain ⟨N, s, queries, circuit, few, small, depends⟩ := ih
    have all := IsProj.id (α := Keys n × (W → Bool))
    have wire (w : W) := (IsProj.apply w).comp all.snd
    simp only [List.map_cons, List.sum_cons]
    cases step with
    | gate f a b target =>
      have more := IsProj.id (α := (Keys n × (W → Bool)) × Bool)
      have next := (HasCirc.boolOp f ((wire a).hasCirc (s := 0)) ((wire b).hasCirc (s := 0))).share
        ((more.fst.fst.prodMk (more.fst.snd.update target more.snd)).hasCirc (s := 0))
      exact ⟨N, _, _, (HashCirc.gates next).andThen circuit, by simp only [queryCount]; omega, by simp only [listedCost]; omega,
        fun H H' v same => depends H H' (_, _) same⟩
    | hash source target =>
      have input := IsProj.pi fun i => wire (source i)
      have more := IsProj.id (α := (Keys n × (W → Bool)) × Block)
      have last := IsProj.id (α := (Keys n × (W → Bool)) × (Fin N → Block))
      have next := ((HashCirc.gates (input.hasCirc (s := 0))).andThen .query).share
        (.gates ((more.fst.fst.prodMk (IsProj.extend target more.snd more.fst.snd)).hasCirc (s := 0)))
      refine ⟨N + 1, _, _, (next.andThen circuit).share (.gates (((input.comp last.fst).cons last.snd).hasCirc (s := 0))),
        by simp only [queryCount]; omega, by simp only [listedCost]; omega, fun H H' v same => ?_⟩
      have first : H' (v.2 ∘ source) = H (v.2 ∘ source) := same 0
      rw [run, run, first]
      exact depends H H' (_, _) fun i => same i.succ
    | key j source target =>
      have more := IsProj.id (α := (Keys n × (W → Bool)) × (Option (Fin 512) → Bool))
      have answer : HasCirc (fun v : Keys n × (W → Bool) => v.1.answer j (v.2 ∘ source)) 2052 :=
        (Keys.hasCirc_answer (request := fun v : Keys n × (W → Bool) => v.2 ∘ source) (held := fun v => v.1.stored j)
          (fun i => wire (source i)) fun b => (Keys.isProj_stored j b).comp all.fst).congr fun _ => Keys.answer_eq ..
      have next := (Keys.hasCirc_after j (request := fun v : Keys n × (W → Bool) => v.2 ∘ source) (wire (source 0)) all.fst).prodMk
        (answer.share ((IsProj.extend target more.snd more.fst.snd).hasCirc (s := 0)))
      exact ⟨N, _, _, (HashCirc.gates next).andThen circuit, by simp only [queryCount]; omega, by simp only [listedCost]; omega,
        fun H H' v same => depends H H' (_, _) same⟩

end ClassicalStep

/-- The queries of a classical Eve can be listed with about as many gates as she has. -/
theorem ClassicalEve.listed [Bits In] (E : ClassicalEve In n) :
    ∃ (N s : ℕ) (queries : Hash → In × Keys n → Fin N → Block) (asked : Finset (Fin n)),
      E.strategy.Lists queries ∧ E.strategy.Ordinary N asked ∧ HashCirc queries s ∧
        N = (E.steps.map ClassicalStep.queryCount).sum ∧ s = (E.steps.map ClassicalStep.listedCost).sum ∧
        2 ^ 11 * asked.card ≤ E.gates := by
  obtain ⟨N, s, queries, circuit, few, small, depends⟩ := ClassicalStep.exists_queries E.steps
  obtain ⟨asked, fewer, all⟩ := exists_asked ClassicalStep.session ClassicalStep.cost
    (fun s j h => by cases s <;> cases h; exact le_rfl) E.steps
  have both := IsProj.id (α := In × Keys n)
  have lists : E.strategy.Lists fun H v => queries H (v.2, E.start v.1) := fun H H' v same =>
    congrArg (fun z : Fin E.wires → Bool => if z E.output then (1 : ℝ) else 0) (depends H H' (_, _) same)
  refine ⟨N, _, _, asked, lists, lists.ordinary (fun _ _ _ => ?_) (fun _ _ _ => ?_)
    fun H x => ClassicalStep.asks H (fun z => if z E.output then 1 else 0) E.steps all _,
    (HashCirc.gates ((both.snd.prodMk ((Eve.isProj_start E).comp both.fst)).hasCirc (s := 0))).andThen circuit, few, by rwa [zero_add], fewer⟩ <;>
  · unfold ClassicalEve.strategy
    split_ifs <;> norm_num

end EKEX
