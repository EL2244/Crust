import EKEM.Costs.Test.Answers
import EKEM.Costs.Test.Marks
import EKEM.Machine.Attacker.Host

/-! # Step 6: every query costs at most `T₀` steps -/

noncomputable section
namespace EKEM
open Complexity
set_option synthInstance.maxSize 2048

variable {X α β κ : Type} [Bits α] [Bits β] {Γ : Access X} {S : Set (X → F2)} {U a b t : ℕ}

/-- Any function of 33 bits is a table. -/
theorem Computes.small [Faithful α] [Finite α] [Nonempty α] {u : X → α} (h : Computes Γ S u t)
    (mode : Γ.mode = .classical) (g : α → β) (hα : len α ≤ 33) (hβ : len β ≤ 33) :
    Computes Γ S (fun x => g (u x)) (t + 2 ^ 39) :=
  (h.straight ((Straight.free fun a => a).small g (by omega))).mono <| calc
    _ ≤ t + (0 + (2 ^ 33 * 33 + (33 + 33))) := by gcongr
    _ ≤ _ := by omega

theorem Writes.ofKeyIndex {q : X → List Bool} (h : Writes Γ S q a 0) (mode : Γ.mode = .classical) (g : ℕ → β)
    (hβ : len β ≤ 33) : Computes Γ S (fun x => g (keyIndex (q x))) (2 ^ 39) :=
  let ⟨_, hv, eq⟩ := h.take 32
  ((hv.small mode (fun v => g (number (.ofFn v))) (by simp) hβ).congr fun x => by rw [eq, keyIndex]).mono (by omega)

namespace Test
variable (i₀ : Fin U)

/-- A number as the index of a key, with `i₀` in place of one that is too large. -/
def asIndex {m : ℕ} (i₀ : Fin m) (i : ℕ) : Fin m := if h : i < m then ⟨i, h⟩ else i₀

def firstSlot : Fin maxChallenges := ⟨0, by rw [maxChallenges_def]; omega⟩

open Classical in
/-- Whether a hash query is marked can be decided in superposition too. -/
theorem computes_hashMarks {sim : X → Simulation U} {s : X → Record} {q : X → List Bool} (hq : Writes Γ S q a 0)
    (hs : Computes Γ S (fun x => state (sim x) i₀ (s x)) 0) :
    Computes Γ S (fun x => decide ((sim x).marksFor i₀ (s x) none (q x))) (45 * 9514 ^ 3) ∧
      Computes Γ S (fun x => decide ((sim x).marks (s x) none (q x))) (45 * 9514 ^ 3) :=
  computes_marks i₀ hs (.const true) (hq.slice 136 784) (fun _ => rfl) (by omega)

namespace Knows
variable {i₀} {d : X → Fixed U} {s : X → Record} {q : X → List Bool} (k : Knows Γ S d) (mode : Γ.mode = .classical)
  (hq : Writes Γ S q a 0)
include k mode hq

theorem index (i₀ : Fin U) : Computes Γ S (fun x => asIndex i₀ (keyIndex (q x))) (2 ^ 39) :=
  hq.ofKeyIndex mode _ (len_fin_le (k.few.trans (by omega)))

variable (hs : Computes Γ S (fun x => state (d x).sim i₀ (s x)) 0)
include hs

/-- The key and the number of the challenge that is asked for. -/
theorem asked : Computes Γ S
    (fun x => (asIndex i₀ (keyIndex (q x)), asIndex firstSlot (min (s x).length maxChallenges))) (2 ^ 40) :=
  ((k.index mode hq i₀).pair ((hs.free (·.1)).small mode (asIndex firstSlot ·.val) len_count
    (len_fin_le (by rw [maxChallenges_def]; omega)))).mono (by omega)

open Classical in
theorem marks (kind : Option Query) :
    Computes Γ S (fun x => decide ((d x).sim.marksFor i₀ (s x) kind (q x))) (45 * 9514 ^ 3) ∧
      Computes Γ S (fun x => decide ((d x).sim.marks (s x) kind (q x))) (45 * 9514 ^ 3) := by
  obtain _ | _ | _ := kind
  · exact computes_hashMarks i₀ hq hs
  · exact computes_marks i₀ hs (.const false) (hq.slice 136 784) (fun _ => rfl) (by omega)
  · have id : Writes Γ S (fun x => keyId (d x).sim.hash ((d x).sim.pk (asIndex i₀ (keyIndex (q x))))) 256 _ :=
      Computes.writes _ ((k.index mode hq i₀).share fun _ sub hi => ((k.weaken sub).longId mode hi).keyId.bits 256)
        fun _ => by simp [keyId, EKEM.longId]
    refine computes_marks i₀ hs (hq.ofKeyIndex mode (fun i => decide (i < U)) (by simp))
      (id.append (k.f.extract id (hq.drop 32))) (fun x => ?_) (by omega)
    by_cases lt : keyIndex (q x) < U
    · simp only [Simulation.pairOf, asIndex, lt, dite_true]
      rfl
    · simp [Simulation.pairOf, lt]

theorem next (kind : Option Query) :
    Computes Γ S (fun x => state (d x).sim i₀ ((s x).next kind (q x))) (70 * 9514 ^ 3) := by
  obtain _ | _ | _ := kind
  case none | some.decapsulate => exact hs.mono (Nat.zero_le _)
  have filled := (k.asked mode hq hs).share fun _ sub c =>
    (Computes.const true).pair <| ((c.free (·.1)).circuit
      (.decideEq (IsProj.id.hasCirc (s := 0)) ((IsProj.const i₀).hasCirc (s := 0)))).pair <|
      (((k.weaken sub).longId mode (c.free (·.1))).keyId.append
        (((k.weaken sub).message mode (c.free (·.1)) (c.free (·.2))).string straight_encodeMessage)).bits 784
  have new := (hq.ofKeyIndex mode (fun i => decide (i < U)) (by simp)).cond filled (.const blank)
  have slots := new.share fun _ sub new => Computes.vector fun j : Fin maxChallenges =>
    ((((hs.weaken sub).free (·.1)).circuit (.decideEq (IsProj.id.hasCirc (s := 0))
      ((IsProj.const j.castSucc).hasCirc (s := 0)))).cond new ((hs.weaken sub).free (·.2 j))).mono (t := 13000)
      (by grw [len_count]; add_up)
  have count := (hs.free (·.1)).small mode
    (fun c => (⟨min (c + 1) maxChallenges, by omega⟩ : Fin (maxChallenges + 1))) len_count len_count
  refine ((count.pair slots).congr fun x => Prod.ext (Fin.ext ?_) (funext fun j => ?_)).mono ?_
  · simp only [state, Record.next, List.length_append, List.length_singleton]
    omega
  · simp only [state, Record.next, decide_eq_true_eq, Fin.ext_iff (a := ⟨min _ _, _⟩), Fin.val_castSucc]
    by_cases here : (s x).length = j
    · rw [List.getElem?_append_right here.le, here, min_eq_left j.2.le, ite_eq_left rfl, Nat.sub_self]
      by_cases lt : keyIndex (q x) < U <;> simp [slot, asIndex, lt, usedPair, Fixed.sim, simulate]
    · rw [ite_eq_right (by omega)]
      congr 1
      grind
  · have := len_fin_le k.few
    add_up [maxChallenges_def]

theorem reply (kind : Option Query) (ha : a ≤ 2 ^ 30) (hb : b ≤ 2 ^ 30) :
    Computes Γ S (fun x => answerBits b ((d x).sim.world.response (s x) kind (q x))) (305 * 9514 ^ 3) := by
  have valid := hq.ofKeyIndex mode (fun i => decide (i < U)) (by simp)
  obtain _ | _ | _ := kind
  · exact ((Computes.const false).pair (k.hash S le_rfl q a ha b hb hq)).mono (by omega)
  · have room := (hs.free (·.1)).small mode (fun c => decide (c.val < maxChallenges)) len_count (by simp)
    have answer := (k.asked mode hq hs).share fun _ sub c =>
        (k.weaken sub).challenge mode (c.free (·.1)) (c.free (·.2)) hb
    refine (((valid.and room).cond answer (.const (answerBits b none))).congr fun x => ?_).mono
      (by simp only [len_prod, len_fun, len_bool, Fintype.card_fin]; omega)
    by_cases both : keyIndex (q x) < U ∧ (s x).length < maxChallenges
    · simp [World.response, Simulation.world, Record.asked, state, asIndex, both, both.2.le]
    · simp [World.response, Simulation.world, Record.asked, state, both]
  · have answer := (k.index mode hq i₀).share fun _ sub hi => (k.weaken sub).decaps mode hi ((hq.drop 32).weaken sub) hb
    refine ((valid.cond ((Computes.const false).pair answer) (.const (answerBits b none))).congr fun x => ?_).mono
      (by simp only [len_prod, len_fun, len_bool, Fintype.card_fin]; omega)
    by_cases lt : keyIndex (q x) < U <;> simp [World.response, Simulation.world, asIndex, answerBits, lt]

end Knows

variable (hash : X → Hash) (table : κ → X → ℕ → Bool) (input : κ) (arg : X → α) (d : X → Fixed U)

def host : Host X α State κ where
  hash := hash
  table := table
  input := input
  arg := arg
  state x := state (d x).sim i₀
  world x := (d x).sim.world
  marks x := (d x).sim.marks
  target x := (d x).sim.marksFor i₀

variable {hash table arg d}

theorem answers_host (short : len α ≤ 2 ^ 34)
    (knows : ∀ {Y : Type} (π : Y → X) (mode : Mode) (S : Set (Y → F2)),
      Computes ⟨mode, fun y => hash (π y), Set.range fun k y => table k (π y)⟩ S (fun y => arg (π y)) 0 →
        Knows ⟨mode, fun y => hash (π y), Set.range fun k y => table k (π y)⟩ S fun y => d (π y)) :
    (host i₀ hash table input arg d).Answers (499 * 9514 ^ 3) := by
  have given (mode a) : Computes (X := (X × Record) × (Fin a → Bool))
    ⟨mode, fun p => hash p.1.1, Set.range fun k p => table k p.1.1⟩ _
    (fun p => ((arg p.1.1, state (d p.1.1).sim i₀ p.1.2), p.2)) 0 := .stored le_rfl
  have k (mode a) := knows (fun p : (X × Record) × (Fin a → Bool) => p.1.1) mode _ ((given mode a).free (·.1.1))
  have hq (mode a) := ((given mode a).free (·.2)).ofFn
  have hs (mode a) := (given mode a).free (·.1.2)
  refine ⟨fun _ _ _ _ h => ⟨i₀, h⟩, fun _ => bit_state_nil _ i₀, fun kind a ha b hb => ?_, fun a ha b hb => ?_⟩ <;>
    rw [maxQuery_def] at ha hb
  · obtain ⟨target, marked⟩ := (k .classical a).marks rfl (hq _ a) (hs _ a) kind
    have all := ((k .classical a).reply rfl (hq _ a) (hs _ a) kind ha hb).share fun _ sub reply =>
      (target.weaken sub).pair <| ((marked.weaken sub).cond (.const true) (reply.free (·.1))).pair <|
        (((k .classical a).next rfl (hq _ a) (hs _ a) kind).weaken sub).pair (reply.free (·.2))
    refine ⟨470 * 9514 ^ 3, by grw [len_state]; omega, (all.congr fun p => ?_).mono (by rw [len_bool]; omega)⟩
    exact Prod.ext rfl (Prod.ext (Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; simp [host, answerBits])) rfl)
  · obtain ⟨target, marked⟩ := computes_hashMarks i₀ (hq .reversible a) (hs .reversible a)
    refine ⟨_, _, ?_, target, marked, (k .reversible a).hash _ le_rfl _ a ha b hb (hq _ a)⟩
    grw [len_state, short, ha, hb]
    norm_num

end Test
end EKEM
