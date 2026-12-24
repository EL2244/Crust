import Garbling.Corollaries.Definitions
import Garbling.Corollaries.Providing

/-!
# The primitive of Definition 7.1 provides the two weaker ones

For the function alone there is nothing to do. Garg et al. have one call return the garbled circuit with all its labels.
As in Section 7.1, we serve that call by using its coins as a seed and asking for each label.
-/

noncomputable section
namespace Garbling
open Cryptography Classical Separation

variable {ℓ : Lengths}

def provides_oneWayFunction (L : Language ℓ) (blind : Bool) : (withGarbling L blind).Provides oneWayFunction where
  serve v := .query (Call.f v)
  cost := ⟨0, fun _ => QueryAlg.costsAtMost_query.2 (Nat.le_mul_of_pos_left _ Nat.one_pos)⟩
  correct _ h := h.f_length
  game g := (withGarbling L blind).size g
  size_le _ := le_rfl
  same κ := ⟨.oneWayness κ, rfl, rfl, rfl, fun _ _ _ => rfl⟩

def PlainLanguage.toLanguage (L : PlainLanguage) (ℓ : Lengths) : Language ℓ where
  circuit ι C x := (L.circuit ι C x).subst fun v => .query (.f v)
  wires_le ι C x := (L.wires_le ι C x).subst fun _ => QueryAlg.costsAtMost_query.2 le_rfl

/-- To garble, use the coins as a seed and ask for every label. -/
def PlainCall.serve : PlainCall → QueryAlg Call (List Bool) (List Bool)
  | f v => .query (.f v)
  | garble ι r C => (QueryAlg.query (.gb ι r C)).bind fun G =>
    (tuple fun j : Fin (2 * ι.inputs) => .query (.lab (List.ofFn r) (j.val / 2) (j.val % 2 == 1))).map
      fun labels => G ++ (List.ofFn labels).flatten
  | ev ι pair => .query (.ev ι pair)
  | sim ι y coins => .query (.sim ι y coins)

/-- Blocks of equal length can be found again in their concatenation. -/
theorem blocks_flatten {m k : ℕ} (block : Fin m → List Bool) (length : ∀ j, (block j).length = k) :
    (List.ofFn block).flatten.length = m * k ∧
      ∀ j : Fin m, ((List.ofFn block).flatten.drop (j * k)).take k = block j := by
  induction m with
  | zero => exact ⟨by simp, fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨total, each⟩ := ih (fun j => block j.succ) fun j => length _
    rw [List.ofFn_succ, List.flatten_cons]
    refine ⟨by rw [List.length_append, length, total, Nat.succ_mul, Nat.add_comm], Fin.cases ?_ fun j => ?_⟩
    · rw [Fin.val_zero, Nat.zero_mul, List.drop_zero, List.take_left' (length 0)]
    · rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm _ k, ← List.drop_drop, List.drop_left' (length 0), each]

theorem PlainCall.run_garble {L : Language ℓ} {P : Call → List Bool} (h : L.Implementation P) (ι : Shape) (r C) :
    ((garble ι r C).serve.run P).length = ℓ.garbled ι + 2 * ι.inputs * ℓ.label ι.κ ∧
      ∀ x, ℓ.select ι ((garble ι r C).serve.run P) x = enc P ι r C x := by
  obtain ⟨total, each⟩ := blocks_flatten (k := ℓ.label ι.κ)
    (fun j : Fin (2 * ι.inputs) => P (.lab (List.ofFn r) (j.val / 2) (j.val % 2 == 1)))
    fun j => by rw [h.lab_length, List.length_ofFn]
  simp only [serve, QueryAlg.run_bind, QueryAlg.run_query, QueryAlg.run_map, run_tuple]
  refine ⟨by rw [List.length_append, h.gb_length, total], fun x => ?_⟩
  rw [Lengths.select, List.take_left' (h.gb_length ι r C), List.drop_left' (h.gb_length ι r C), enc]
  refine congrArg (fun labels => _ ++ (List.ofFn labels).flatten) (funext fun i => ?_)
  have bit := (x i).toNat_le
  refine (each ⟨2 * i + (x i).toNat, by omega⟩).trans (congrArg₂ (fun i b => P (.lab _ i b)) ?_ ?_)
  · show (2 * i.val + (x i).toNat) / 2 = i.val
    omega
  · show ((2 * i.val + (x i).toNat) % 2 == 1) = x i
    cases x i <;> simp

theorem PlainCall.garble_cost (ι : Shape) (r C) {n : ℕ}
    (wires : n = ι.κ + ι.size + ℓ.garbled ι + 2 * ι.inputs * ℓ.label ι.κ) :
    (garble ι r C).serve.CostsAtMost (Call.wires ℓ) ((n + 2) ^ 2 * n) := by
  have := ι.proper
  have : ℓ.label ι.κ ≤ 2 * ι.inputs * ℓ.label ι.κ := Nat.le_mul_of_pos_left _ (by omega)
  refine (QueryAlg.CostsAtMost.bind (m := n) (QueryAlg.costsAtMost_query.2 ?_) fun _ =>
    (costsAtMost_tuple (n := n + 2) fun j => QueryAlg.costsAtMost_query.2 ?_).map _).mono ?_
  · simp only [Call.wires]; omega
  · have := Nat.log2_le_self (j.val / 2)
    simp only [Call.wires, List.length_ofFn]; omega
  · calc n + 2 * ι.inputs * (n + 2) ≤ n * (n * (n + 2)) + 2 * n * (n + 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring

def provides_plainGarbling (ℓ : Lengths) (L : PlainLanguage) :
    (withGarbling (L.toLanguage ℓ) false).Provides (plainGarbling ℓ L) where
  serve := PlainCall.serve
  cost := by
    refine ⟨2, fun call => ?_⟩
    cases call with
    | garble ι r C => exact PlainCall.garble_cost ι r C rfl
    | _ => exact QueryAlg.costsAtMost_query.2 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
  correct (P : Call → List Bool) (h : (L.toLanguage ℓ).Implementation P) :=
    ⟨h.f_length, fun ι r C => (PlainCall.run_garble h ι r C).1, h.ev_length, h.sim_length, fun ι r C x =>
      (congrArg (fun pair => P (.ev ι pair)) ((PlainCall.run_garble h ι r C).2 x)).trans
        ((h.correct ι r C x).trans (congrArg List.ofFn (QueryAlg.run_subst _ _)))⟩
  game g := g
  size_le
    | .oneWayness _ | .privacy _ _ _ => le_rfl
  same
    | .oneWayness κ => ⟨.oneWayness κ, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | .privacy ι C x => ⟨.privacy ι C x, rfl, rfl, rfl, fun P D h => congrArg₂ (distinguishing D)
      (law_congr fun r => ((PlainCall.run_garble h ι r C).2 x).symm)
      (congrArg (simulated ℓ P ι) (QueryAlg.run_subst _ _))⟩

end Garbling
