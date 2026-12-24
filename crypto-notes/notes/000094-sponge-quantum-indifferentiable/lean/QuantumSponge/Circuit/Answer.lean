import QuantumSponge.Circuit.Fetch
import QuantumSponge.Circuit.Slots

/-! # Step 3 acts on one record

Take out the registers of the target, or the entry at the query point. What remains is not changed by the answer, and it still
decides where the answer comes from. In all cases the answer is then a reading of one word and one slot. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset Matrix Shared.Quantum Function IdealOracle
open scoped Kronecker
variable [Family] {p : Parameters} {t : ℕ} (H : Hash Message) (z : p.Point) (y : p.State) (μ : p.Records)

/-- The memory without the record that the answer uses. -/
def remainder : p.Records :=
  (update μ.1 (target z y μ) (0, none), if p.scheme.edgeOf z y μ = none then (permutation p.State).forget z μ.2 else μ.2)

/-- The number of the inner part, or of the entry, that was taken out. -/
def takenNumber : ℕ := if p.scheme.edgeOf z y μ = none then entryNumber z μ.2 else optionCode (μ.1 (target z y μ)).2

/-- The record that was taken out. -/
def taken : p.State × Slot (p.r + p.c) := ((μ.1 (target z y μ)).1, slotOf _ (takenNumber z y μ))

/-- The possible sizes of the slot: none at the root, 2^c at another path, and N − |J| in the database. -/
def slotSize (p : Parameters) : ℕ → ℕ
  | 0 => 0
  | 1 => 2 ^ p.c
  | j + 2 => 2 ^ (p.r + p.c) - j

/-- Which of these sizes applies. -/
def slotKind : ℕ := if p.scheme.edgeOf z y μ = none then #μ.2 + 2 else if target z y μ = [] then 0 else 1

/-- The answer without the bits that come from the hash, given the remainder `μ` and the decompressed record `l`. -/
def ownAnswer (l : p.State × Slot (p.r + p.c)) : p.State :=
  if p.scheme.edgeOf z y μ = none then answerOf z μ.2 (slotNumber l.2) else
    (if target z y μ = [] then p.iv
      else Word.setPart p.r (p.scheme.value 0 (target z y μ) l.1) (bin p.c (slotNumber l.2 - 1))) + offset z y μ

/-- Step 3 on the response and the record: decompress, add the answer, compress. -/
def answerOp : Op (p.State × p.State × Slot (p.r + p.c)) :=
  readOp (openHidden (target z y μ) ⊗ₖ compressSlot (p.r + p.c) (slotSize p (slotKind z y μ)))
    fun l => p.scheme.value H (target z y μ) 0 + ownAnswer z y μ l

variable {z y μ}

theorem edgeOf_update {edge} (h : p.scheme.edgeOf z y μ = some edge) (v : p.State × Option (Word p.c)) :
    p.scheme.edgeOf z y (update μ.1 (Iteration.source (p.scheme.prim.point z) edge) v, μ.2) = some edge :=
  Iteration.route_of_eq_off_source (f := fun _ => y) (g := fun k => (μ.1 k).2) h fun _ ne => congrArg Prod.snd (update_of_ne ne _ _)

theorem edgeOf_remainder (fits : p.scheme.Fits t μ) : p.scheme.edgeOf z y (remainder z y μ) = p.scheme.edgeOf z y μ := by
  rw [remainder, target]
  cases h : p.scheme.edgeOf z y μ with
  | none => rw [Option.elim_none, ← (tree_of_fits fits).2.2.2, update_eq_self]; exact h
  | some edge => exact edgeOf_update h _

theorem target_remainder (fits : p.scheme.Fits t μ) : target z y (remainder z y μ) = target z y μ := by
  rw [target, edgeOf_remainder fits, target]

theorem takenNumber_le (fits : p.scheme.Fits t μ) : takenNumber z y μ ≤ 2 ^ (p.r + p.c) := by
  unfold takenNumber
  split_ifs
  exacts [(entryNumber_spec z fits.1).1.trans (Nat.sub_le _ _), (optionCode_le _).trans (Nat.pow_le_pow_right (by omega) (by omega))]

theorem reply_eq (edge : Path p.r × Word p.r) (s : p.State) :
    p.scheme.reply p.scheme.prim.back (p.scheme.prim.point z) edge s = s + if z.1 then addBlock 0 edge.2 else 0 := by
  obtain ⟨_ | _, x⟩ := z
  · exact (add_zero s).symm
  · exact funext fun i => congrArg (s i + ·) (zero_add _).symm

/-- The hash gives only bits of the outer part. -/
theorem stateAt_value {q : Path p.r} (ne : q ≠ []) (h : p.State) (g : Option (Word p.c)) :
    p.scheme.stateAt q (p.scheme.value H q h) (g.getD default) =
      p.scheme.value H q 0 + Word.setPart p.r (p.scheme.value 0 q h) (bin p.c (optionCode g - 1)) := by
  have inner : bin p.c (optionCode g - 1) = g.getD default := by cases g; exacts [bin_zero_word, bin_num _]
  rw [inner, Iteration.stateAt, ite_eq_right ne, ite_eq_right id, p.value_eq_add H]
  funext i
  show Word.setPart _ _ _ i = _ + Word.setPart _ _ _ i
  unfold Word.setPart
  split_ifs with inside
  · have : p.scheme.hashBit q i = none :=
      Option.bind_eq_none_iff.2 fun _ _ => ite_eq_right fun h => absurd inside.1 (not_le.2 (lt_of_lt_of_le h.1 (p.rate_mem _).2))
    simp [Scheme.value, this]
  · rfl

/-- Step 3 leaves the remainder as it is, and applies `answerOp` to the rest. -/
theorem row_respond_eq (fits : p.scheme.Fits t μ) (T : p.Records → Ket (p.State × p.State × Slot (p.r + p.c))) (a : p.State) :
    p.scheme.row (t + 1) (p.scheme.respond id H z (p.scheme.edgeOf z y μ)) (fun a' ν => T (remainder z y ν) (a', taken z y ν)) a μ =
      (T (remainder z y μ) ᵥ* answerOp H z y (remainder z y μ)) (a, taken z y μ) := by
  rw [answerOp, vecMul_readOp, through_kronecker]
  simp only [slotKind, ownAnswer, offset, target_remainder fits, edgeOf_remainder fits]
  cases route : p.scheme.edgeOf z y μ with
  | none =>
    have same {I J} (ne : p.scheme.prim.compress z I J ≠ 0) : p.scheme.prim.forget z I = p.scheme.prim.forget z J :=
      by_contra fun no => ne (compressAlong_apply_of_ne (p.scheme.prim.forget_forget z) no)
    have still (I) : p.scheme.edgeOf z y (μ.1, I) = none := route
    rw [Scheme.respond, Scheme.row_atDatabase fun _ _ hJ hI => fits.update_database ((same hI).trans (same hJ))]
    simp only [remainder, taken, takenNumber, target, route, still, Option.elim_none, ite_true, openHidden_nil, through_one, value_nil,
      zero_add]
    refine through_compress z fits.1 fun J I hJ hI => ?_
    obtain ⟨le, answer⟩ :=
      entryNumber_spec z (isDatabase_forget.1 (hJ ▸ isDatabase_forget.2 fits.1 : IsDatabase _ ((permutation p.State).forget z J)))
    rw [slotNumber_slotOf (le.trans (Nat.sub_le _ _)), hI, ← hJ, answer]
  | some edge =>
    have path : target z y μ = Iteration.source (p.scheme.prim.point z) edge := by rw [target, route]; rfl
    simp only [Scheme.respond, ↓reply_eq, ← path, reduceCtorEq, ite_false, Option.elim_some]
    by_cases root : target z y μ = []
    · rw [ite_eq_left root, Scheme.row_addConstant fits.succ]
      simp only [root, ite_true, openHidden_nil, slotSize, compressSlot, through_one, value_nil, zero_add, id]
    have still (v) : p.scheme.edgeOf z y (update μ.1 (target z y μ) v, μ.2) = some edge := path ▸ edgeOf_update route v
    have still' (v) : target z y (update μ.1 (target z y μ) v, μ.2) = target z y μ :=
      (congrArg (Option.elim · _ _) (still v)).trans path.symm
    rw [ite_eq_right root, Scheme.row_atPath (path ▸ fits.update_source route (path ▸ root)), through_kronecker, openHidden_of_ne root]
    simp only [remainder, taken, takenNumber, route, still, still', ite_eq_right root, reduceCtorEq, ite_false, update_self, update_idem]
    refine through_congr fun h _ _ _ => through_compression (Nat.le_add_left _ _) _ fun g _ => ?_
    rw [slotNumber_slotOf ((optionCode_le g).trans (Nat.pow_le_pow_right (by omega) (by omega))), stateAt_value H root, id, add_assoc]

end QuantumSponge.Circuit
