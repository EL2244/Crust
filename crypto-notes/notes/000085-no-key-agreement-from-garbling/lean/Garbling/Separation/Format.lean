import Garbling.Separation.Collisions
import Garbling.Separation.Implementation

/-!
# The circuit format, and correctness

The oracle reads a description as a circuit of the given language, and serves its gates by the five algorithms. So a
circuit that the oracle runs sees the very implementation of which the oracle is a part.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Function

variable (L : Language lengths)

/-- The circuit format that belongs to the language `L`. -/
def format : Format where
  circuit τ code x := if tag code then .ret (untag code) else (partialInv wrap τ).elim (.ret default) fun ι =>
    ((L.circuit ι (untag code) (resize x)).subst algorithm).map resize
  cost τ code x := by
    split_ifs
    · trivial
    cases h : partialInv wrap τ with
    | none => trivial
    | some ι =>
      obtain rfl := (wrap_injective.isPartialInv ι τ).1 h
      exact ((costsAtMost_subst (L.wires_le _ _ _) fun c _ => algorithm_cost c).map _).mono (size_le_wrap ι)

/-- The paper's `P_H`. -/
abbrev ofTable (H : Table) : Call → List Bool := implementation (oracle (format L) H)

variable {L}

theorem run_format (O : Table) (ι : Shape) (C : Word ι.size) (x : Word ι.inputs) :
    ((format L).circuit (wrap ι) (tagged false C) x).run O = (L.circuit ι C x).run (implementation O) := by
  have lt : ι.size < (wrap ι).size := by have := size_le_wrap ι; have := ι.proper; omega
  simp only [format]
  rw [tag_tagged lt, ite_eq_right Bool.false_ne_true, partialInv_left wrap_injective, Option.elim_some, untag_tagged lt]
  simp only [QueryAlg.run_map, QueryAlg.run_subst, resize_self]
  rfl

theorem run_format_constant (O : Table) (ι : Shape) (y : Word ι.outputs) (x : Word ι.inputs) :
    ((format L).circuit (wrap ι) (tagged true y) x).run O = y := by
  have lt : ι.outputs < (wrap ι).size := by have := size_le_wrap ι; have := ι.proper; omega
  simp only [format]
  rw [tag_tagged lt, ite_eq_left rfl]
  exact untag_tagged lt _ _

theorem format_evaluationFree (free : L.EvaluationFree) : (format L).EvaluationFree := by
  intro τ code x O e
  simp only [format]
  split_ifs
  · simp
  cases partialInv wrap τ with
  | none => simp
  | some ι =>
    simp only [Option.elim_some, QueryAlg.asked_map, QueryAlg.asked_subst, List.mem_flatMap]
    rintro ⟨c, hc, h⟩
    obtain ⟨ι', pair, rfl⟩ := eq_ev_of_asked h
    exact free _ _ _ _ _ _ hc

/-- The oracle evaluates an honest garbling correctly, if it is valid for no other circuit. -/
theorem oracle_encode (F : Format) {H : Table} {z : LabeledCircuit} {G x} (h : H (.garble z) = .word G)
    (unique : ∀ z', (z.encode G x).ValidFor H z' → z' = z) :
    oracle F H (.eval (z.encode G x)) = .word ((F.circuit z.shape z.code x).run (oracle F H)) := by
  rw [oracle_eval, first_eq_some (P := (z.encode G x).ValidFor H) (a := z) ⟨G, x, h, rfl⟩ unique,
    Option.elim_some, Format.start, decode_encode]

/-- A collision-free table gives an implementation. -/
theorem implementation_ofTable {mode : Mode} {H : Table} (possible : ∀ q, H q ∈ (entry mode q).support)
    (free : CollisionFree 0 H) : L.Implementation (ofTable L H) where
  f_length v := by rw [ofTable, implementation_f, List.length_ofFn]
  lab_length r i b := by rw [ofTable, implementation_lab rfl, List.length_ofFn]; rfl
  gb_length ι r C := by simp only [implementation, algorithm, QueryAlg.run_map, List.length_ofFn]; rfl
  ev_length ι pair := List.length_ofFn
  sim_length ι y coins := by simp only [implementation, algorithm, QueryAlg.run_map, length_flat]; rfl
  correct ι r C x := by
    rw [enc_implementation]
    generalize seedLabels _ ι r = p
    let z := labeled ι (tagged false C) (fun _ => false) p
    obtain ⟨G, hG⟩ : ∃ G : Word (4 * (wrap ι).u), Answer.word G = H (.garble z) := by
      have := possible (.garble z)
      cases mode <;> exact mem_support_law.1 this
    have pair : toPair (challenge (oracle (format L) H) ι (tagged false C) x p) = z.encode G x := by
      have : toWord (4 * (wrap ι).u) (oracle (format L) H (.garble z)) = G := by rw [oracle_garble, ← hG, toWord_word]
      rw [← this]; rfl
    show List.ofFn (toWord _ (oracle _ H (.eval (toPair (parse (flat _)))))) = _
    rw [parse_flat, pair, oracle_encode _ hG.symm fun z' h => free.unique (large_zero _) h ⟨G, x, hG.symm, rfl⟩]
    exact congrArg List.ofFn ((toWord_word _).trans (run_format _ ι C x))

end Garbling.Separation
