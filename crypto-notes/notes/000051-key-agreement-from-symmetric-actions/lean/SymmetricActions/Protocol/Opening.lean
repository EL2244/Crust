import SymmetricActions.Protocol.Parties

/-! # Whoever can read cards learns Alice's secret (Proposition 15.5, Steps 3 and 4)

Every run opens with a real request of the identity gadget. The cards of false claims show Bob's shares and Alice's answers. If
the conclusion is false, then these determine the secret. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n m : ℕ} {I X : Type} [MulAction (Perm (Fin n)) X] [Fintype I] [DecidableEq I]

/-- If no sharing of 1 vanishes at the wires `S`, then the secret is a sum of shares at these wires. -/
theorem Line.exists_reconstruction [Coded I] (L : Line n I) (S : Finset I) (h : ∀ c, L.IsSharing 1 c → ¬∀ z ∈ S, c (z, none) = 0) :
    ∃ T ⊆ S, ∀ s c, L.IsSharing s c → ∑ z ∈ T, c (z, none) = s := by
  -- Sums of shares are linear forms, and the secret vanishes wherever the forms at `S` do.
  let form (q : List (Leaf n I)) := (AddMonoidHom.mk' (fun r => total q (project L.system r)) (by simp [project_add])).toZModLinearMap 2
  have value (q r) : form q r = total q (project L.system r) := rfl
  have spanned : form L.secret ∈ Submodule.span F2 ((fun z => form [(z, none)]) '' S) := by
    rw [Set.image_eq_range]
    refine mem_span_of_iInf_ker_le_ker fun r zero => F2.ne_one_iff.1 fun one => ?_
    exact h _ (L.isSharing_iff.2 ⟨solves_project _ r, one⟩) (by simpa [value] using zero)
  obtain ⟨a, sum⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F2).1 spanned
  rw [F2.sum_smul_eq] at sum
  refine ⟨{z ∈ S | a z = 1}, Finset.filter_subset .., fun s c hc => ?_⟩
  simpa [value, (L.isSharing_iff.1 hc).1.project_eq, hc.secret] using LinearMap.congr_fun sum c

/-- Alice's answer at the wire `z` of the identity gadget. The function `see` tells which side a card of the request (`false`) or
of the reply (`true`) shows. -/
def overhear (see : Bool → Commitment n I × F2 → F2) (z : I) : F2 :=
  let share := see false (((z, none), 1, 0), 1)
  see true (((z, none), share, share), 0)

variable [Coded I]

/-- The cards of gadget 0. -/
def opening (τ : Transcript n I m X) (isReply : Bool) : Pairs n I X := if isReply then (τ 0).2 else (τ 0).1

theorem Program.run_zero (P : Program n I m) (x : X) (a : F2) (st : Strategy m) (ω : GadgetCoins n I m) :
    P.run x a st ω 0 = ((P.gadget 0).request x 1 (ω 0).1, (P.gadget 0).reply a ((P.gadget 0).request x 1 (ω 0).1) (ω 0).2) := by
  rcases st with _ | ⟨j, relays, u⟩
  · simp [run, dealt, upTo]
  · by_cases h : relays = 0 <;> simp [run, h, relayed, dealt, upTo, (Fin.succ_ne_zero j).symm]

/-- Every object of gadget 0 is a relabeling of the common input. -/
theorem Program.exists_opening_eq_smul (P : Program n I m) (x : X) (a st ω isReply k) :
    ∃ g : Perm (Fin n), (opening (P.run x a st ω) isReply k).1 = g • x := by
  obtain ⟨⟨⟨z, o⟩, γ, γ'⟩, b⟩ := k
  have object {card : Card n X} {w} (h : Alike card (x, w)) : ∃ g : Perm (Fin n), card.1 = g • x :=
    (alike_iff.1 h).imp fun _ => congrArg Prod.fst
  rw [opening, run_zero]
  cases isReply
  exacts [object ((P.gadget 0).alike_request ..), object ((alike_shuffle ..).trans ((P.gadget 0).alike_request ..))]

open Classical in
theorem Program.Opens.exists_overhear {P : Program n I m} (opens : P.Opens) (valid : P.Valid) {x : X}
    (refuted : ¬P.conclusion.TrueIn (MulAction.stabilizer (Perm (Fin n)) x)) :
    ∃ T : Finset I, ∀ a st ω, ∑ z ∈ T, overhear (fun isReply k =>
      if Alike (opening (P.run x a st ω) isReply k) (face x (P.premise.claim k.1.1) 0) then 0 else 1) z = a := by
  obtain ⟨T, sub, sum⟩ := P.premise.exists_reconstruction
    {z | ¬(P.premise.claim (z, none)).TrueIn (MulAction.stabilizer (Perm (Fin n)) x)} fun c hc zero =>
      refuted (opens.sound _ c hc fun z ne => by_contra fun no => ne (zero z (by simpa using no)))
  refine ⟨T, fun a st ω => .trans (Finset.sum_congr rfl fun z mem => ?_)
    (sum a _ (opens.target ▸ (valid.gadget 0).isSharing_chosen (valid.one 0) a (ω 0).1 (ω 0).2.1))⟩
  set τ := P.premise.claim (z, none)
  have see {card : Card n X} {b : F2} (h : Alike card (face x τ b)) : (if Alike card (face x τ 0) then 0 else 1) = b := by
    obtain rfl | rfl := F2.eq_zero_or_one b
    · exact ite_eq_left h
    · exact ite_eq_right fun h' => (Finset.mem_filter.1 (sub mem)).2 ((alike_face_iff ..).1 (h.symm.trans h'))
  set share := (P.gadget 0).shares 1 (ω 0).1 (z, none)
  have shows (γ γ' b) : Alike ((P.gadget 0).request x 1 (ω 0).1 (((z, none), γ, γ'), b))
      (face x τ (if b = 0 then 0 else share + (γ + 1))) := by
    refine ((P.gadget 0).alike_request ..).trans (alike_iff.2 ⟨1, ?_⟩)
    by_cases first : b = 0 <;> simp [opens.wire, Wire.sum, Line.painting, first, recolor_keep, face, τ, share, premise]
  have chosen : (P.gadget 0).chosen (ω 0).1 (z, none) = ((z, none), share, share) := by
    simp [Gadget.chosen, opens.wire, Wire.sum, share]
  simp only [overhear, opening, run_zero, ite_true, Bool.false_eq_true, ite_false]
  rw [(see (shows 1 0 1)).trans ((by decide : ∀ s : F2, (if (1 : F2) = 0 then 0 else s + (1 + 1)) = s) _), chosen]
  exact (see ((alike_shuffle ..).trans (shows ..))).trans
    ((by decide : ∀ s d : F2, (if d + 0 = 0 then 0 else s + (s + 1)) = d) _ _)

end SymmetricActions.Cards
