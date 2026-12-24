import KeysThatCompose.Formulas.Lines
import KeysThatCompose.Formulas.Wiring

/-!
# A step is a few rounds, or none

A step from the line `A` to the line `B` begins with Bob's moves. If the step takes no round, then all its gates only
copy a literal, and Bob does that himself. Otherwise there is a round with a gate for each literal of `B`. If some
gate's rule takes longer, the later rounds finish it, while all other shares are only kept.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations Formula

variable {G X : Type} [Group G] {places : Finset Position} (r : ℕ) (A B : Formula G)

/-! ## The gates of a step -/

/-- The gate that serves a share of the new line. -/
def servedBy (v : Share places) : Option (Gate G) := v.bind fun π => if π.1 ∈ B.leaves then wiring r A B π.1 else none

/-- Gates are named after the shares that they serve. Any other share names a gate that is never used. -/
def gateOf (v : Share places) : Gate G := (servedBy r A B v).getD ⟨lit blank, lit blank, [], [], none⟩

open Classical in
variable (places) in
/-- If a gate serves several shares, they all use the copy that is named after the first. -/
def nameOf (g : Gate G) : Share places := ((allOf (Share places)).find? fun v => servedBy r A B v = some g).getD none

variable {r A B} in
theorem servedBy_nameOf {v : Share places} {g : Gate G} (h : servedBy r A B v = some g) :
    servedBy r A B (nameOf places r A B g) = some g := by
  rw [nameOf]
  generalize found : List.find? _ _ = first
  cases first
  · simpa [h] using List.find?_eq_none.1 found v (mem_allOf v)
  · simpa using List.find?_some found

/-! ## What the parties do -/

variable [DecidableEq G] [Finite G] [MulAction G X]

section
variable (places) (known : Finset (Literal G)) (H : ℕ → Subgroup G) (x : X) (r : ℕ) (A B : Formula G)

def gadgetOf (v : Share places) : Gadget known G X :=
  chooseGadget known H x (gateOf r A B v).premise (gateOf r A B v).conclusion

/-- The line after Bob's moves. -/
def moved : Line (Share places) (Keys known G) :=
  ⟨fun v => if v.isSome then (moveAt known H x r A B (v.elim [] fun σ => σ.1)).result else meaning H blank,
    A.scheme places⟩

/-- The line after `k + 1` rounds. -/
def between (k : ℕ) : Line (Share places) (Keys known G) where
  label v := if (servedBy r A B v).isSome then (gadgetOf places known H x r A B v).label (B.labelOf v) k
    else meaning H (B.labelOf v)
  scheme := B.scheme places

def makeMoves (held : Holding (Share places) (Points known X)) : Holding (Share places) (Points known X) :=
  fun v => v.elim (held v) fun σ => (moveAt known H x r A B σ.1).run (held v)

/-- Bob does the work of the gates himself. -/
def rearrange (held : Holding (Share places) (Points known X)) : Holding (Share places) (Points known X) :=
  fun v j => (servedBy r A B v).elim ((meaning (S := known) H (B.labelOf v)).side j • point x) fun g =>
    held (among places g.right) j

/-- The round of the gates. The summary of a gate is the share by which it scales its result. -/
def firstRound : Round (Share places) (Share places) F2 (Keys known G) (Points known X) (Option known) where
  inference w := (gadgetOf places known H x r A B w).first
  left w := (servedBy r A B w).bind fun g => among places g.left
  right w := (servedBy r A B w).bind fun g => among places g.right
  weight w v := (gateOf r A B w).scale.elim 0 fun σ => if v = among places σ then 1 else 0
  test w share := if (gateOf r A B w).scale.isSome then share else 1
  source v := (servedBy r A B v).map fun g =>
    (nameOf places r A B g, (gadgetOf places known H x r A B v).slot (B.labelOf v))

/-- The round that follows `k + 1` others. -/
def laterRound (k : ℕ) : Round (Share places) (Share places) F2 (Keys known G) (Points known X) (Option known) where
  inference v := if (servedBy r A B v).isSome then (gadgetOf places known H x r A B v).next (B.labelOf v) k
    else .keep (point x) (meaning H (B.labelOf v))
  left v := v
  right v := v
  weight _ _ := 0
  test _ _ := 1
  source v := some (v, none)

/-- All that Bob does at the beginning of the step. -/
def beginStep (held : Holding (Share places) (Points known X)) : Holding (Share places) (Points known X) :=
  if r = 0 then rearrange places known H x r A B (makeMoves places known H x r A B held)
  else makeMoves places known H x r A B held

/-- The line that he holds after `k` rounds of the step. -/
def during (k : ℕ) : Line (Share places) (Keys known G) :=
  if r ≤ k then B.line places H
  else if k = 0 then moved places known H x r A B else between places known H x r A B (k - 1)

end

/-! ## Why it works -/

variable {known : Finset (Literal G)} {H : ℕ → Subgroup G} (x : X) {r A B}

theorem Covers.label_moved (old : Covers places known A) (σ : Position) :
    (moved places known H x r A B).label (among places σ) = (moveAt known H x r A B σ).result := by
  by_cases mem : σ ∈ places
  · rw [among_of_mem mem]
    rfl
  have outside : ¬IsPremise r A B σ := fun premise => mem <| by
    have reaches : Reaches (IsPlace r A B) σ := premise.1 ▸ reaches_firstStop _ σ
    obtain rfl | ⟨π, b, rfl⟩ := σ.eq_nil_or_concat
    · exact old.root
    · simpa using (old.inner (π := π) (fun literal => reaches π.length (by simp) (by simp [IsPlace, literal])) b).2
  rw [moveAt, ite_eq_right outside, ← old.labelOf, among, dite_eq_right mem]
  rfl

variable (step : Step H r A B) (covers : Covers places known B)
include step covers

theorem Step.serves {v : Share places} {g : Gate G} (h : servedBy r A B v = some g) :
    g.Valid known H x r (fun σ => (moveAt known H x r A B σ).result) A ∧ B.labelOf v ∈ g.conclusion.literals := by
  obtain ⟨c, -, shares⟩ := A.exists_shares_one
  obtain ⟨π, rfl, served⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨leaf, eq⟩ := Option.ite_none_right_eq_some.1 served
  exact (step.wired x covers.literals shares B [] rfl reaches_nil).serves leaf eq

include x in
/-- However each gate divides its value among its conclusions, the new line gets a sharing of the same bit. -/
theorem Step.exists_sharing {s : F2} {c : Share places → F2} (mem : (s, c) ∈ A.scheme places)
    (t : Gate G → Literal G → F2) (divides : ∀ (v : Share places) g, servedBy r A B v = some g →
      (g.conclusion.literals.map (t g)).sum = g.value fun π => c (among places π)) :
    ∃ c', (s, c') ∈ B.scheme places ∧ ∀ v,
      (servedBy r A B v).elim ((B.labelOf v).2.1 = (B.labelOf v).2.2 ∨ c' v = 0) fun g => c' v = t g (B.labelOf v) := by
  obtain ⟨c', root, shares, outputs⟩ := CanShare.exists_shares <|
    (step.wired x covers.literals mem.2 B [] rfl reaches_nil).canShare t fun o leaf g eq =>
      divides (some ⟨o, covers.positions o leaf o (List.prefix_refl o)⟩) g ((ite_eq_left leaf).trans eq)
  refine ⟨_, (show c' [] = s from root.trans mem.1) ▸ covers.mem_scheme shares, ?_⟩
  rintro (_ | ⟨π, _⟩)
  · exact .inr rfl
  by_cases leaf : π ∈ B.leaves
  · simpa [servedBy, leaf, Formula.labelOf, -label] using outputs π leaf
  · simp [servedBy, leaf, Formula.labelOf, label_eq_blank leaf, blank, -label]

theorem Step.yields_moved :
    (A.line places H).Yields (moved places known H x r A B) (point x) (makeMoves places known H x r A B) := by
  refine ⟨?_, fun ⟨c, mem, held⟩ => ⟨c, mem, ?_⟩⟩ <;> rintro (_ | σ)
  exacts [isMask_meaning H _, (step.valid_moveAt x covers.literals σ).mask, held none,
    (step.valid_moveAt x covers.literals σ).held (held (some σ))]

/-- **A step of no rounds is non-interactive.** -/
theorem Step.heldBy_rearrange (old : Covers places known A) (free : r = 0) {held s}
    (h : (moved places known H x r A B).HeldBy (point x) held s) :
    (B.line (S := known) places H).HeldBy (point x) (rearrange places known H x r A B held) s := by
  obtain ⟨c, mem, holds⟩ := h
  obtain ⟨c', mem', outputs⟩ := step.exists_sharing x covers mem (fun g _ => c (among places g.right))
    fun v g served => by
      have valid := (step.serves x covers served).1
      obtain ⟨C, one, -⟩ := valid.gadget.idle free
      simp [one, valid.idle free]
  refine ⟨c', mem', fun v => ?_⟩
  have output := outputs v
  unfold rearrange
  rcases served : servedBy r A B v with _ | g <;> simp only [served, Option.elim_none, Option.elim_some] at output ⊢
  · have zero := (isMask_meaning (S := known) H (B.labelOf v)).heldBy_sides (point (S := known) x)
    rcases output with same | eq
    exacts [(trivial_meaning H same).heldBy zero _, eq ▸ zero]
  · obtain ⟨valid, served⟩ := step.serves x covers served
    obtain ⟨C, one, label⟩ := valid.gadget.idle free
    rw [one, List.mem_singleton] at served
    simpa only [old.label_moved, label, ← served, ← output, line] using holds (among places g.right)

/-- **The gates of a step make a round.** -/
theorem Step.valid_firstRound (old : Covers places known A) : (firstRound places known H x r A B).Valid (point x)
    (moved places known H x r A B) (between places known H x r A B 0) where
  infers w := by
    rcases served : servedBy r A B w with _ | g
    · obtain ⟨R, valid, -⟩ := (Gadget.valid_keep (S := known) (H := H) (x := x) (C := blank) (r := 1)).infers
      refine ⟨R, by simpa [firstRound, gadgetOf, gateOf, chooseGadget, moved, served] using valid, fun v τ source => ?_⟩
      obtain ⟨g, other, ⟨⟩⟩ := Option.map_eq_some_iff.1 source
      cases served.symm.trans (servedBy_nameOf other)
    · obtain ⟨R, valid, label⟩ := (step.serves x covers served).1.gadget.infers
      refine ⟨R, by simpa [firstRound, gadgetOf, gateOf, old.label_moved, served] using valid, fun v τ source => ?_⟩
      obtain ⟨g, other, ⟨⟩⟩ := Option.map_eq_some_iff.1 source
      cases served.symm.trans (servedBy_nameOf other)
      simpa [firstRound, between, gadgetOf, gateOf, served, other] using label _ (step.serves x covers other).2
  agree w both _ _ mem := by
    rcases served : servedBy r A B w with _ | g <;> simp only [firstRound, gadgetOf, gateOf, served] at both ⊢
    exacts [rfl, (step.serves x covers served).1.agree ((either_chooseGadget ..).symm.trans both) _ mem.2]
  sound c mem t ht := by
    obtain ⟨c', mem', outputs⟩ := step.exists_sharing x covers mem
      (fun g C => t (nameOf places r A B g) ((chooseGadget known H x g.premise g.conclusion).slot C))
      fun v g served => by
        have value := ht (nameOf places r A B g)
        rw [← (step.serves x covers served).1.gadget.divides]
        rcases scale : g.scale with _ | σ <;>
          simpa [firstRound, Round.value, Round.control, Round.summary, Gate.value, gadgetOf, gateOf, scale,
            servedBy_nameOf served, either_chooseGadget, -Fintype.sum_option] using value
    refine ⟨c', mem', fun v => ?_⟩
    have output := outputs v
    rcases served : servedBy r A B v with _ | g <;>
      simp only [firstRound, between, gadgetOf, gateOf, served] at output ⊢
    exacts [Or.imp_left (trivial_meaning H) output, .inr output]

theorem Step.valid_laterRound (k : ℕ) : (laterRound places known H x r A B k).Valid (point x)
    (between places known H x r A B k) (between places known H x r A B (k + 1)) := by
  have carries (v : Share places) : Carries (point x) ((laterRound places known H x r A B k).inference v)
      ((between places known H x r A B k).label v) ((between places known H x r A B (k + 1)).label v) := by
    rcases served : servedBy r A B v with _ | g <;> simp only [laterRound, between, gadgetOf, gateOf, served]
    exacts [Gadget.carries_keep H x _, (step.serves x covers served).1.gadget.next _ (step.serves x covers served).2 k]
  refine ⟨fun w => ?_, fun _ _ _ _ _ => rfl, fun c mem t ht => ⟨c, mem, fun v => .inr ?_⟩⟩
  · obtain ⟨R, valid, label⟩ := (carries w).infers
    refine ⟨R, valid, ?_⟩
    rintro _ _ ⟨⟩
    exact ⟨(carries w).slots ▸ Finset.mem_singleton_self _, label⟩
  · have value := ht v
    rw [(carries v).slots, Round.value, Round.control, (carries v).either] at value
    simpa [laterRound] using value.symm

theorem Step.during_succ (k : ℕ) : during places known H x r A B (k + 1) = between places known H x r A B k := by
  refine ite_eq_right_iff.2 fun finished => congrArg (Line.mk · _) (funext fun v => ?_)
  rcases served : servedBy r A B v with _ | g <;> simp only [gadgetOf, gateOf, served]
  exacts [rfl, ((step.serves x covers served).1.gadget.arrives _ k finished).symm]

theorem Step.isMask_between (k : ℕ) (v : Share places) : IsMask ((between places known H x r A B k).label v).mask := by
  rcases served : servedBy r A B v with _ | g <;> simp only [between, gadgetOf, gateOf, served]
  exacts [isMask_meaning H _, (step.serves x covers served).1.gadget.masks _ k]

theorem Step.yields_during (old : Covers places known A) :
    (A.line places H).Yields (during places known H x r A B 0) (point x) (beginStep places known H x r A B) := by
  cases r with
  | zero => exact ⟨fun _ => isMask_meaning H _, fun held =>
      step.heldBy_rearrange x covers old rfl ((step.yields_moved x covers).held held)⟩
  | succ => exact step.yields_moved x covers

end KeysThatCompose.Logic
