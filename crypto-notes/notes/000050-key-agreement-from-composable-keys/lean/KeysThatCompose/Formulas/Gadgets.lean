import KeysThatCompose.Derivations.Cases
import KeysThatCompose.Derivations.Commutator
import KeysThatCompose.Formulas.Positions

/-!
# Moves and gadgets (Definition 7.1)

A rule about literals is carried out in two parts. First Bob may make a *move*: he changes the points with which he
holds a literal, without sending anything. Then the parties run a *gadget* of one, two or three rounds.

Some rules pass through triples of blocks, and refine passes through a tuple with one entry for each case. So that all
literals can stand in one line, a point is a tuple of triples throughout, and a block is repeated where fewer are
needed.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations

abbrev Points (S X : Type) : Type := Option S → Triple X

abbrev Keys (S G : Type) [Group G] : Type := Wreath (Option S) (Triple G)

/-- What Bob does by himself with the points that hold a literal, and the literal that he holds afterwards. -/
structure Move (S G X : Type) [Group G] where
  run : (F2 → Points S X) → F2 → Points S X
  result : Derivations.Literal (Keys S G)

/-- A first round from two premises, and later rounds that each carry one conclusion a step further. -/
structure Gadget (S G X : Type) [Group G] where
  first : Inference (Keys S G) (Points S X) (Option S)
  /-- The slot of the first round that leads to a given conclusion. -/
  slot : Literal G → Option S
  /-- What Bob holds after `k + 1` rounds, on the way to a given conclusion. -/
  label : Literal G → (k : ℕ) → Derivations.Literal (Keys S G)
  /-- The round after that. -/
  next : Literal G → (k : ℕ) → Inference (Keys S G) (Points S X) (Option S)

variable {S G X : Type}

/-- One block as a point. -/
def point (x : X) : Points S X := fun _ => thrice x

variable [Group G] [MulAction G X]

/-- The inference leads from the one premise `P` to the one conclusion `Q`. -/
structure Carries (x : X) (I : Inference G X (Option S)) (P Q : Derivations.Literal G) : Prop where
  either : I.either = 0
  slots : I.slots = {none}
  infers : ∃ R, I.Valid x P P R ∧ Q = R none

/-! ## The meaning of a literal -/

variable [Finite G] (H : ℕ → Subgroup G) (x : X)

/-- The masks and the sides of a literal of the logic. -/
abbrev onBlocks (P : Literal G) : Derivations.Literal G := .of (H P.1) P.2.1 P.2.2

/-- A literal of the logic, as the parties use it. -/
def meaning (P : Literal G) : Derivations.Literal (Keys S G) := (onBlocks H P).lift.everywhere

theorem isMask_meaning (P : Literal G) : IsMask (meaning (S := S) H P).mask := (isMask_uniformIn _).lift.everywhere

theorem trivial_meaning {P : Literal G} (same : P.2.1 = P.2.2) : (meaning (S := S) H P).Trivial :=
  congrArg (fun z => Wreath.diagonal (thrice z)) same

variable {H x}

theorem masked_point {P : Literal G} {y z : X} (h : Masked (uniformIn (H P.1)) y z) :
    Masked (meaning (S := S) H P).mask (point (S := S) y) (point z) :=
  h.lift.everywhere

theorem heldBy_onBlocks {P : Literal G} {p : F2 → Points S X} {v : F2}
    (h : (meaning (S := S) H P).HeldBy (point x) p v) : (onBlocks H P).HeldBy x (p · none 0) v :=
  (Derivations.Literal.HeldBy.of_everywhere h).of_lift

variable (H x)

/-! ## Moves -/

namespace Move

/-- The move turns a holding of `P` into a holding of its result, with the same value. -/
structure Valid (m : Move S G X) (P : Literal G) : Prop where
  mask : IsMask m.result.mask
  held : ∀ {p v}, (meaning (S := S) H P).HeldBy (point x) p v → m.result.HeldBy (point x) (m.run p) v

def stay (P : Literal G) : Move S G X := ⟨fun p => p, meaning H P⟩

theorem valid_stay (P : Literal G) : (stay (S := S) H P).Valid H x P := ⟨isMask_meaning H P, id⟩

/-- Encrypt both points under `g`, and exchange them if `flip = 1`, so as to hold `R`. -/
def shift (R : Literal G) (g : G) (flip : F2) : Move S G X := ⟨fun p j => point (g • p (j + flip) none 0), meaning H R⟩

variable {H x} in
theorem valid_shift {P R : Literal G} {g : G} {flip : F2} (h : (onBlocks H P).ShiftsTo (onBlocks H R) g flip) :
    (shift (S := S) H R g flip).Valid H x P :=
  ⟨isMask_meaning H R, fun held j => masked_point (h.heldBy (heldBy_onBlocks held) j)⟩

end Move

/-! ## Gadgets -/

namespace Gadget

/-- Within `r` rounds the gadget leads from `P` and `Q` to the disjunction of the `conclusions`, and it stays there. If
`r = 0` it need not be run at all. -/
structure Valid (g : Gadget S G X) (r : ℕ) (P Q : Derivations.Literal (Keys S G)) (conclusions : List (Literal G)) :
    Prop where
  infers : ∃ R, g.first.Valid (point x) P Q R ∧
    ∀ C ∈ conclusions, g.slot C ∈ g.first.slots ∧ g.label C 0 = R (g.slot C)
  divides : ∀ t : Option S → F2, ∑ τ ∈ g.first.slots, t τ = (conclusions.map fun C => t (g.slot C)).sum
  next : ∀ C ∈ conclusions, ∀ k, Carries (point x) (g.next C k) (g.label C k) (g.label C (k + 1))
  masks : ∀ C k, IsMask (g.label C k).mask
  arrives : ∀ C k, r ≤ k + 1 → g.label C k = meaning H C
  idle : r = 0 → ∃ C, conclusions = [C] ∧ Q = meaning H C

/-- One round, after which the conclusions are only kept. -/
def direct (I : Inference (Keys S G) (Points S X) (Option S)) (slot : Literal G → Option S := fun _ => none) :
    Gadget S G X :=
  ⟨I, slot, fun C _ => meaning H C, fun C _ => .keep (point x) (meaning H C)⟩

/-- The gadget that changes nothing. -/
def keep (C : Literal G) : Gadget S G X := direct H x (.keep (point x) (meaning H C))

/-- Infer `M` by `I`, and then run the gadget on `M`. -/
def after (g : Gadget S G X) (I : Inference (Triple G) (Triple X) (Option S)) (M : Derivations.Literal (Triple G)) :
    Gadget S G X :=
  ⟨I.everywhere, fun _ => none, fun C k => if k = 0 then M.everywhere else g.label C (k - 1),
    fun C k => if k = 0 then g.first else g.next C (k - 1)⟩

theorem carries_keep (C : Literal G) :
    Carries (S := S) (point (S := S) x) (.keep (point x) (meaning (S := S) H C)) (meaning H C) (meaning H C) :=
  ⟨rfl, rfl, _, Inference.valid_keep (isMask_meaning H C), rfl⟩

variable {H x} {g : Gadget S G X} {I : Inference (Keys S G) (Points S X) (Option S)}
  {P Q : Derivations.Literal (Keys S G)} {C : Literal G} {conclusions : List (Literal G)} {r s : ℕ}

theorem Valid.mono (h : g.Valid H x s P Q conclusions) (le : s ≤ r) : g.Valid H x r P Q conclusions :=
  { h with arrives := fun C k hk => h.arrives C k (le.trans hk), idle := fun _ => h.idle (by omega) }

theorem valid_direct_of_slots {slot : Literal G → Option S} {R} (h : I.Valid (point x) P Q R)
    (label : ∀ C ∈ conclusions, slot C ∈ I.slots ∧ meaning H C = R (slot C))
    (divides : ∀ t : Option S → F2, ∑ τ ∈ I.slots, t τ = (conclusions.map fun C => t (slot C)).sum) :
    (direct H x I slot).Valid H x 1 P Q conclusions :=
  ⟨⟨R, h, label⟩, divides, fun C _ _ => carries_keep H x C, fun C _ => isMask_meaning H C, fun _ _ _ => rfl, nofun⟩

theorem valid_direct (h : I.Valid (point x) P Q fun _ => meaning H C) (slots : I.slots = {none} := by rfl) :
    (direct H x I).Valid H x 1 P Q [C] :=
  valid_direct_of_slots h (by simp [slots]) (by simp [slots])

theorem valid_keep : (keep (S := S) H x C).Valid H x r (meaning H C) (meaning H C) [C] :=
  { valid_direct (x := x) (Inference.valid_keep (Q := meaning H C) (isMask_meaning (S := S) H C)) with
    arrives := fun _ _ _ => rfl
    idle := fun _ => ⟨C, rfl, rfl⟩ }

theorem Valid.after {I : Inference (Triple G) (Triple X) (Option S)} {P Q M : Derivations.Literal (Triple G)}
    (hg : g.Valid H x r M.everywhere M.everywhere [C]) (h : I.Valid (thrice x) P Q fun _ => M) (isMask : IsMask M.mask)
    (pos : 0 < r := by decide) (slots : I.everywhere.slots = {none} := by rfl) (either : g.first.either = 0 := by rfl)
    (later : g.first.slots = {none} := by rfl) : (g.after I M).Valid H x (r + 1) P.everywhere Q.everywhere [C] where
  infers := ⟨_, h.everywhere, by simp [Gadget.after, slots]⟩
  divides := by simp [Gadget.after, slots]
  next C' hC' k := by
    cases k with
    | zero =>
      obtain ⟨R, valid, label⟩ := hg.infers
      obtain ⟨mem, eq⟩ := label C' hC'
      rw [later, Finset.mem_singleton] at mem
      exact ⟨either, later, R, valid, mem ▸ eq⟩
    | succ k => exact hg.next C' hC' k
  masks C k := by
    cases k
    exacts [isMask.everywhere, hg.masks C _]
  arrives C k le := (ite_eq_right (by omega)).trans (hg.arrives C _ (by omega))
  idle := nofun

end Gadget
end KeysThatCompose.Logic
