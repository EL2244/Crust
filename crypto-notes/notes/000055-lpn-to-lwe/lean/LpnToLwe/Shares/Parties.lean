import LpnToLwe.Circuits.Checked
import LpnToLwe.Generator.Definition

/-!
# Parties that each miss one seed

Several independent seeds are encoded in a string `y`, by choosing a uniform preimage under a linear map. Each party
sees `y` with some bits replaced by zeros. That leaves it all the seeds but one, about which it learns nothing.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {D Pub : Type} {space : ℕ}

/-- The string `y` with the bits in `H` replaced by zeros. -/
def blank (H : Set D) (y : D → F2) : D → F2 := Hᶜ.indicator y

theorem blank_of_mem {H : Set D} {r : D} (h : r ∈ H) (y : D → F2) : blank H y r = 0 :=
  Set.indicator_of_notMem (not_not_intro h) y

theorem blank_of_notMem {H : Set D} {r : D} (h : r ∉ H) (y : D → F2) : blank H y r = y r := Set.indicator_of_mem h y

theorem blank_blank {H H' : Set D} (sub : H' ⊆ H) (y : D → F2) : blank H (blank H' y) = blank H y := by
  simp only [blank, Set.indicator_indicator, Set.inter_eq_left.2 (Set.compl_subset_compl.2 sub)]

variable [Fintype D]

variable (D space) in
/-- **Definition 15.1.** A system of parties for seeds of `space` bits that are encoded in the bits `D`. -/
structure Parties where
  /-- The copies of the generator, the parties and the input wires. -/
  (Copy Party Wire : Type)
  [fintypeCopy : Fintype Copy] [fintypeParty : Fintype Party] [fintypeWire : Fintype Wire]
  [decEqCopy : DecidableEq Copy] [decEqParty : DecidableEq Party] [inhabited : Inhabited Copy]
  /-- The linear map that recovers a seed. -/
  decode : Copy → Matrix (Fin space) D F2
  wire : Wire → (D → F2) → Prop
  constant : ∃ ν, ∀ y, wire ν y
  /-- An input wire is computed in constant space and linear time. -/
  computes : ∀ ν, Computes (Set.range fun r y => y r) 16 (9 * (Fintype.card D + 1)) {fun y => 𝟙[wire ν y]}
  /-- The bits that a party does not see. -/
  hidden : Party → Set D
  missing : Party → Copy
  missing_onto : Function.Surjective missing
  /-- (Independence) The hidden bits alone can give the missing seed any value. -/
  independent : ∀ i s, ∃ w, blank (hidden i) w = 0 ∧ decode (missing i) *ᵥ w = s
  sees_seed : ∀ i a, missing i ≠ a → ∀ y, decode a *ᵥ blank (hidden i) y = decode a *ᵥ y
  /-- (Covering) For each input wire and each seed, some party sees both. -/
  covering : ∀ ν a, ∃ i, missing i ≠ a ∧ ∀ y, wire ν (blank (hidden i) y) ↔ wire ν y

namespace Parties
attribute [instance] fintypeCopy fintypeParty fintypeWire decEqCopy decEqParty inhabited
variable (sys : Parties D space)

instance : Nonempty sys.Party := (sys.missing_onto default).nonempty

/-- What party `i` sees of `y`. -/
abbrev view (i : sys.Party) : (D → F2) → D → F2 := blank (sys.hidden i)

/-- The wire `ν` is a function of the view of party `i`. -/
def Sees (i : sys.Party) (ν : sys.Wire) : Prop := ∀ y, sys.wire ν (sys.view i y) ↔ sys.wire ν y

/-- The forms in the input wires that party `i` sees. -/
abbrev seenForms (R : Type) [CommRing R] (i : sys.Party) : Submodule R ((D → F2) → R) :=
  forms R (sys.wire '' {ν | sys.Sees i ν})

/-- The party that removes from the wire `ν` the pad that comes from the seed `a`. -/
def assigned (ν : sys.Wire) (a : sys.Copy) : sys.Party := (sys.covering ν a).choose

theorem missing_assigned (ν a) : sys.missing (sys.assigned ν a) ≠ a := (sys.covering ν a).choose_spec.1

theorem sees_assigned (ν a) : sys.Sees (sys.assigned ν a) ν := (sys.covering ν a).choose_spec.2

/-- A uniform encoding of the seeds `σ`. -/
def encode (σ : sys.Copy → Str space) : Law (D → F2) := (unif _).cond fun y => ∀ a, sys.decode a *ᵥ y = σ a

/-- The hidden bits can change the missing seed without changing the others. -/
theorem exists_hidden_change (i : sys.Party) (s : Str space) :
    ∃ w, sys.view i w = 0 ∧ ∀ a, sys.decode a *ᵥ w = if sys.missing i = a then s else 0 := by
  refine (sys.independent i s).imp fun w ⟨unseen, value⟩ => ⟨unseen, fun a => ?_⟩
  split_ifs with h
  · rwa [← h]
  · rw [← sys.sees_seed i a h, unseen, mulVec_zero]

theorem decode_encode {σ : sys.Copy → Str space} {y : D → F2} (hy : y ∈ (sys.encode σ).support) (a : sys.Copy) :
    sys.decode a *ᵥ y = σ a := by
  choose party misses using sys.missing_onto
  choose w _ value using fun a => sys.exists_hidden_change (party a) (σ a)
  exact ((Law.mem_support_cond (pr_unif_pos ⟨∑ a, w a, by simp [mulVec_sum, value, misses]⟩)).1 hy).2 a

/-- The law of a view does not depend on the missing seed. -/
theorem view_encode (i : sys.Party) {σ σ' : sys.Copy → Str space} (same : ∀ a, sys.missing i ≠ a → σ' a = σ a) :
    (sys.encode σ').map (sys.view i) = (sys.encode σ).map (sys.view i) := by
  obtain ⟨w, unseen, value⟩ := sys.exists_hidden_change i (σ' (sys.missing i) - σ (sys.missing i))
  have moves (y a) : sys.decode a *ᵥ (y + w) = σ' a ↔ sys.decode a *ᵥ y = σ a := by
    rw [mulVec_add, value, ← eq_sub_iff_add_eq]
    split_ifs with h
    · rw [h, sub_sub_cancel]
    · rw [sub_zero, same a h]
  rw [encode, ← law_add_right w, law, Law.cond_map, Law.map_map]
  simp only [moves]
  exact Law.map_congr _ fun y => (Set.indicator_add' _ y w).trans (add_eq_left.2 unseen)

/-- So the missing copy of the generator can be drawn afresh after the view has been fixed. -/
theorem ex_resample (i : sys.Party) (μ : Law (Pub × Str space)) (φ : (sys.Copy → Pub × Str space) → (D → F2) → ℝ) :
    ((μ.iid sys.Copy).ex fun z => (sys.encode fun a => (z a).2).ex fun y => φ z (sys.view i y)) =
      (μ.iid sys.Copy).ex fun z => (sys.encode fun a => (z a).2).ex fun y =>
        μ.ex fun fresh => φ (Function.update z (sys.missing i) fresh) (sys.view i y) := by
  refine (Law.ex_pi_update _ (sys.missing i) _).trans (Law.ex_congr _ fun z => ?_)
  rw [Law.ex_comm _ μ]
  exact μ.ex_congr fun fresh => congrArg (Law.ex · (φ (Function.update z (sys.missing i) fresh)))
    (sys.view_encode i (σ := fun a => (z a).2) (σ' := fun a => (Function.update z (sys.missing i) fresh a).2)
      fun a h => by rw [Function.update_of_ne h.symm])

end Parties
end LpnToLwe
