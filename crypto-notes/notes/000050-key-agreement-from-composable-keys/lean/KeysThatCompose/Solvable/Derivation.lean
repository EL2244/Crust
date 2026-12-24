import KeysThatCompose.Definitions.Logic

/-!
# A derivation that descends the derived series

The group is `G × Key 5`: a key, and a permutation of five places. The two commute. So if the `i`-th derived subgroup of
`G` hides two permutations, then by the commutator rule the next derived subgroup hides their commutator. Repeated
commutators of permutations of five places need never be trivial, while the derived series of a solvable group comes to
an end. The last line therefore claims that a permutation is hidden without any key.
-/

namespace KeysThatCompose.Solvable
open Logic Equiv
open scoped commutatorElement

/-! ## Commutators that never run out -/

/-- The commutators of two permutations, in both orders. -/
def commutators : Key 5 × Key 5 → Key 5 × Key 5
  | (s, t) => (t⁻¹ * s * t * s⁻¹, s⁻¹ * t * s * t⁻¹)

/-- The cycles `(0 1 2 3 4)` and `(0 1 3 4 2)`, after commutators have been taken `i` times. -/
def cycles (i : ℕ) : Key 5 × Key 5 :=
  commutators^[i] (swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4, swap 0 1 * swap 1 3 * swap 3 4 * swap 4 2)

theorem cycles_succ (i : ℕ) : cycles (i + 1) = commutators (cycles i) := Function.iterate_succ_apply' ..

/-- The cycles never become trivial, because they come back after two steps. -/
theorem cycles_move : ∀ i, (cycles i).1 0 ≠ 0
  | 0 | 1 => by decide +kernel
  | i + 2 => by
    have back : cycles 2 = cycles 0 := by decide +kernel
    rw [show cycles (i + 2) = cycles i from congrArg (commutators^[i]) back]
    exact cycles_move i

/-! ## The lines -/

variable (G : Type) [Group G]

/-- The subgroups of the derivation: the derived series of the keys, with the places left alone. -/
def masks (i : ℕ) : Subgroup (G × Key 5) := (derivedSeries G i).prod ⊥

/-- "A key from the `i`-th derived subgroup hides the permutation `s`." -/
def hidden (i : ℕ) (s : Key 5) : Literal (G × Key 5) := (i, 1, (1, s))

/-- "It hides both of these permutations." -/
def bothHidden (i : ℕ) (p : Key 5 × Key 5) : Formula (G × Key 5) := .lit (hidden G i p.1) ⋏ .lit (hidden G i p.2)

/-- From one derived subgroup to the next: copy, reorder, and apply the commutator rule in two places. -/
def descend (i : ℕ) (p : Key 5 × Key 5) : List (ℕ × Formula (G × Key 5)) :=
  [(0, bothHidden G i p ⋏ bothHidden G i p),
   (0, bothHidden G i p ⋏ bothHidden G i (p.2, p.1)),
   (3, bothHidden G (i + 1) (commutators p))]

/-- Descend `d` times, and drop the second literal. -/
def derivation (d : ℕ) : List (ℕ × Formula (G × Key 5)) :=
  ((List.range d).flatMap fun i => descend G i (cycles i)) ++ [(0, .lit (hidden G d (cycles d).1))]

/-! ## Each line follows from the one before -/

variable {G}

theorem mem_masks {i : ℕ} {g : G × Key 5} : g ∈ masks G i ↔ g.1 ∈ derivedSeries G i ∧ g.2 = 1 := by
  rw [masks, Subgroup.mem_prod, Subgroup.mem_bot]

instance masks_normal (i : ℕ) : (masks G i).Normal := Subgroup.prod_normal ..

/-- The side conditions of the commutator rule hold. -/
theorem rule_commutator (i : ℕ) (s t : Key 5) :
    Rule (masks G) 3 (bothHidden G i (s, t)) (.lit (hidden G (i + 1) (t⁻¹ * s * t * s⁻¹))) := by
  have smaller : masks G (i + 1) ≤ masks G i := Subgroup.prod_mono (derivedSeries_antitone G i.le_succ) le_rfl
  have normal (g : G × Key 5) := (masks G (i + 1)).normalizer_eq_top.ge (Subgroup.mem_top g)
  have keys (u) (hu : u ∈ masks G i) (v) (hv : v ∈ masks G i) : ⁅u, v⁆ ∈ masks G (i + 1) := by
    rw [mem_masks] at *
    exact ⟨Subgroup.commutator_mem_commutator hu.1 hv.1, by simp [commutatorElement_def, hu.2]⟩
  have places (g) (hg : g ∈ masks G i ⊔ masks G i) (s : Key 5) : ⁅g, ((1 : G), s)⁆ ∈ masks G (i + 1) := by
    rw [sup_idem, mem_masks] at hg
    simp [mem_masks, commutatorElement_def, hg.2]
  simpa [bothHidden, hidden] using Rule.commutator (t := (1, s)) (c := (1, t)) (le_inf smaller smaller)
    (fun g _ => normal g) (normal _) (normal _) keys fun g hg => ⟨places g hg s, places g hg t⟩

theorem derives_descend (i : ℕ) (p : Key 5 × Key 5) :
    Derives (masks G) (bothHidden G i p) (descend G i p) (bothHidden G (i + 1) (commutators p)) :=
  ⟨.rule .copy le_rfl,
   .inAnd (.rule .same le_rfl) (.rule .reorderAnd le_rfl),
   .inAnd (.rule (rule_commutator i p.1 p.2) le_rfl) (.rule (rule_commutator i p.2 p.1) le_rfl), rfl⟩

theorem derives_append {H : ℕ → Subgroup G} {A B C : Formula G} {l l' : List (ℕ × Formula G)}
    (h : Derives H A l B) (h' : Derives H B l' C) : Derives H A (l ++ l') C := by
  induction l generalizing A with
  | nil => exact (show A = B from h) ▸ h'
  | cons _ _ ih => exact ⟨h.1, ih h.2⟩

/-- If the keys hide the two cycles, then the `d`-th derived subgroup hides a cycle. -/
theorem derives_derivation (d : ℕ) :
    Derives (masks G) (bothHidden G 0 (cycles 0)) (derivation G d) (.lit (hidden G d (cycles d).1)) := by
  refine derives_append (B := bothHidden G d (cycles d)) ?_ ⟨.rule .drop le_rfl, rfl⟩
  induction d with
  | zero => rfl
  | succ d ih => simpa [List.range_succ, cycles_succ] using derives_append ih (derives_descend d _)

theorem rounds_derivation (d : ℕ) : rounds (derivation G d) = 3 * d := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [derivation, rounds, descend, List.range_succ, Nat.mul_succ] using ih

end KeysThatCompose.Solvable
