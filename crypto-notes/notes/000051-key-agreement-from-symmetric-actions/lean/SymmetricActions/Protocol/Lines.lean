import SymmetricActions.Protocol.Equations
import SymmetricActions.Protocol.Cards

/-! # Holding a secret under claims (Section 8.2)

Between two gadgets, Bob holds a sharing of Alice's secret. Each share is a pair of cards that show the two sides of a claim,
in one order or the other. He cannot read them, but he can re-randomize them, and that is all that a relay needs. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {I X : Type} [MulAction (Perm (Fin n)) X]

/-- The shares of a line. Each wire `z` has a share `(z, none)`. For every point `v`, this is also split into parts
`(z, some (v, p))`, one for each possible image `p` of `v`. -/
abbrev Leaf (n : ℕ) (I : Type) : Type := I × Option (Color n)

/-- The parts of each share add up to it. -/
def Splits (c : Leaf n I → F2) : Prop := ∀ z v, ∑ p, c (z, some (v, p)) = c (z, none)

theorem Splits.add {c c' : Leaf n I → F2} (h : Splits c) (h' : Splits c') : Splits (c + c') := fun z v => by
  simp [Finset.sum_add_distrib, h z v, h' z v]

/-- A formula as the parties hold it: the claims of its leaves, the leaves that add up to the secret, and the equations
that a sharing satisfies. -/
structure Line (n : ℕ) (I : Type) where
  claim : Leaf n I → Claim n
  secret : List (Leaf n I)
  equations : List (List (Leaf n I))

/-- Two cards for each leaf. -/
abbrev Deck (n : ℕ) (I X : Type) : Type := Leaf n I × F2 → Card n X

namespace Line
variable (L : Line n I)

/-- The shares `c` are a sharing of the bit `s`. -/
structure IsSharing (s : F2) (c : Leaf n I → F2) : Prop where
  splits : Splits c
  solves : Solves L.equations c
  secret : total L.secret c = s

variable {L} {s s' : F2} {c c' : Leaf n I → F2}

theorem IsSharing.add (h : L.IsSharing s c) (h' : L.IsSharing s' c') : L.IsSharing (s + s') (c + c') where
  splits := h.splits.add h'.splits
  solves q hq := by simp [h.solves q hq, h'.solves q hq]
  secret := by simp [h.secret, h'.secret]

theorem IsSharing.smul (h : L.IsSharing s c) (t : F2) : L.IsSharing (t * s) (t • c) where
  splits z v := by simp [← Finset.mul_sum, h.splits z v]
  solves q hq := by simp [h.solves q hq]
  secret := by simp [h.secret]

variable (L)

theorem isSharing_zero : L.IsSharing 0 0 := ⟨fun _ _ => by simp, fun _ _ => by simp, by simp⟩

/-- The unshuffled deck for the shares `c`. -/
def deal (x : X) (c : Leaf n I → F2) : Deck n I X := fun k => face x (L.claim k.1) (c k.1 + k.2)

/-- Bob holds the line with the value `s`. -/
def Holds (x : X) (s : F2) (deck : Deck n I X) : Prop := ∃ c, L.IsSharing s c ∧ ∀ k, Alike (deck k) (L.deal x c k)

/-! ## Drawing sharings -/

variable [Fintype I] [DecidableEq I] [Coded I]

/-- The equations of the line, with those that say that shares are split. -/
def system : List (List (Leaf n I)) :=
  ((allOf (I × Fin n)).map fun k => (k.1, none) :: (allOf (Fin n)).map fun p => (k.1, some (k.2, p))) ++ L.equations

omit [DecidableEq I] in
theorem isSharing_iff : L.IsSharing s c ↔ Solves L.system c ∧ total L.secret c = s := by
  have eq : ∀ a b : F2, a + b = 0 ↔ b = a := by decide
  have splits : Solves L.system c ↔ Splits c ∧ Solves L.equations c := by
    rw [system, solves_append, Solves, List.forall_mem_map]
    simp only [mem_allOf, true_implies, Prod.forall, total_cons, total_map, total_allOf, eq, Splits]
  rw [splits]
  exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- A sharing of 0, which is uniform if the seed `r` is. -/
def blind (r : Leaf n I → F2) : Leaf n I → F2 := project (L.secret :: L.system) r

theorem isSharing_blind (r : Leaf n I → F2) : L.IsSharing 0 (L.blind r) :=
  L.isSharing_iff.2 (solves_cons.1 (solves_project _ r)).symm

theorem blind_add (h : L.IsSharing 0 c) (r : Leaf n I → F2) : L.blind (r + c) = L.blind r + c := by
  rw [blind, project_add, (solves_cons.2 (L.isSharing_iff.1 h).symm).project_eq, blind]

/-- A fixed sharing of `s`. -/
def sharing (s : F2) : Leaf n I → F2 := s • particular L.system L.secret

theorem isSharing_sharing (h : ∃ c, L.IsSharing 1 c) (s : F2) : L.IsSharing s (L.sharing s) := by
  simp only [isSharing_iff] at h
  simpa [sharing] using (L.isSharing_iff.2 (particular_spec _ h)).smul s

/-! ## Re-randomizing a deck -/

/-- Bob adds a random sharing of 0 by swapping pairs, and shuffles every card. -/
def refresh (deck : Deck n I X) (r : Leaf n I → F2) (π : Leaf n I × F2 → Perm (Fin n)) : Deck n I X :=
  fun k => shuffle (π k) (deck (k.1, L.blind r k.1 + k.2))

omit [MulAction (Perm (Fin n)) X] [Fintype I] [DecidableEq I] [Coded I] in
theorem deal_swap (x : X) (k : Leaf n I × F2) : L.deal x c (k.1, c' k.1 + k.2) = L.deal x (c + c') k := by
  simp [deal, add_assoc]

/-- The distribution of a refreshed deck depends only on the value that it holds. -/
theorem ex_refresh_congr {x : X} {deck deck' : Deck n I X} (h : L.Holds x s deck) (h' : L.Holds x s deck')
    (φ : Deck n I X → ℝ) :
    ((unif _).ex fun r => (unif _).ex fun π => φ (L.refresh deck r π)) =
      (unif _).ex fun r => (unif _).ex fun π => φ (L.refresh deck' r π) := by
  obtain ⟨c, hc, alike⟩ := h
  obtain ⟨c', hc', alike'⟩ := h'
  have zero : L.IsSharing 0 (c + c') := CharTwo.add_self_eq_zero s ▸ hc.add hc'
  refine Eq.trans ?_ (ex_unif_comp (law_add_right (c + c')) _)
  unfold refresh
  refine Law.ex_congr _ fun r => ex_shuffle_congr (fun k => ?_) φ
  refine (alike _).trans (.symm ((alike' _).trans ?_))
  have same : c' + (L.blind r + (c + c')) = c + L.blind r :=
    funext fun e => (by decide : ∀ a b r : F2, b + (r + (a + b)) = a + r) _ _ _
  rw [deal_swap, deal_swap, L.blind_add zero, same]

end Line
end SymmetricActions.Cards
