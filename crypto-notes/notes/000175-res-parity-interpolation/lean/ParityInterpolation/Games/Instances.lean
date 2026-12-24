import Mathlib

/-!
# The inductive statement (Section 6.1)

An instance asks about the next `m` moves of a game. A solution either shows that Bob has no *candidate*, that is, no small
strategy without a won leaf, or gives lists of labels that catch every cover for Alice. The layers of the paper are not
copied out: layer `k` consists of the positions at which the play may be after `k` moves.
-/

namespace ParityInterpolation

open Finset

variable {V Λ Λ' Γ : Type}

/-- A game that is given explicitly and never ends. -/
structure Arena (V : Type) where
  owner : V → Bool
  child : V → Bool → V

namespace Arena

/-- At `p`, player `b` can make sure that the next position satisfies `P`. -/
def Forces (G : Arena V) (b : Bool) (p : V) (P : V → Prop) : Prop :=
  if G.owner p = b then ∃ c, P (G.child p c) else ∀ c, P (G.child p c)

/-- Player `b` has a strategy for `m` moves from `u`, with at most `s` positions in each layer, whose leaves satisfy `P`. -/
def Reaches (G : Arena V) (s m : ℕ) (b : Bool) (u : V) (P : V → Prop) : Prop :=
  ∃ layer : ℕ → Finset V, u ∈ layer 0 ∧ (∀ k, #(layer k) ≤ s) ∧
    (∀ k < m, ∀ p ∈ layer k, G.Forces b p (· ∈ layer (k + 1))) ∧ ∀ p ∈ layer m, P p

variable {G : Arena V} {s m n : ℕ} {b : Bool} {u : V} {P Q : V → Prop}

theorem Forces.mono (h : G.Forces b u P) (imp : ∀ p, P p → Q p) : G.Forces b u Q := by
  unfold Forces at h ⊢
  split_ifs at h ⊢
  · exact h.imp fun _ => imp _
  · exact fun c => imp _ (h c)

theorem Reaches.mono (h : G.Reaches s m b u P) (imp : ∀ p, P p → Q p) : G.Reaches s m b u Q :=
  let ⟨layer, root, small, closed, leaves⟩ := h
  ⟨layer, root, small, closed, fun p hp => imp p (leaves p hp)⟩

theorem Reaches.forces (h : G.Reaches s 1 b u P) : G.Forces b u P :=
  let ⟨_, root, _, closed, leaves⟩ := h
  (closed 0 one_pos u root).mono leaves

/-- A strategy has at most `s` leaves. -/
theorem Reaches.exists_leaves (h : G.Reaches s m b u P) :
    ∃ Z : Finset V, #Z ≤ s ∧ (∀ p ∈ Z, P p) ∧ G.Reaches s m b u (· ∈ Z) :=
  let ⟨layer, root, small, closed, leaves⟩ := h
  ⟨layer m, small m, leaves, layer, root, small, closed, fun _ => id⟩

/-- A strategy can be cut at any layer. -/
theorem Reaches.split (h : G.Reaches s (m + n) b u P) : G.Reaches s m b u fun p => G.Reaches s n b p P :=
  let ⟨layer, root, small, closed, leaves⟩ := h
  ⟨layer, root, small, fun k hk => closed k (by omega), fun _ hp =>
    ⟨fun k => layer (m + k), hp, fun _ => small _, fun k hk => closed (m + k) (by omega), leaves⟩⟩

end Arena

/-- **Definition 6.1.** Labels have weights, and each leaf is either won by Alice or carries a set of labels. -/
structure Instance (V Λ : Type) where
  root : V
  weight : Λ → ℚ
  won : Finset V
  labels : V → Finset Λ

/-- The labels of a leaf weigh at most 1. (A label that is heavier could be on no leaf, and is excluded.) -/
structure Instance.Valid (I : Instance V Λ) : Prop where
  nonneg : ∀ l, 0 ≤ I.weight l
  le_one : ∀ l, I.weight l ≤ 1
  leaf : ∀ p ∉ I.won, ∑ l ∈ I.labels p, I.weight l ≤ 1

/-- Alice has a small strategy each of whose leaves is won or has a label in `H`. -/
def IsCover (G : Arena V) (s m : ℕ) (I : Instance V Λ) (H : Finset Λ) : Prop :=
  G.Reaches s m true I.root fun p => p ∈ I.won ∨ ∃ l ∈ H, l ∈ I.labels p

/-- The answer "won" (`none`), or a list of labels for each grade in `Γ`. -/
abbrev Answer (Γ Λ : Type) := Option (Γ → Finset Λ)

abbrev Solver (V Γ Λ : Type) := Instance V Λ → Answer Γ Λ

variable [DecidableEq Λ] [DecidableEq Λ']

/-- Some list `L g` contains its quota `j g` of the members of `H`. -/
def Catches (j : Γ → ℝ) (L : Γ → Finset Λ) (H : Finset Λ) : Prop := ∃ g, j g ≤ #(H ∩ L g)

/-- **Definition 6.2.** `A` solves the instances of depth `m` with the quotas `j` and the lengths `T`. -/
structure Solves (G : Arena V) (s m : ℕ) (j : Γ → ℝ) (T : Γ → ℕ) (A : Solver V Γ Λ) : Prop where
  won {I} : I.Valid → A I = none → ¬G.Reaches s m false I.root (· ∉ I.won)
  length {I L} : I.Valid → A I = some L → ∀ g, ∑ l ∈ L g, I.weight l ≤ T g
  catches {I L H} : I.Valid → A I = some L → IsCover G s m I H → Catches j L H

variable {G : Arena V} {s m : ℕ} {j : Γ → ℝ} {T : Γ → ℕ} {I : Instance V Λ} {L : Γ → Finset Λ} {H H' : Finset Λ}

theorem Catches.mono (h : Catches j L H) (sub : H ⊆ H') : Catches j L H' :=
  h.imp fun _ h => h.trans (Nat.cast_le.2 (card_le_card (inter_subset_inter_right sub)))

/-- Only the covers of at most `s` labels matter, since one label for each leaf is enough. -/
theorem IsCover.exists_small (h : IsCover G s m I H) : ∃ H' ⊆ H, #H' ≤ s ∧ IsCover G s m I H' := by
  classical
  obtain ⟨Z, small, covered, reach⟩ := h.exists_leaves
  have (p : {p // p ∈ Z \ I.won}) : ∃ l ∈ H, l ∈ I.labels p :=
    (covered p (mem_sdiff.1 p.2).1).resolve_left (mem_sdiff.1 p.2).2
  choose label inH onLeaf using this
  refine ⟨(Z \ I.won).attach.image label, image_subset_iff.2 fun p _ => inH p,
    card_image_le.trans (card_attach.trans_le ((card_le_card sdiff_subset).trans small)), reach.mono fun p hp => ?_⟩
  exact or_iff_not_imp_left.2 fun open' =>
    ⟨_, mem_image_of_mem _ (mem_attach _ _), onLeaf ⟨p, mem_sdiff.2 ⟨hp, open'⟩⟩⟩

/-! ## Renaming the labels -/

def Instance.rename (φ : Λ ≃ Λ') (I : Instance V Λ) : Instance V Λ' :=
  ⟨I.root, fun l => I.weight (φ.symm l), I.won, fun p => (I.labels p).image φ⟩

def renamed (φ : Λ ≃ Λ') (A : Solver V Γ Λ') : Solver V Γ Λ :=
  fun I => (A (I.rename φ)).map fun L g => (L g).image φ.symm

theorem Solves.renamed {A : Solver V Γ Λ'} (h : Solves G s m j T A) (φ : Λ ≃ Λ') : Solves G s m j T (renamed φ A) := by
  have valid {I : Instance V Λ} (hI : I.Valid) : (I.rename φ).Valid :=
    ⟨fun _ => hI.nonneg _, fun _ => hI.le_one _, fun p hp => by
      simpa [Instance.rename, sum_image φ.injective.injOn] using hI.leaf p hp⟩
  refine ⟨fun hI eq => h.won (valid hI) (Option.map_eq_none_iff.1 eq), fun hI eq g => ?_, fun {I _ H} hI eq cover => ?_⟩
  all_goals obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 eq
  · rw [sum_image φ.symm.injective.injOn]
    exact h.length (valid hI) hL g
  · obtain ⟨g, hg⟩ := h.catches (H := H.image φ) (valid hI) hL <| cover.mono fun p =>
      Or.imp_right fun ⟨l, inH, onLeaf⟩ => ⟨φ l, mem_image_of_mem _ inH, mem_image_of_mem _ onLeaf⟩
    refine ⟨g, hg.trans (Nat.cast_le.2 (card_le_card_of_injOn φ.symm (fun l hl => ?_) φ.symm.injective.injOn))⟩
    obtain ⟨inH, inL⟩ := mem_inter.1 hl
    obtain ⟨l, inH, rfl⟩ := mem_image.1 inH
    exact mem_inter.2 ⟨by simpa using inH, mem_image_of_mem _ inL⟩

/-! ## Weights -/

theorem sum_union_le {w : Λ → ℚ} (nonneg : ∀ l, 0 ≤ w l) (S S' : Finset Λ) :
    ∑ l ∈ S ∪ S', w l ≤ ∑ l ∈ S, w l + ∑ l ∈ S', w l :=
  (le_add_of_nonneg_right (sum_nonneg fun l _ => nonneg l)).trans_eq sum_union_inter

/-- The weight of a set is at most the total weight of any sets that cover it. -/
theorem sum_le_sum_of_covered {ι : Type} [Fintype ι] {w : Λ → ℚ} (nonneg : ∀ l, 0 ≤ w l) {S : Finset Λ}
    (part : ι → Finset Λ) (covered : ∀ l ∈ S, ∃ i, l ∈ part i) : ∑ l ∈ S, w l ≤ ∑ i, ∑ l ∈ part i, w l :=
  (sum_le_sum_of_subset_of_nonneg (t := univ.sup part) (fun l hl => by simpa using covered l hl) fun l _ _ => nonneg l).trans
    (univ.apply_sup_le_sum (f := fun S : Finset Λ => ∑ l ∈ S, w l) sum_empty (sum_union_le nonneg _ _))

end ParityInterpolation
