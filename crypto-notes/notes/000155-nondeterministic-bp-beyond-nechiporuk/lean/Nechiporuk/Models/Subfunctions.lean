import Nechiporuk.Models.LeastSizes

/-!
# A subfunction is no harder than the function

Substitute in the labels of a program, and delete the edges whose labels have become false.
-/

noncomputable section

namespace Nechiporuk

open Finset

variable {ι κ μ : Type}

/-- Each bit of `σ x` is a constant or a bit of `x`. -/
def IsSubstitution (σ : (ι → Bool) → κ → Bool) : Prop := ∀ k, (∃ b, ∀ x, σ x k = b) ∨ ∃ i, ∀ x, σ x k = x i

/-- `g` is obtained from `f` by substituting constants and variables for the variables. -/
def IsSubfunction (g : BooleanFunction ι) (f : BooleanFunction κ) : Prop := ∃ σ, IsSubstitution σ ∧ ∀ x, g x ↔ f (σ x)

namespace IsSubstitution

variable {σ : (ι → Bool) → κ → Bool}

theorem comp {τ : (κ → Bool) → μ → Bool} (hτ : IsSubstitution τ) (hσ : IsSubstitution σ) :
    IsSubstitution fun x => τ (σ x) := fun m => by
  obtain ⟨b, hb⟩ | ⟨k, hk⟩ := hτ m
  · exact .inl ⟨b, fun _ => hb _⟩
  · simpa only [hk] using hσ k

/-- A label that does not become false becomes another label. -/
theorem exists_label (hσ : IsSubstitution σ) (l : Label κ) (survives : ∃ x, Consistent (σ x) l) :
    ∃ l' : Label ι, (l = none → l' = none) ∧ ∀ x, Consistent x l' ↔ Consistent (σ x) l := by
  obtain _ | ⟨k, c⟩ := l
  · exact ⟨none, by simp⟩
  obtain ⟨b, hb⟩ | ⟨i, hi⟩ := hσ k
  · exact ⟨none, by simpa [hb] using survives⟩
  · exact ⟨some (i, c), by simp [hi]⟩

/-- The program after the substitution. Each of its edges comes from an edge `old e` of the given program. -/
theorem exists_network (hσ : IsSubstitution σ) {G : Network κ} (hG : G.Acyclic) :
    ∃ (G' : Network ι) (old : G'.Edge → G.Edge), G'.Acyclic ∧ G'.size ≤ G.size ∧
      ∀ (R : Type) [CommSemiring R] (w : G.Edge → R) x,
        ((G'.subgraph x).pathSum fun e => w (old e)) = (G.subgraph (σ x)).pathSum fun e => w e := by
  classical
  let Survivor := {e // ∃ x, Consistent (σ x) (G.label e)}
  choose label unlabelled consistent using fun e : Survivor => hσ.exists_label _ e.2
  let G' : Network ι :=
    { Node := G.Node, Edge := Survivor, tail := fun e => G.tail e, head := fun e => G.head e
      source := G.source, sink := G.sink, label }
  have hG' : G'.Acyclic := have ⟨rank, h⟩ := hG.exists_rank; Graph.acyclic_of_rank (G := G'.toGraph) rank fun e => h e.1
  refine ⟨G', Subtype.val, hG', ?_, fun R _ w x => ?_⟩
  · simp only [Network.size, ncard_setOf]
    exact card_le_card_of_injOn Subtype.val
      (fun e he => mem_filter.2 ⟨mem_univ _, mt (unlabelled e) (mem_filter.1 he).2⟩) Subtype.val_injective.injOn
  let passing (e : G.Edge) := if Consistent (σ x) (G.label e) then w e else 0
  refine Eq.trans ?_ (Network.walkSum_subgraph hG w G.source G.sink).symm
  refine G'.walkSum_subgraph_unique (G'.acyclic_subgraph hG' x) (w ·.1) (G.walkSum passing · G.sink)
    (fun u => (hG.walkSum_eq _ u _).trans (congrArg _ ?_)) G.source
  let term (e : G.Edge) := if G.tail e = u then passing e * G.walkSum passing (G.head e) G.sink else 0
  calc ∑ e, term e = ∑ e with ∃ x, Consistent (σ x) (G.label e), term e :=
        (sum_filter_of_ne fun e _ h => ⟨x, by_contra fun blocked => h (by simp [term, passing, blocked])⟩).symm
    _ = ∑ e : Survivor, term e := sum_subtype _ (by simp) term
    _ = _ := sum_congr rfl fun e _ => by simp only [term, passing, G', consistent]

end IsSubstitution

namespace IsSubfunction

variable {g : BooleanFunction ι} {f : BooleanFunction κ}

theorem trans {f' : BooleanFunction μ} : IsSubfunction g f → IsSubfunction f f' → IsSubfunction g f'
  | ⟨_, hσ, first⟩, ⟨_, hτ, second⟩ => ⟨_, hτ.comp hσ, fun x => (first x).trans (second _)⟩

theorem compl : IsSubfunction g f → IsSubfunction gᶜ fᶜ
  | ⟨σ, hσ, same⟩ => ⟨σ, hσ, fun x => (same x).not⟩

variable [Fintype κ]

theorem AP_le (h : IsSubfunction g f) (K : Type) [Field K] : AP K g ≤ AP K f := by
  obtain ⟨σ, hσ, same⟩ := h
  obtain ⟨P, computes, size⟩ := exists_size_eq_AP K f
  obtain ⟨G', old, hG', smaller, sums⟩ := hσ.exists_network P.acyclic
  refine (Nechiporuk.AP_le ⟨G', hG', fun e => P.weight (old e)⟩ fun x => ?_).trans (size ▸ smaller)
  rw [same, ← computes]
  exact (congrArg (· ≠ 0) (sums K P.weight x)).to_iff

theorem NBP_le (h : IsSubfunction g f) : NBP g ≤ NBP f := by
  obtain ⟨σ, hσ, same⟩ := h
  obtain ⟨G, hG, computes, size⟩ := exists_size_eq_NBP f
  obtain ⟨G', old, hG', smaller, sums⟩ := hσ.exists_network hG
  refine (Nechiporuk.NBP_le hG' fun x => ?_).trans (size ▸ smaller)
  rw [same, ← computes, ← G.value_rat_ne_zero hG, ← G'.value_rat_ne_zero hG']
  exact (congrArg (· ≠ 0) (sums ℚ (fun _ => 1) x)).to_iff

end IsSubfunction

end Nechiporuk
