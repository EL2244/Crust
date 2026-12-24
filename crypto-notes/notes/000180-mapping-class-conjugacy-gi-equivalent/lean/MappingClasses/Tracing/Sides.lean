import MappingClasses.Tracing.Positions
import MappingClasses.Arcs.Crossings

/-!
# The sides of an arc

The side functions of the lifts of an arc system form a family of strands in the sense of `Tracing.Positions`. For a
single arc, the number of strands on an edge is its number of crossings with that edge.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The side of a chord on which a cusp lies: `1` on the left, `-1` on the right, and `0` at its ends. -/
def Strand.ofChord (c : Chord) (x : Cusp) : ℤ := open Classical in
  if Ccw c.1 c.2 x then 1 else if Ccw c.2 c.1 x then -1 else 0

/-- The strands of an arc system. -/
def Triangulation.arcSides (T : Triangulation) (A : Set Chord) : Set (Cusp → ℤ) := Strand.ofChord '' T.arcs A

variable {T : Triangulation} {a c d : Chord} {x y : Cusp} {γ : Perm Cusp} {A : Set Chord}

namespace Strand

theorem ofChord_eq_one : ofChord c x = 1 ↔ Ccw c.1 c.2 x := by
  unfold ofChord
  split_ifs <;> simp [*]

theorem ofChord_swap : ofChord c.swap = -ofChord c := funext fun x => by
  have : ¬ (Ccw c.1 c.2 x ∧ Ccw c.2 c.1 x) := by by_picture []
  simp only [Pi.neg_apply, ofChord, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> simp_all

theorem ofChord_eq_neg_one : ofChord c x = -1 ↔ Ccw c.2 c.1 x := by
  rw [← neg_eq_iff_eq_neg, ← Pi.neg_apply, ← ofChord_swap]
  exact ofChord_eq_one

theorem ofChord_eq_zero : ofChord c x = 0 ↔ ¬ Ccw c.1 c.2 x ∧ ¬ Ccw c.2 c.1 x := by
  unfold ofChord
  split_ifs <;> simp [*]

theorem ofChord_comp (h : PreservesOrder γ) : ofChord (γ • c) ∘ γ = ofChord c := funext fun _ =>
  open Classical in if_congr h.ccw_iff rfl (if_congr h.ccw_iff rfl rfl)

theorem ofChord_le (hc : c.1 ≠ c.2) (h : Beyond d.1 d.2 c.1 c.2) : ofChord c ≤ ofChord d := fun x => by
  have : (Ccw c.1 c.2 x → Ccw d.1 d.2 x) ∧ (Ccw d.2 d.1 x → Ccw c.2 c.1 x) := by by_picture [hc, h]
  simp only [ofChord]
  split_ifs <;> simp_all

theorem eq_of_ofChord_eq (hc : c.1 ≠ c.2) (h : ofChord c = ofChord d) : c = d := by
  obtain ⟨x, hx⟩ := exists_ccw hc
  have left (x) : Ccw c.1 c.2 x ↔ Ccw d.1 d.2 x := by rw [← ofChord_eq_one, h, ofChord_eq_one]
  have right (x) : Ccw c.2 c.1 x ↔ Ccw d.2 d.1 x := by rw [← ofChord_eq_neg_one, h, ofChord_eq_neg_one]
  exact Prod.ext_iff.2 (by by_picture [hx, right x, left c.1, right c.1, left c.2, right c.2])

theorem ofChord_mem_across (hc : c ∈ T.arcs A) :
    ofChord c ∈ across (T.arcSides A) x y ↔ Ccw c.1 c.2 x ∧ Ccw c.2 c.1 y :=
  (and_iff_right ⟨c, hc, rfl⟩).trans (and_congr ofChord_eq_one ofChord_eq_neg_one)

/-- Of the two directions of a chord, the one that has `x` on its left. -/
def facing (x : Cusp) (c : Chord) : Chord := open Classical in if Ccw c.1 c.2 x then c else c.swap

/-- The strands on a chord are given by the deck transformations that make an arc cross it. -/
theorem mem_across_arcSides {s : Cusp → ℤ} :
    s ∈ across (T.arcSides A) x y ↔ ∃ a ∈ A, ∃ γ ∈ T.crossers (x, y) a, ofChord (facing x (γ • a)) = s := by
  constructor
  · intro hs
    obtain ⟨⟨u, v⟩, hc, rfl⟩ := hs.1
    obtain ⟨hx, hy⟩ := (ofChord_mem_across hc).1 hs
    obtain ⟨a, ha, ⟨γ, hγ, rfl, rfl⟩ | ⟨γ, hγ, rfl, rfl⟩⟩ := hc <;> dsimp only [Prod.fst_swap, Prod.snd_swap] at hx hy
    · exact ⟨a, ha, γ, ⟨hγ, by dsimp only; by_picture [hx, hy]⟩, congrArg _ (ite_eq_left hx)⟩
    · exact ⟨a, ha, γ, ⟨hγ, by dsimp only; by_picture [hx, hy]⟩,
        congrArg _ (ite_eq_right (hx.rotate.rotate.asymm ·.rotate.rotate))⟩
  · rintro ⟨a, ha, γ, ⟨hγ, (linked : Linked x y (γ • a).1 (γ • a).2)⟩, rfl⟩
    have mem := (Triangulation.sameArc_smul hγ a).mem_arcs (Triangulation.subset_arcs ha)
    generalize γ • a = c at linked mem
    unfold facing
    split_ifs with left
    · exact (ofChord_mem_across mem).2 (by by_picture [linked, left])
    · exact (ofChord_mem_across (Triangulation.swap_mem_arcs mem)).2
        (by dsimp only [Prod.fst_swap, Prod.snd_swap]; by_picture [linked, left])

end Strand

namespace Triangulation

open Strand

/-- The lifts of an arc system form a family of strands. -/
theorem IsArcSystem.isSideFamily (h : T.IsArcSystem A) (finite : A.Finite) : T.IsSideFamily (T.arcSides A) where
  range := by
    rintro _ ⟨c, -, rfl⟩ x
    unfold Strand.ofChord
    split_ifs <;> simp
  neg_mem := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, swap_mem_arcs hc, ofChord_swap⟩
  comp_mem := by
    rintro _ ⟨c, hc, rfl⟩ γ hγ
    exact ⟨_, (sameArc_smul (inv_mem hγ) c).mem_arcs hc,
      by rw [← ofChord_comp (preservesOrder_of_mem hγ), smul_inv_smul]⟩
  nested := by
    rintro _ ⟨⟨x, y⟩, hc, rfl⟩ _ ⟨⟨u, v⟩, hd, rfl⟩
    have ne := h.lifted.ne hc
    have ne' := h.lifted.ne hd
    have : Beyond u v x y ∨ Beyond x y u v ∨ Beyond u v y x ∨ Beyond y x u v := by
      by_picture [ne, ne', h.lifted.not_linked hc hd]
    rw [← ofChord_swap]
    exact this.imp (ofChord_le ne) (.imp (ofChord_le ne') (.imp (ofChord_le ne.symm) (ofChord_le ne')))
  finite x y :=
    (finite.biUnion fun a _ => (T.finite_crossers (x, y) a).image fun γ => Strand.ofChord (facing x (γ • a))).subset
      fun _ hs => let ⟨_, ha, mem⟩ := mem_across_arcSides.1 hs; Set.mem_biUnion ha mem

/-- We may count the lifts of the edge that cross one lift of the arc, or the other way round. -/
theorem crossings_eq_ncard_across {e : Fin T.size} (ne : a.1 ≠ a.2) (h : T.Over x y e) :
    T.crossings a.1 a.2 e = (across (T.arcSides {a}) x y).ncard := by
  rw [crossings_eq_arcInter h, arcInter_comm, show across (T.arcSides {a}) x y =
    (fun γ => Strand.ofChord (facing x (γ • a))) '' T.crossers (x, y) a from Set.ext fun _ => by
      simp only [mem_across_arcSides, Set.mem_singleton_iff, exists_eq_left]; rfl]
  refine (Set.InjOn.ncard_image fun γ hγ δ hδ eq => ?_).symm
  have ne' : γ a.1 ≠ γ a.2 := γ.injective.ne ne
  have same := (sameArc_smul hγ.1 a).symm.trans (sameArc_smul hδ.1 a)
  suffices eq : γ • a = δ • a from deck_ext hγ.1 hδ.1 ne (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  simp only [facing] at eq
  split_ifs at eq
  · exact eq_of_ofChord_eq ne' eq
  · exact (not_sameArc_swap (a := δ • a) (same.ne ne') (eq_of_ofChord_eq ne' eq ▸ same.symm)).elim
  · exact (not_sameArc_swap (a := γ • a) ne' ((eq_of_ofChord_eq ne'.symm eq).symm ▸ same)).elim
  · exact Prod.swap_injective (eq_of_ofChord_eq ne'.symm eq)

end Triangulation

end MappingClasses
