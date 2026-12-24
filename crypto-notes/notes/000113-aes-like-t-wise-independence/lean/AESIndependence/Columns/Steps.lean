import AESIndependence.Columns.Orientation
import AESIndependence.Columns.Visits
import AESIndependence.Columns.Words
import AESIndependence.Angles.CommutingFamilies

/-!
# The steps of the rook's tour

Step 4 of Lemma 9.3. At each visit, a step adds a random affine function of the words on the edges that leave to the
words on the edges that enter. Together the steps generate the affine group. Two of them commute unless their visits
share an edge, and then they are the two steps of the toy.
-/

noncomputable section
namespace AESIndependence.Columns
open Equiv Relation Finset
open Block (words words_disjoint words_within)

variable {V W P C I : Type} [AddCommGroup V] [AddCommGroup W] {ends : Bool → P → I}

namespace Orientation

variable (o : Orientation ends) (e : V ≃+ (P → W))

/-- The edges of the visit `u` on the side `s` that point to the side `t`. -/
def edges (s : Bool) (u : I) (t : Bool) : Set P := {p | ends s p = u ∧ o.side p = t}

theorem edges_disjoint {s s' t t' : Bool} {u u' : I} (ne : t ≠ t') : ∀ p ∈ o.edges s u t, p ∉ o.edges s' u' t' :=
  fun _ h h' => ne (h.2.symm.trans h'.2)

/-- The paper's `X_u`, for the visit `u` on the side `s`. -/
def step (s : Bool) (u : I) : Subgroup (Perm V) := affineShears (words e (o.edges s u s)) (words e (o.edges s u !s))

theorem step_commutes {s s' : Bool} {u u' : I} (far : ¬∃ p, ends s p = u ∧ ends s' p = u') :
    Commutes (o.step e s u) (o.step e s' u') :=
  commute_shears (words_disjoint e fun p h h' => far ⟨p, h'.1, h.1⟩).ignores_affine
    (words_disjoint e fun p h h' => far ⟨p, h.1, h'.1⟩).ignores_affine

variable [Module (ZMod 2) V] [Fintype V]

/-- All the edges between two visits point the same way, so only one of the two steps reads what the other writes. -/
theorem cosLE_step [Module (ZMod 2) W] [Fintype W] (u v : I) :
    CosLE (o.step e true u ⊔ o.step e false v) (o.step e true u) (o.step e false v) (√(Fintype.card W))⁻¹ := by
  by_cases h : ∃ p ∈ o.edges true u true, p ∈ o.edges false v true
  · obtain ⟨p, hu, hv⟩ := h
    refine (cosLE_words_words e (o.edges_disjoint (by decide)) (o.edges_disjoint (by decide)) fun q hv' hu' => ?_).swap
    have same := o.parallel p q (Bool.forall_bool.2 ⟨hv.1.trans hv'.1.symm, hu.1.trans hu'.1.symm⟩)
    exact Bool.noConfusion (hv.2.symm.trans (same.trans hv'.2))
  · exact cosLE_words_words e (o.edges_disjoint (by decide)) (o.edges_disjoint (by decide)) fun p hu hv => h ⟨p, hu, hv⟩

theorem steps_generate [Fintype P] [Nonempty P] [Nontrivial W] :
    (⨆ u, o.step e true u) ⊔ ⨆ u, o.step e false u = affineGroup V := by
  classical
  refine le_antisymm (sup_le (iSup_le fun _ => affineShears_le_affineGroup _ _)
    (iSup_le fun _ => affineShears_le_affineGroup _ _)) ?_
  have has (s : Bool) (u : I) : o.step e s u ≤ (⨆ u, o.step e true u) ⊔ ⨆ u, o.step e false u := by
    cases s
    exacts [(le_iSup _ u).trans le_sup_right, (le_iSup _ u).trans le_sup_left]
  generalize (⨆ u, o.step e true u) ⊔ ⨆ u, o.step e false u = H at has
  have feeds {p q : P} (next : o.side q = (!o.side p) ∧ ends (o.side p) q = ends (o.side p) p) :
      Feeds H (words e {p}).part (words e {q}).part :=
    (feeds_of_le (words_disjoint e (o.edges_disjoint (by simp)))
      ((linearShears_le_affineShears _ _).trans (has (o.side p) (ends (o.side p) p)))).within
      (words_within e (Set.singleton_subset_iff.2 ⟨rfl, rfl⟩))
      (words_within e (Set.singleton_subset_iff.2 next.symm))
  have linear : linearGroup V ≤ H := linearGroup_le (isPartition_words e) fun p q => by
    induction o.walk p q with
    | single h => exact .single (feeds h)
    | tail _ h ih => exact ih.tail (feeds h)
  obtain ⟨⟨p⟩, w, hw⟩ := ‹Nonempty P›, exists_ne (0 : W)
  exact affineGroup_le linear (fun zero => hw (congrFun ((Block.incl_eq_zero _).1 zero) ⟨p, rfl, rfl⟩))
    (has (o.side p) (ends (o.side p) p) (addKey_mem_affineShears _ fun _ => w))

end Orientation

/-- **Lemma 9.3, step 4.** Each step has at most `d` neighbours, so the cosine between all the steps on one side and all
those on the other is at most `d` times that of the toy. -/
theorem Visits.cosLE_steps [Module (ZMod 2) V] [Fintype V] [Module (ZMod 2) W] [Fintype W] [Nontrivial W] [Fintype P]
    [Nonempty P] {col : Bool → P → C} {d : ℕ} (visits : Visits col d) (o : Orientation visits.ends) (e : V ≃+ (P → W)) :
    CosLE (affineGroup V) (⨆ u, o.step e true u) (⨆ u, o.step e false u) (d * (√(Fintype.card W))⁻¹) := by
  classical
  have few (s s' : Bool) (u : visits.I) (N : Finset visits.I)
      (adjacent : ∀ v ∈ N, ∃ p, visits.ends s p = u ∧ visits.ends s' p = v) : #N ≤ d := by
    obtain ⟨B, size, all⟩ := visits.small s u
    exact (card_le_card (t := B.image (visits.ends s')) fun v hv =>
      mem_image.2 ((adjacent v hv).imp fun p h => ⟨all p h.1, h.2⟩)).trans (card_image_le.trans size)
  have same_side (s : Bool) (u u' : visits.I) (ne : u ≠ u') : Commutes (o.step e s u) (o.step e s u') :=
    o.step_commutes e fun ⟨_, h, h'⟩ => ne (h.symm.trans h')
  rw [← o.steps_generate e]
  exact .of_commuting_families (adj := fun u v => ∃ p, visits.ends true p = u ∧ visits.ends false p = v) (by positivity)
    (same_side true) (same_side false) (fun _ _ => o.step_commutes e) (fun u v _ => o.cosLE_step e u v)
    (fun u => few true false u _ fun v hv => (mem_filter.1 hv).2)
    (fun v => few false true v _ fun u hu => (mem_filter.1 hu).2.imp fun _ => And.symm)

end AESIndependence.Columns
