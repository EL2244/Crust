import RelationGap.Tower.Bottom
import RelationGap.Tower.CyclicCovers

/-!
# Howie's tower for a presentation

The three steps of the proof of Proposition 5.1, in the language of `Levels.lean`. The paper measures progress by the
vertices that are separated. We count the pairs of faces that are still glued, so no triangulation is needed.
-/

namespace RelationGap

open Subgroup

variable {S J : Type} {r : J → FreeGroup S}

namespace Tower

variable {w : FreeGroup S} {faces : Finset (Face r)} {H : Subgroup (FreeGroup S)}

/-- A derivation uses finitely many faces. -/
theorem exists_faces {x : FreeGroup S} (hx : x ∈ normalClosure (Set.range r)) :
    ∃ faces : Finset (Face r), ∀ K : Subgroup (FreeGroup S), (∀ d ∈ faces, d.loop ∈ K) → x ∈ K := by
  classical
  rw [normalClosure_eq_closure] at hx
  induction hx using closure_induction with
  | mem _ h =>
    obtain ⟨_, ⟨j, rfl⟩, g, rfl⟩ := h
    exact ⟨{⟨g, j⟩}, fun K h => h ⟨g, j⟩ (by simp)⟩
  | one => exact ⟨∅, fun K _ => K.one_mem⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨⟨s, hs⟩, t, ht⟩ := And.intro hx hy
    exact ⟨s ∪ t, fun K h => K.mul_mem (hs K fun d hd => h d (by simp [hd])) (ht K fun d hd => h d (by simp [hd]))⟩
  | inv _ _ hx => exact hx.imp fun _ hs K h => K.inv_mem (hs K h)

/-- The level has no infinite cyclic cover. -/
def CannotUnroll (faces : Finset (Face r)) (H : Subgroup (FreeGroup S)) : Prop :=
  ∀ φ, AdditiveOn H φ → (∀ d ∈ faces, φ d.loop = 0) → ∀ g ∈ H, φ g = 0

/-- **Steps 1 and 2: the tower has a top.** Take a level with as few gluings as possible, and trim it. The projective plane
lifts to any infinite cyclic cover, which cannot undo a gluing, and so the cover is trivial. -/
theorem exists_top (bottom : IsLevel w faces H)
    (disc : ∀ K : Subgroup (FreeGroup S), (∀ d ∈ faces, d.loop ∈ K) → w ^ 2 ∈ K) :
    ∃ top, IsLevel w faces top ∧ top.FG ∧ CannotUnroll faces top := by
  obtain ⟨H, level, fewest⟩ := (measure fun H => (gluings faces H).card).wf.has_min {H | IsLevel w faces H} ⟨H, bottom⟩
  have trimmed : IsLevel w faces (image w faces H) := IsLevel.trim level
  refine ⟨_, trimmed, image_fg, fun φ hφ lifts g hg => ?_⟩
  have hw : φ w = 0 := by
    have := (disc hφ.ker fun d hd => ⟨trimmed.loop_mem d hd, lifts d hd⟩).2
    rw [pow_two, hφ w trimmed.mem w trimmed.mem] at this
    omega
  have unrolled : IsLevel w faces hφ.ker := trimmed.unroll hφ lifts hw
  have same : gluings faces hφ.ker = gluings faces H :=
    Finset.eq_of_subset_of_card_le (gluings_mono fun _ h => IsLevel.image_le level subset_rfl h.1)
      (not_lt.1 (fewest _ unrolled))
  exact (unrolled.image_le same.ge hg).2

/-- **Step 3: the top has H₁ = 0.** A homomorphism θ to an abelian group that kills the faces is trivial. Since H is free, θ
lifts to a free abelian group. Since the level cannot be unrolled, the lift is determined by its values on the faces. Since
every 2-cochain is a coboundary, each value of the lift is then an integer combination of its values on the faces, and
those project to zero. -/
theorem IsLevel.hom_eq_one (h : IsLevel w faces H) (top : CannotUnroll faces H) {A : Type} [AddCommGroup A]
    (θ : H →* Multiplicative A) (hθ : ∀ d (hd : d ∈ faces), θ ⟨d.loop, h.loop_mem d hd⟩ = 1) (g : H) : θ g = 1 := by
  classical
  let sum : (A →₀ ℤ) →ₗ[ℤ] A := Finsupp.linearCombination ℤ id
  obtain ⟨Θ, additive, lift⟩ : ∃ Θ : FreeGroup S → A →₀ ℤ,
      (∀ x ∈ H, ∀ y ∈ H, Θ (x * y) = Θ x + Θ y) ∧ ∀ x : H, sum (Θ x) = (θ x).toAdd := by
    obtain ⟨Θ, hΘ⟩ := exists_lift_of_free (p := AddMonoidHom.toMultiplicative sum.toAddMonoidHom)
      (fun a => ⟨.ofAdd (.single a.toAdd 1), by simp [sum]⟩) θ
    refine ⟨fun x => if hx : x ∈ H then (Θ ⟨x, hx⟩).toAdd else 0, fun x hx y hy => ?_, fun x => by simp [← hΘ]⟩
    simp only [hx, hy, H.mul_mem hx hy, dite_eq_left]
    exact map_mul Θ ⟨x, hx⟩ ⟨y, hy⟩
  let cell := Quotient.mk ⟨_, glued_equivalence (r := r) H⟩
  obtain ⟨value, hvalue⟩ := exists_factor (s := faces) cell (f := fun d => Θ d.loop) fun d hd e he same => by
    have glued : Glued H d e := Quotient.exact same
    have := congrArg Θ glued.loop_mul
    rw [additive _ (h.loop_mem d hd) _ glued.2, additive _ glued.2 _ (h.loop_mem e he), add_comm] at this
    exact add_left_cancel this
  choose dual dual_additive hdual using fun c => h.coboundary (fun d => if cell d = c then 1 else 0)
    fun d _ e _ glued => by simp only [show cell d = cell e from Quotient.sound glued]
  have combination : Θ g = ∑ c ∈ faces.image cell, dual c g • value c := by
    ext a
    have := top (fun x => Θ x a - ∑ c ∈ faces.image cell, dual c x * value c a)
      (fun x hx y hy => by simp [additive x hx y hy, dual_additive _ x hx y hy, add_mul, Finset.sum_add_distrib]; ring)
      (fun d hd => by simp [hdual _ d hd, Finset.mem_image_of_mem cell hd, hvalue d hd]) g g.2
    simpa [sub_eq_zero] using this
  refine (lift g).symm.trans (?_ : _ = (0 : A))
  rw [combination, map_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
  simp [hvalue d hd, lift ⟨_, h.loop_mem d hd⟩, hθ d hd]

/-- So the image of the top level in the presented group is perfect. -/
theorem IsLevel.isPerfect (h : IsLevel w faces H) (top : CannotUnroll faces H) :
    Group.IsPerfect (H.map (PresentedGroup.mk (Set.range r))) := by
  set q := PresentedGroup.mk (Set.range r)
  refine ⟨(eq_top_iff' _).2 ((q.subgroupMap_surjective H).forall.2 fun g => Abelianization.ker_of (H.map q) ▸ ?_)⟩
  refine h.hom_eq_one top (A := Additive (Abelianization (H.map q))) (Abelianization.of.comp (q.subgroupMap H))
    (fun d hd => congrArg Abelianization.of (?_ : q.subgroupMap H _ = 1)) g
  ext
  simp [q, Face.loop, PresentedGroup.one_of_mem (Set.mem_range_self (f := r) _)]

end Tower

/-- **Proposition 5.1, for a presentation.** If the presentation complex has no nonzero 2-cycle modulo any prime, then every
element of order two lies in a finitely generated perfect subgroup. -/
theorem howie_for_presentations (h : IndependentModPrimes r) (g : PresentedGroup (Set.range r)) (hg : g ^ 2 = 1) :
    ∃ P : Subgroup (PresentedGroup (Set.range r)), P.FG ∧ Group.IsPerfect P ∧ g ∈ P := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
  obtain ⟨faces, disc⟩ := Tower.exists_faces (PresentedGroup.mk_eq_one_iff.1 ((map_pow _ w 2).trans hg))
  obtain ⟨top, level, fg, stops⟩ := Tower.exists_top (Tower.isLevel_bottom h w faces) disc
  exact ⟨_, fg_map fg _, level.isPerfect stops, w, level.mem, rfl⟩

end RelationGap
