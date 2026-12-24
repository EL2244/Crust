import BraidConjugacy.Leaf.Survey
import BraidConjugacy.Braids.CompareFrames

/-!
# The tubes of a tuple with a pseudo-Anosov member

Let a tuple generate a group that contains, up to turns, a braid `g` that stretches. The images of any essential loop
under the group fill the core of `g` and all its images, and those of a loop in the core fill nothing else. The list of
`g` has a loop in the core. So among the frames of the loops on the list, one with the fewest tubes has canonical tubes.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity Finset

variable {n : ℕ} {fs fs' : List Word} {g g' : Word} {c c' : LoopCode} {φ γ p : Braid} {t : ℤ}

/-- The group that the tuple generates contains `g` up to turns, and `g` stretches. -/
structure StretchingMember (n : ℕ) (fs : List Word) (g : Word) : Prop where
  two_le : 2 ≤ n
  tuple : ∀ f ∈ fs, OnStrands 0 n f
  onStrands : OnStrands 0 n g
  stretches : Stretches n (braid g)
  mem : ∃ j : ℤ, ∃ γ ∈ generated fs, braid g = turn n ^ j * γ

theorem StretchingMember.mem_Br (h : StretchingMember n fs g) (hγ : γ ∈ generated fs) : γ ∈ Br 0 n :=
  generated_le h.tuple hγ

/-- The braids that fix the core of `g` and all its images. -/
def insideCores (n : ℕ) (fs : List Word) (g : Word) : Subgroup Braid :=
  fixing n (orbitOf (generated fs) (core n (braid g)))

theorem mem_insideCores : p ∈ insideCores n fs g ↔
    p ∈ Br 0 n ∧ ∀ γ ∈ generated fs, ∀ x ∈ core n (braid g), p • γ • x = γ • x :=
  mem_fixing.trans <| and_congr_right fun _ =>
    ⟨fun h γ hγ x hx => h _ ⟨γ, hγ, x, hx, rfl⟩, by rintro h _ ⟨γ, hγ, x, hx, rfl⟩; exact h γ hγ x hx⟩

theorem StretchingMember.mem_inside (h : StretchingMember n fs g) (hc : Essential n (loop c)) :
    p ∈ (orbitFrame n fs [c]).inside n ↔ p ∈ Br 0 n ∧ ∀ γ ∈ generated fs, p • γ • loop c = γ • loop c := by
  rw [inside_orbitFrame h.tuple (by simpa using hc.toIsLoop), mem_fixing]
  refine and_congr_right fun _ => ⟨fun h γ hγ => h _ ⟨γ, hγ, _, ⟨c, by simp, rfl⟩, rfl⟩, ?_⟩
  rintro h _ ⟨γ, hγ, _, ⟨d, hd, rfl⟩, rfl⟩
  exact List.mem_singleton.1 hd ▸ h γ hγ

/-- The images of any essential loop fill at least the images of the core. -/
theorem StretchingMember.inside_le (h : StretchingMember n fs g) (hc : Essential n (loop c)) :
    (orbitFrame n fs [c]).inside n ≤ insideCores n fs g := fun p hp => by
  obtain ⟨mem, fixes⟩ := (h.mem_inside hc).1 hp
  obtain ⟨j, δ, hδ, e⟩ := h.mem
  refine mem_insideCores.2 ⟨mem, fun γ hγ x hx => ?_⟩
  have conj : γ⁻¹ * p * γ ∈ Br 0 n := mul_mem (mul_mem (inv_mem (h.mem_Br hγ)) mem) (h.mem_Br hγ)
  have := hx _ conj _ hc fun k => by
    rw [e, ((commute_turn (h.mem_Br hδ)).zpow_left j).mul_zpow, ← zpow_mul, mul_smul (turn n ^ _),
      ← turns_smul_comm conj, smul_left_cancel_iff]
    simpa only [mul_smul, inv_smul_eq_iff] using fixes _ (mul_mem hγ (zpow_mem hδ k))
  simpa only [mul_smul, inv_smul_eq_iff] using this

/-- The images of a loop in the core fill exactly the images of the core. -/
theorem StretchingMember.inside_eq (h : StretchingMember n fs g) (hc : Essential n (loop c))
    (mem : loop c ∈ core n (braid g)) : (orbitFrame n fs [c]).inside n = insideCores n fs g :=
  le_antisymm (h.inside_le hc) fun _ hp =>
    (h.mem_inside hc).2 ((mem_insideCores.1 hp).imp_right fun h γ hγ => h γ hγ _ mem)

/-- The frames of the loops on the list of `g`. -/
def surveyFrames (n : ℕ) (fs : List Word) (g : Word) : List Frame := (survey n g).map fun c => orbitFrame n fs [c]

/-- One of them with the fewest tubes. -/
def coreFrame (n : ℕ) (fs : List Word) (g : Word) : Frame :=
  ((surveyFrames n fs g).find? fun T => (surveyFrames n fs g).all fun T' => #T.2 ≤ #T'.2).getD ([], ∅)

@[polytime] theorem polyTime_surveyFrames : PolyTime fun p : ℕ × List Word × Word => surveyFrames p.1 p.2.1 p.2.2 := by
  polytime

@[polytime] theorem polyTime_coreFrame : PolyTime fun p : ℕ × List Word × Word => coreFrame p.1 p.2.1 p.2.2 := by
  polytime

/-- **The frame with the fewest tubes is canonical:** a braid acts inside its tubes exactly when it fixes the images of
the core. There are at least two tubes. -/
theorem StretchingMember.coreFrame_spec (h : StretchingMember n fs g) :
    (coreFrame n fs g).Valid n ∧ (coreFrame n fs g).inside n = insideCores n fs g ∧ 2 < #(coreFrame n fs g).2 := by
  have ess {c : LoopCode} := essential_of_mem_survey (c := c) h.two_le h.onStrands
  have valid {c : LoopCode} (hc : c ∈ survey n g) : (orbitFrame n fs [c]).Valid n :=
    valid_orbitFrame h.tuple (by simpa using (ess hc).toIsLoop)
  obtain ⟨c₀, h₀, core₀, -⟩ := surveys_match h.two_le h.onStrands h.onStrands h.stretches (one_mem _) (by simp)
  obtain ⟨c, hc, e, fewest⟩ : ∃ c ∈ survey n g, coreFrame n fs g = orbitFrame n fs [c] ∧
      #(orbitFrame n fs [c]).2 ≤ #(orbitFrame n fs [c₀]).2 := by
    have mem₀ : orbitFrame n fs [c₀] ∈ surveyFrames n fs g := List.mem_map.2 ⟨c₀, h₀, rfl⟩
    unfold coreFrame
    generalize found : List.find? _ _ = o
    cases o with
    | some T =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
      have least := List.find?_some found
      exact ⟨c, hc, rfl, by simpa using List.all_eq_true.1 least _ mem₀⟩
    | none =>
      obtain ⟨T, hT, least⟩ :=
        Set.exists_min_image {T | T ∈ surveyFrames n fs g} (fun T => #T.2) (List.finite_toSet _) ⟨_, mem₀⟩
      exact absurd (List.all_eq_true.2 fun T' hT' => decide_eq_true (least T' hT')) (List.find?_eq_none.1 found T hT)
  have eq₀ := h.inside_eq (ess h₀) core₀
  rw [e]
  refine ⟨valid hc, ((valid hc).inside_eq_of_card_le (valid h₀) (eq₀ ▸ h.inside_le (ess hc)) fewest).trans eq₀, ?_⟩
  -- With only one tube, a turn would be inside it and so fix an essential loop.
  by_contra few
  have cuts : {0, n} = (orbitFrame n fs [c]).2 := eq_of_subset_of_card_le
    (by simp [insert_subset_iff, (valid hc).zero_mem, (valid hc).last_mem])
    (by rw [card_pair (by have := h.two_le; omega)]; omega)
  have inside : turn n ∈ (orbitFrame n fs [c]).inside n := Frame.mem_inside.2 ⟨turn_mem n, by
    simp [← cuts, smul_around (valid hc).onStrands.mem, smul_around (turn_mem n)]⟩
  exact (ess hc).lt_turn.ne' (by simpa using ((h.mem_inside (ess hc)).1 inside).2 1 (one_mem _))

/-- A braid that conjugates one group into another, and `g` to `g'`, respects these subgroups. -/
theorem conj_mem_insideCores (hφ : φ ∈ Br 0 n) (conj : ∀ γ ∈ generated fs, φ * γ * φ⁻¹ ∈ generated fs')
    (cores : ∀ x ∈ core n (braid g), ∃ γ ∈ generated fs', ∃ y ∈ core n (braid g'), φ • x = γ • y)
    (hp : p ∈ insideCores n fs' g') : φ⁻¹ * p * φ ∈ insideCores n fs g := by
  rw [mem_insideCores] at hp ⊢
  refine ⟨mul_mem (mul_mem (inv_mem hφ) hp.1) hφ, fun γ hγ x hx => ?_⟩
  obtain ⟨δ, hδ, y, hy, e⟩ := cores x hx
  simpa only [mul_smul, ← e, inv_smul_smul, inv_smul_eq_iff] using hp.2 _ (mul_mem (conj γ hγ) hδ) y hy

/-- The tuple permutes the tubes. -/
theorem StretchingMember.mem_preserving (h : StretchingMember n fs g) (hγ : γ ∈ generated fs) :
    γ ∈ (coreFrame n fs g).preserving n := by
  have key {γ p : Braid} (hγ : γ ∈ generated fs) : p ∈ insideCores n fs g → γ⁻¹ * p * γ ∈ insideCores n fs g :=
    conj_mem_insideCores (h.mem_Br hγ) (fun δ hδ => mul_mem (mul_mem hγ hδ) (inv_mem hγ))
      fun x hx => ⟨γ, hγ, x, hx, rfl⟩
  rw [Frame.mem_preserving, Frame.mapsTubes_iff, h.coreFrame_spec.2.1]
  exact ⟨h.mem_Br hγ, fun p hp => by simpa using key (inv_mem hγ) hp, fun p => key hγ⟩

/-- Every conjugator takes the tubes of one tuple to those of the other. -/
theorem StretchingMember.mapsTubes (h : StretchingMember n fs g) (h' : StretchingMember n fs' g') (hφ : φ ∈ Br 0 n)
    (conj : ∀ γ, φ * γ * φ⁻¹ ∈ generated fs' ↔ γ ∈ generated fs) (hg : φ * braid g * φ⁻¹ = braid g') :
    Frame.MapsTubes n φ (coreFrame n fs g) (coreFrame n fs' g') := by
  rw [Frame.mapsTubes_iff, h.coreFrame_spec.2.1, h'.coreFrame_spec.2.1]
  refine ⟨hφ, fun p hp => ?_, fun p => conj_mem_insideCores hφ (fun γ => (conj γ).2)
    fun x hx => ⟨1, one_mem _, _, hg ▸ smul_mem_core_conj hφ hx, by simp⟩⟩
  simpa using conj_mem_insideCores (fs := fs') (g := g') (inv_mem hφ) (fun γ hγ => (conj _).1 (by simpa [mul_assoc]))
    (fun x hx => ⟨1, one_mem _, φ⁻¹ • x,
      by simpa [← hg, mul_assoc] using smul_mem_core_conj (inv_mem hφ) hx, by simp⟩) hp

/-! ## One loop and its image are enough -/

/-- The braid that takes the frame of `c` to the frame of `c'`. -/
def lineUp (n : ℕ) (fs fs' : List Word) (c c' : LoopCode) : Word :=
  (orbitFrame n fs' [c']).1 ++ invRev (orbitFrame n fs [c]).1

/-- **If a conjugator takes a loop `c` of the core to `c'`, then `lineUp` agrees with it outside the tubes.** -/
theorem StretchingMember.lineUp_spec (h : StretchingMember n fs g) (tuple' : ∀ f ∈ fs', OnStrands 0 n f)
    (hc : Essential n (loop c)) (mem : loop c ∈ core n (braid g)) (hφ : φ ∈ Br 0 n)
    (conj : fs'.map braid = fs.map fun f => φ * braid f * φ⁻¹) (image : loop c' = φ • loop c) :
    OnStrands 0 n (lineUp n fs fs' c c') ∧ (braid (lineUp n fs fs' c c'))⁻¹ * φ ∈ insideCores n fs g := by
  have loops : ∀ d ∈ [c], IsLoop n (loop d) := by simpa using hc.toIsLoop
  have carries := carries_orbitFrame (L' := [c']) h.tuple loops hφ conj (by simpa using image)
  have on : OnStrands 0 n (lineUp n fs fs' c c') := onStrands_append.2
    ⟨(valid_orbitFrame tuple' (by simpa [image] using (hc.smul hφ).toIsLoop)).onStrands,
      onStrands_invRev.2 (valid_orbitFrame h.tuple loops).onStrands⟩
  refine ⟨on, h.inside_eq hc mem ▸ Frame.mem_inside.2 ⟨mul_mem (inv_mem on.mem) hφ, fun k hk => ?_⟩⟩
  rw [mul_smul, carries.loops k hk]
  simp [lineUp, mul_smul]

/-- For a single braid, a loop and its image up to iterations give the conjugator on the core, up to iterations. -/
theorem Stretches.lineUp_spec (stretches : Stretches n (braid g)) (hn : 2 ≤ n) (hg : OnStrands 0 n g)
    (hg' : OnStrands 0 n g') (hc : Essential n (loop c)) (mem : loop c ∈ core n (braid g)) (hφ : φ ∈ Br 0 n)
    (conj : φ * braid g * φ⁻¹ = braid g') (image : loop c' = φ • braid g ^ t • loop c) :
    OnStrands 0 n (lineUp n [g] [g'] c c') ∧
      ∀ x ∈ core n (braid g), ((braid (lineUp n [g] [g'] c c'))⁻¹ * φ) • x = braid g ^ (-t) • x := by
  have single : StretchingMember n [g] g :=
    ⟨hn, by simpa using hg, hg, stretches, 0, _, Subgroup.subset_closure ⟨g, by simp, rfl⟩, by simp⟩
  have conj' : φ * braid g ^ t * braid g * (φ * braid g ^ t)⁻¹ = braid g' := by
    rw [mul_assoc φ, ((Commute.refl (braid g)).zpow_left t).eq, ← conj]
    simp [mul_assoc]
  obtain ⟨on, inside⟩ := single.lineUp_spec (fs' := [g']) (c' := c') (by simpa using hg') hc mem
    (mul_mem hφ (zpow_mem hg.mem t)) (by simp only [List.map, conj']) (by rwa [mul_smul])
  refine ⟨on, fun x hx => ?_⟩
  simpa only [one_smul, mul_smul, zpow_neg, smul_inv_smul] using
    (mem_insideCores.1 inside).2 1 (one_mem _) _ (zpow_smul_mem_core hg.mem hx (-t))

end BraidConjugacy
