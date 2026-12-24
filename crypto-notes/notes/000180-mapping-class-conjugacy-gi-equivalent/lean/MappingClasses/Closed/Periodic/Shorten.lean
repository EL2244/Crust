import MappingClasses.Closed.Periodic.Calculus
import MappingClasses.Closed.Periodic.Shorten.Central

/-!
# A preimage of small weight

This is Step 2 of Lemma 8.14. The *probes* are the edges of the triangulation and their flips. They fill the closed
surface (`Shorten/Probes`), so a given curve crosses one of them. We push such a crossing to the puncture, and then push
along the probe until the arc begins next to another probe. Its weight is then at most a polynomial multiple of its
intersection numbers with the probes, however large it was before (`Shorten/Central`).

The paper finds the exponent of the push by Ivanov's inequality (Fact 8.13). We read it off the order of the circle.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

namespace Lines

/-- The list of the probes. -/
def probes (T : Triangulation) : List T.Circle :=
  T.edges.map (fun c => pointOf T c) ++ T.edges.map fun c => pointOf T (flipped c.1 c.2)

section
variable {T : Triangulation} [T.IsClosed] {y : T.Circle}

theorem mem_probes : y ∈ probes T ↔ IsProbe y := by
  simp only [probes, edges, List.mem_append, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
  constructor
  · rintro (⟨i, lt, rfl⟩ | ⟨i, lt, rfl⟩) <;> have edge := (T.over_edge ⟨i, lt⟩).farey
    exacts [⟨_, _, edge, .inl (pointOf_eq (isArc_of_farey edge))⟩, ⟨_, _, edge, .inr (pointOf_eq (isArc_flipped edge))⟩]
  rintro ⟨p, q, h, eq⟩
  have edge := (T.over_edge (T.under p q)).farey
  obtain ⟨γ, hγ, h₁, h₂⟩ := (T.over_edge _).exists_deck (T.over_under h)
  refine eq.imp (fun eq => ⟨_, (T.under p q).2, ?_⟩) fun eq => ⟨_, (T.under p q).2, ?_⟩
  · rw [eq, pointOf_eq (isArc_of_farey edge)]
    exact SameArc.point_eq ⟨γ, hγ, h₁, h₂⟩
  · rw [eq, pointOf_eq (isArc_flipped edge)]
    exact SameArc.point_eq ⟨γ, hγ, (modular.apex_apply (deck_le_modular hγ) edge).symm.trans (congrArg₂ apex h₁ h₂),
      (modular.apex_apply (deck_le_modular hγ) edge.symm).symm.trans (congrArg₂ apex h₂ h₁)⟩

/-- Every curve crosses a probe. -/
theorem exists_probe_inter_pos (x : T.Circle) : ∃ d ∈ probes T, 0 < x.inter d := by
  obtain ⟨d, probe, w, mem, t⟩ := exists_probe_transverse x
  exact ⟨d, mem_probes.2 probe, inter_comm d x ▸ inter_pos (crossing_spec d x).1 ((crossing_spec d x).2 w mem t)⟩

open Classical in
/-- A preimage of the same curve whose weight is not much larger than its intersection numbers demand. -/
def shorten (x : T.Circle) : T.Circle :=
  let ℓ := ((probes T).filter fun ℓ => (crossing ℓ x).Follows ℓ).headD x
  let r := ((probes T).filter fun r => r.Follows ℓ).headD x
  slide ℓ (align ℓ (crossing ℓ x) r) (crossing ℓ x)

theorem shorten_mem_walls (x : T.Circle) : shorten x ∈ x.walls := slide_mem_walls _ _ (crossing_spec _ x).1

/-- The new arc crosses a probe at the puncture, and begins near another. -/
theorem exists_within_shorten (x : T.Circle) :
    ∃ ℓ r, IsProbe ℓ ∧ IsProbe r ∧ (shorten x).Follows ℓ ∧ Within ℓ r (shorten x) := by
  classical
  have first {P : T.Circle → Prop} {y : T.Circle} (probe : IsProbe y) (h : P y) :
      IsProbe (((probes T).filter fun y => P y).headD x) ∧ P (((probes T).filter fun y => P y).headD x) := by
    have mem {L : List T.Circle} (h : y ∈ L) : L.headD x ∈ L := by cases L <;> simp_all
    exact (List.mem_filter.1 (mem (List.mem_filter.2 ⟨mem_probes.2 probe, decide_eq_true h⟩))).imp mem_probes.1
      of_decide_eq_true
  unfold shorten
  extract_lets ℓ r
  obtain ⟨d, probe, w, mem, t⟩ := exists_probe_transverse x
  have ⟨hℓ, follows⟩ : IsProbe ℓ ∧ (crossing ℓ x).Follows ℓ :=
    first (P := fun ℓ => (crossing ℓ x).Follows ℓ) probe ((crossing_spec d x).2 w mem t)
  obtain ⟨z, probe, across⟩ := hℓ.exists_follows
  have ⟨hr, left⟩ : IsProbe r ∧ r.Follows ℓ := first (P := fun r => r.Follows ℓ) probe across
  obtain ⟨upper, lower⟩ := align_spec follows.1 left.1
  exact ⟨ℓ, r, hℓ, hr, slide_follows _ follows,
    within_of_between (slide_side _ follows.1) (by rwa [slide_slide, add_comm]) upper⟩

/-- Step 2 of **Lemma 8.14.** The intersection numbers with the probes bound the weight of the new arc. -/
theorem weight_shorten_le {x : T.Circle} {n : ℕ} (few : ∀ d ∈ probes T, x.inter d < n) :
    weight (shorten x).chord.1 (shorten x).chord.2 ≤ 1162 * T.size ^ 3 * n := by
  classical
  obtain ⟨ℓ, r, hℓ, hr, follows, W⟩ := exists_within_shorten x
  obtain ⟨S, card, central⟩ := exists_finset_central (c := shorten x) (F := (probes T).toFinset) (n := n)
    (by simp [mem_probes]) fun y hy => (inter_eq_of_mem_walls (shorten_mem_walls x)).trans_le
      (few y (by simpa using hy)).le
  have short : (probes T).toFinset.card ≤ T.size + T.size := (List.toFinset_card_le _).trans (by simp [probes, edges])
  have pos : 1 ≤ n := Nat.one_le_of_lt (few ℓ (mem_probes.2 hℓ))
  have one : 1 ≤ T.size := T.size_pos
  generalize (probes T).toFinset.card = k at card short
  calc _ ≤ T.size * (4 * S.card + 2) := weight_le_of_central hℓ hr follows W central
    _ ≤ T.size * (4 * (k * 1 * 1 + 2 * (k * k * (n * 36))) + 2 * 1 * 1 * 1) := by
      simpa using Nat.mul_le_mul_left _ (by omega)
    _ ≤ T.size * (4 * ((T.size + T.size) * T.size * n + 2 * ((T.size + T.size) * (T.size + T.size) * (n * 36))) +
        2 * T.size * T.size * n) := by gcongr
    _ = _ := by ring

end

variable {A : Type} {e : A → Tree} {T : A → Triangulation} [∀ a, (T a).IsClosed] {x : ∀ a, (T a).Circle} {H : A → ℕ}

@[ptime] theorem ptime_probes (hT : PTime e T) : PTime e fun a => probes (T a) := by unfold probes; polytime

@[ptime] theorem ptime_shorten (hT : PTime e T) (hx : PTime e x) : PTime e fun a => shorten (x a) := by
  unfold shorten; polytime

/-- So they bound the length of its code. -/
theorem smallIf_shorten (hT : PTime e T) (hH : PBound e H) : SmallIf e fun a (y : (T a).Circle) =>
    ∃ x : (T a).Circle, (∀ d ∈ probes (T a), x.inter d < 2 ^ H a) ∧ y = shorten x := by
  obtain ⟨b, hb, le⟩ := smallIf_tidyArc hT
    ((PTime.pbound (by polytime : PTime e fun a => 1162 * (T a).size ^ 3)).add hH)
  refine ⟨b, hb, ?_⟩
  rintro a _ ⟨x, few, rfl⟩
  refine le a (arcOf (shorten x)) ⟨_, (weight_shorten_le few).trans_lt ?_, by rw [arcOf]⟩
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)

end Lines

end MappingClasses
