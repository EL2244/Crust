import TestableCodes.TannerCode.Expansion

/-!
# Coverings expand too (Definition 3.3 and Lemma 3.4 (b))

The lists of errors that the windows see will form a covering of a large subset of `G`. We number the members of every
list, so all fibers are one set `Y`.
-/

noncomputable section

namespace TestableCodes
open Tanner

variable {F Y : Type} [Field F] {ν : ℕ} {θ : ℝ} {O : Set (G F ν)} {π : G F ν → G F ν → Y → Y} {p₀ p p' : G F ν × Y}

/-- A **covering** of `O`. The map `π g g'` carries the fiber at `g` to the fiber at `g'`. Inside one left `H`-coset,
these maps compose. -/
structure IsCovering (O : Set (G F ν)) (π : G F ν → G F ν → Y → Y) : Prop where
  refl : ∀ g ∈ O, ∀ y, π g g y = y
  trans : ∀ {k g g' g''}, g ∈ O → g' ∈ O → g'' ∈ O → (∃ x, g * heis k x = g') → (∃ x, g * heis k x = g'') →
    ∀ y, π g' g'' (π g g' y) = π g g'' y

variable (O π) in
/-- `p'` lies on the lifted line through `p` in the direction `i`. -/
structure OnLine (i : ZMod 3) (p p' : G F ν × Y) : Prop where
  mem : p'.1 ∈ O
  step : ∃ x, p.1 * u i x = p'.1
  map_eq : π p.1 p'.1 p.2 = p'.2

variable (O π) in
/-- The connected component of a point of the covering. -/
def component (p₀ : G F ν × Y) : Set (G F ν × Y) := {p | Relation.ReflTransGen (∃ i, OnLine O π i · ·) p₀ p}

theorem step_mem_component (hp : p ∈ component O π p₀) {i : ZMod 3} {x : F} (mem : p.1 * u i x ∈ O) :
    (p.1 * u i x, π p.1 (p.1 * u i x) p.2) ∈ component O π p₀ :=
  Relation.ReflTransGen.tail hp ⟨i, mem, ⟨x, rfl⟩, rfl⟩

theorem fst_mem_of_mem_component (h₀ : p₀.1 ∈ O) (hp : p ∈ component O π p₀) : p.1 ∈ O := by
  obtain _ | ⟨-, i, line⟩ := hp
  exacts [h₀, line.mem]

/-- A step in a direction other than `k` stays in a left coset of `Hₖ`. -/
theorem step_in_coset {i k : ZMod 3} (ne : i ≠ k) {g g' g'' : G F ν} (coset : ∃ x, g * heis k x = g')
    (step : ∃ x, g' * u i x = g'') : ∃ x, g * heis k x = g'' := by
  obtain ⟨x, rfl⟩ := coset
  obtain ⟨y, rfl⟩ := step
  obtain ⟨v, hv⟩ := exists_u_eq_heis (F := F) (ν := ν) ne
  exact ⟨_, by rw [mul_assoc, hv, heis_mul]⟩

namespace IsCovering
variable (C : IsCovering O π) {i : ZMod 3} {g g' g'' : G F ν}
include C

theorem trans_of_line (hg : g ∈ O) (hg' : g' ∈ O) (hg'' : g'' ∈ O) (step : ∃ x, g * u i x = g')
    (step' : ∃ x, g' * u i x = g'') (y : Y) : π g' g'' (π g g' y) = π g g'' y := by
  obtain ⟨k, ne⟩ := exists_ne i
  have coset := step_in_coset ne.symm (g := g) ⟨0, by simp⟩ step
  exact C.trans hg hg' hg'' coset (step_in_coset ne.symm coset step') y

theorem there_and_back {x : F} (hg : g ∈ O) (hx : g * u i x ∈ O) (y : Y) : π (g * u i x) g (π g (g * u i x) y) = y :=
  (C.trans_of_line hg hx hg ⟨x, rfl⟩ ⟨-x, by simp [u_neg]⟩ y).trans (C.refl g hg y)

/-- A component, as a covering in the sense of note 000203 on Tanner codes. -/
def toTanner (h₀ : p₀.1 ∈ O) : Twists.Covering (F := F) (m := 3 * ν) O (component O π p₀) :=
  have mem (p : component O π p₀) := fst_mem_of_mem_component h₀ p.2
  have line (i) := Twists.equivalence_sameCoset (F := F) (m := 3 * ν) i
  { base p := p.1.1
    Adj i p p' := OnLine O π i p p'
    base_mem := mem
    equivalence i :=
      { refl p := ⟨mem p, (line i).refl _, C.refl _ (mem p) _⟩
        symm {p p'} h := ⟨mem p, (line i).symm h.step, by
          rw [← h.map_eq, C.trans_of_line (mem p) h.mem (mem p) h.step ((line i).symm h.step), C.refl _ (mem p)]⟩
        trans {p _ _} h h' := ⟨h'.mem, (line i).trans h.step h'.step, by
          rw [← h'.map_eq, ← h.map_eq, C.trans_of_line (mem p) h.mem h'.mem h.step h'.step]⟩ }
    project h := h.step
    lift {i p g} hg step :=
      ⟨⟨(g, π p.1.1 g p.1.2), Relation.ReflTransGen.tail p.2 ⟨i, hg, step, rfl⟩⟩, ⟨hg, step, rfl⟩, rfl⟩
    closed {k p p'} walk same := by
      have sheet : (∃ x, p.1.1 * heis k x = p'.1.1) ∧ π p.1.1 p'.1.1 p.1.2 = p'.1.2 := by
        clear same
        induction walk with
        | refl => exact ⟨⟨0, by simp⟩, C.refl _ (mem p) _⟩
        | tail _ last ih =>
          obtain ⟨i, ne, h⟩ := last
          have coset := step_in_coset ne ih.1 h.step
          exact ⟨coset, by rw [← h.map_eq, ← ih.2, C.trans (mem _) (mem _) h.mem ih.1 coset]⟩
      replace same : p.1.1 = p'.1.1 := same
      exact Subtype.ext (Prod.ext same (by rw [← sheet.2, ← same, C.refl _ (mem p)])) }

theorem connected_toTanner (h₀ : p₀.1 ∈ O) : (C.toTanner h₀).Connected := by
  let Adj (p p') := ∃ i, (C.toTanner h₀).Adj i p p'
  have : Std.Symm Adj := ⟨fun _ _ => .imp fun i => ((C.toTanner h₀).equivalence i).symm⟩
  have joined (p) (hp : p ∈ component O π p₀) : Relation.ReflTransGen Adj ⟨p₀, .refl⟩ ⟨p, hp⟩ := by
    induction hp with
    | refl => exact .refl
    | tail _ last ih => exact ih.tail last
  exact fun p p' => (symm (joined p p.2)).trans (joined p' p'.2)

/-- **Lemma 3.4 (b).** A nonempty subset of a component that nearly fills every lifted line that it meets nearly fills
the component. -/
theorem large [Fintype F] [Alphabet F] [NeZero ν] [Finite Y] (hO : Saturated (1 / 100) O) (h₀ : p₀.1 ∈ O)
    {X : Set (G F ν × Y)} (inside : X ⊆ component O π p₀) (nonempty : X.Nonempty)
    (fills : ∀ p ∈ X, ∀ i, ((unif F).pr fun x => (p.1 * u i x, π p.1 (p.1 * u i x) p.2) ∉ X) ≤ θ) :
    (1 - 4 * θ) * (component O π p₀).ncard ≤ X.ncard := by
  have := Fintype.ofFinite (component O π p₀)
  have height : 2 ≤ 3 * ν := by have := NeZero.pos ν; omega
  obtain ⟨X, rfl⟩ : ∃ X' : Set (component O π p₀), Subtype.val '' X' = X :=
    Set.subset_range_iff_exists_image_eq.1 (inside.trans Subtype.range_coe.ge)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (C.toTanner h₀).large_of_nearlyFills hO.toTanner height (Alphabet.two_pow_le_card F (k := 8) (by omega)) le_rfl
    (C.connected_toTanner h₀) nonempty.of_image fun i p hp => ?_
  let line (x : F) : G F ν × Y := (p.1.1 * u i x, π p.1.1 (p.1.1 * u i x) p.1.2)
  have injective : line.Injective := fun x x' same =>
    Twists.u_injective (m := 3 * ν) (i := i) (by omega) (mul_left_cancel (G := G F ν) (congrArg Prod.fst same))
  have short : {p' : component O π p₀ | OnLine O π i p p'}.ncard ≤ Fintype.card F := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_eq_fintype_card,
      ← Set.ncard_range_of_injective injective]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨p', ⟨-, ⟨x, step⟩, map_eq⟩, rfl⟩
    exact ⟨x, Prod.ext step (by rw [← map_eq, ← step])⟩
  have many : {x | line x ∈ Subtype.val '' X}.ncard ≤ {p' : component O π p₀ | OnLine O π i p p' ∧ p' ∈ X}.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_image_of_injective _ injective]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨x, ⟨p', hp', same⟩, rfl⟩
    exact ⟨p', ⟨same ▸ ⟨same ▸ fst_mem_of_mem_component h₀ p'.2, ⟨x, rfl⟩, rfl⟩, hp'⟩, same⟩
  have dense := fills p ⟨p, hp, rfl⟩ i
  rw [Law.pr_not, sub_le_comm] at dense
  refine le_trans ?_ (Nat.cast_le.2 many)
  rw [ncard_eq_pr_mul {x | line x ∈ Subtype.val '' X}]
  exact mul_le_mul dense (Nat.cast_le.2 short) (Nat.cast_nonneg _) (Law.pr_nonneg ..)

end IsCovering

end TestableCodes
