import TestableCodes.TannerCode.Covering

/-!
# A section over a saturated set extends (Lemma 6.5, Step 1)

The section lies in one component of the covering, and by expansion it makes up more than half of it. But if the
component had two points in one fiber, then it would have two in every fiber. So the component is itself a section.
-/

namespace TestableCodes

variable {F Y : Type} [Field F] {ν : ℕ} {O O' : Set (G F ν)} {π : G F ν → G F ν → Y → Y} {f f' : G F ν → Y}
  {g g' : G F ν}

/-- Two elements are **adjacent** if a step on the right leads from one to the other. -/
def Adjacent (g g' : G F ν) : Prop := ∃ i x, g * u i x = g'

theorem adjacent_step (g : G F ν) (i : ZMod 3) (x : F) : Adjacent g (g * u i x) := ⟨i, x, rfl⟩

theorem Adjacent.mul_left (adjacent : Adjacent g g') (h : G F ν) : Adjacent (h * g) (h * g') := by
  obtain ⟨i, x, rfl⟩ := adjacent
  exact ⟨i, x, mul_assoc ..⟩

/-- A **section** over `O` picks a point in each fiber, and follows the maps `π` between adjacent elements. -/
def IsSection (O : Set (G F ν)) (π : G F ν → G F ν → Y → Y) (f : G F ν → Y) : Prop :=
  ∀ ⦃g g'⦄, g ∈ O → g' ∈ O → Adjacent g g' → π g g' (f g) = f g'

variable [Fintype F] [Alphabet F] [NeZero ν]

/-- A saturated set is connected. So a section is determined by one of its values, -/
theorem IsSection.eq_of_eq (hf : IsSection O π f) (hf' : IsSection O π f') (hO : Saturated (1 / 100) O) (hg : g ∈ O)
    (same : f g = f' g) (hg' : g' ∈ O) : f g' = f' g' := by
  refine hO.induction (P := fun g => f g = f' g) (fun a i x ha hx ih => ?_) hg same hg'
  rw [← hf ha hx (adjacent_step ..), ← hf' ha hx (adjacent_step ..), ih]

/-- and it lies in one component. -/
theorem IsSection.mem_component (hf : IsSection O' π f) (hO' : Saturated (1 / 100) O') (subset : O' ⊆ O) (hg : g ∈ O')
    (hg' : g' ∈ O') : (g', f g') ∈ component O π (g, f g) := by
  refine hO'.induction (P := fun a => (a, f a) ∈ component O π (g, f g)) (fun a i x ha hx ih => ?_) hg .refl hg'
  rw [← hf ha hx (adjacent_step ..)]
  exact step_mem_component ih (subset hx)

namespace IsCovering
variable [Finite Y] (C : IsCovering O π) (hO : Saturated (1 / 100) O)
include C hO

/-- A component with two points in one fiber has two in every fiber. -/
theorem two_mul_le_component {p₀ : G F ν × Y} {y y' : Y} (hg : g ∈ O) (ne : y ≠ y') (hy : (g, y) ∈ component O π p₀)
    (hy' : (g, y') ∈ component O π p₀) : 2 * O.ncard ≤ (component O π p₀).ncard := by
  let TwoAbove (g : G F ν) := ∃ y : Bool → Y, y.Injective ∧ ∀ b, (g, y b) ∈ component O π p₀
  have start : TwoAbove g :=
    ⟨fun b => if b then y else y', by simp [Function.Injective, ne, ne.symm], by simp [hy, hy']⟩
  have everywhere (a : O) : TwoAbove a := by
    refine hO.induction (fun a i x ha hx ⟨y, distinct, mem⟩ => ?_) hg start a.2
    exact ⟨π a (a * u i x) ∘ y, (Function.LeftInverse.injective (C.there_and_back ha hx)).comp distinct,
      fun b => step_mem_component (mem b) hx⟩
  choose y distinct mem using everywhere
  have injective : Function.Injective fun ((b, a) : Bool × O) => (⟨_, mem a b⟩ : component O π p₀) := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ same
    obtain ⟨rfl, fiber⟩ : a = a' ∧ y a b = y a' b' := by simpa [Subtype.ext_iff] using same
    rw [distinct a fiber]
  simpa [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ injective

variable (hO' : Saturated (1 / 100) O') (subset : O' ⊆ O)
include hO' subset

/-- A section over a saturated set nearly fills each lifted line that it meets, and hence its component. -/
theorem component_le (hf : IsSection O' π f) (hg : g ∈ O') :
    (1 - 4 * (1 / 100) : ℝ) * (component O π (g, f g)).ncard ≤ O.ncard := by
  let graph := (fun a => (a, f a)) '' O'
  have inside : graph ⊆ component O π (g, f g) := Set.image_subset_iff.2 fun _ => hf.mem_component hO' subset hg
  have small : graph.ncard ≤ O.ncard := (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard subset)
  refine (C.large hO (subset hg) inside ⟨_, g, hg, rfl⟩ ?_).trans (Nat.cast_le.2 small)
  rintro _ ⟨a, ha, rfl⟩ i
  refine le_trans (Law.pr_mono _ fun x => mt fun hx => ?_) (hO' a ha i)
  exact ⟨a * u i x, hx, by rw [hf ha hx (adjacent_step ..)]⟩

/-- **Step 1.** A section over a nonempty saturated subset extends to a section of the whole covering. -/
theorem exists_extension (nonempty : O'.Nonempty) (hf : IsSection O' π f) : ∃ f', IsSection O π f' ∧ O'.EqOn f' f := by
  obtain ⟨g₀, h₀⟩ := nonempty
  let sheet := component O π (g₀, f g₀)
  have at_most_one {g y y'} (hg : g ∈ O) (hy : (g, y) ∈ sheet) (hy' : (g, y') ∈ sheet) : y = y' := by
    by_contra ne
    have double : (2 * O.ncard : ℝ) ≤ sheet.ncard := by exact_mod_cast C.two_mul_le_component hO hg ne hy hy'
    have positive : (0 : ℝ) < O.ncard := Nat.cast_pos.2 ((Set.ncard_pos).2 ⟨g, hg⟩)
    linarith [C.component_le hO hO' subset hf h₀]
  have at_least_one (g : G F ν) : g ∈ O → ∃ y, (g, y) ∈ sheet :=
    hO.induction (P := fun g => ∃ y, (g, y) ∈ sheet) (fun _ _ _ _ hx ⟨_, hy⟩ => ⟨_, step_mem_component hy hx⟩)
      (subset h₀) ⟨f g₀, .refl⟩
  have : Nonempty Y := ⟨f g₀⟩
  choose! f' mem using at_least_one
  refine ⟨f', ?_, fun g hg => at_most_one (subset hg) (mem g (subset hg)) (hf.mem_component hO' subset h₀ hg)⟩
  rintro g _ hg hx ⟨i, x, rfl⟩
  exact at_most_one hx (step_mem_component (mem g hg) hx) (mem _ hx)

end IsCovering

end TestableCodes
