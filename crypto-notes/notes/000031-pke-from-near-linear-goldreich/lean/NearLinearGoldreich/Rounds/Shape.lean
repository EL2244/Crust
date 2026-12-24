import NearLinearGoldreich.Identity.Cylinders

/-! # The costs of the rounds add (equation (9.5))

A row has separate blocks for each round, and a rest. A digest reads only the blocks of its own round. So a function that
ignores a block of a later round still does so when the digest is substituted for its address. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Rounds
open Finset Function Pke Pke.NormalForm

section Substitution
variable {Ω Ω' Z ι ι' Y Y' : Type} {see : ι → Ω → Y} {see' : ι' → Ω' → Y'} {g : Z → Ω → F2} {Λ : ℕ}

theorem cyl_exists_fin [Fintype ι] [Nonempty ι] {g : Ω → F2} (h : (Cyl see).At Λ g) :
    ∃ φ : Fin (2 ^ Λ) → ι → Ω → F2, (∀ j i, φ j i ∈ Via (see i)) ∧ g = ∑ j, ∏ i, φ j i := by
  obtain ⟨J, _, c, few, cylinders, rfl⟩ := h
  choose φ known eq using cylinders
  have e : Fin (2 ^ Λ) ≃ J ⊕ Fin (2 ^ Λ - Fintype.card J) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; omega)).symm
  refine ⟨fun j => Sum.elim φ (fun _ _ => 0) (e j), fun j i => ?_, ?_⟩
  · beta_reduce
    cases e j
    exacts [known _ i, zero_mem _]
  · have zero : ∏ _i : ι, (0 : Ω → F2) = 0 := prod_eq_zero (mem_univ (Classical.arbitrary ι)) rfl
    rw [Equiv.sum_comp e fun j => ∏ i, Sum.elim φ (fun _ _ => 0) j i]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero, sum_const_zero, add_zero, eq]

/-- Substitution, with a further argument z that all players see. -/
theorem cyl_substitute [Fintype ι] [Nonempty ι] [Fintype ι'] (h : ∀ z, (Cyl see).At Λ (g z)) (z : Ω' → Z) (φ : Ω' → Ω)
    (sees : ∀ i, ∃ i', ∀ ω ω', see' i' ω = see' i' ω' → see i (φ ω) = see i (φ ω') ∧ z ω = z ω') :
    (Cyl see').At Λ fun ω => g (z ω) (φ ω) := by
  choose ψ known eq using fun z => cyl_exists_fin (h z)
  refine ⟨Fin (2 ^ Λ), inferInstance, fun j => ∏ i, fun ω => ψ (z ω) j i (φ ω), (Fintype.card_fin _).le, fun j => ?_,
    funext fun ω => by simp only [eq, Finset.sum_apply, Finset.prod_apply]⟩
  refine prod_induction _ (IsCylinder see') (fun _ _ => .mul) .one fun i _ => ?_
  obtain ⟨i', hi⟩ := sees i
  exact .of_player i' fun ω ω' same => (known (z ω) j i _ _ (hi ω ω' same).1).trans (by rw [(hi ω ω' same).2])

theorem lin_substitute [Fintype Z] (h : ∀ z, g z ∈ ⨆ i, Via (see i)) (z : Ω' → Z) (φ : Ω' → Ω)
    (sees : ∀ i, ∃ i', ∀ ω ω', see' i' ω = see' i' ω' → see i (φ ω) = see i (φ ω') ∧ z ω = z ω') :
    (fun ω => g (z ω) (φ ω)) ∈ ⨆ i, Via (see' i) := by
  classical
  rw [show (fun ω => g (z ω) (φ ω)) = ∑ a, (fun ω => if z ω = a then 1 else 0 : Ω' → F2) * fun ω => g a (φ ω) from funext fun ω => by simp]
  refine sum_mem fun a _ => ?_
  have le : (⨆ i, Via (see i)) ≤ (⨆ i, Via (see' i)).comap
      (LinearMap.mulLeft F2 (fun ω => if z ω = a then 1 else 0 : Ω' → F2) ∘ₗ LinearMap.funLeft F2 F2 φ) := iSup_le fun i f hf => by
    obtain ⟨i', hi⟩ := sees i
    refine Submodule.mem_iSup_of_mem i' fun ω ω' same => ?_
    show (if z ω = a then 1 else 0) * f (φ ω) = (if z ω' = a then 1 else 0) * f (φ ω')
    rw [hf _ _ (hi ω ω' same).1, (hi ω ω' same).2]
  exact le (h a)

end Substitution

/-- The blocks of each round in ι, and the rest of the row. -/
abbrev FullRow (L : Layout) (ι Rest : Type) : Type := (ι → L.Row) × Rest

variable {L : Layout} {ι Rest A A' : Type} [DecidableEq ι]

/-- The row r, with y for the blocks of round i. -/
def withBlocks (i : ι) (y : L.Row) (r : FullRow L ι Rest) : FullRow L ι Rest := (update r.1 i y, r.2)

/-- Everything but the short block l of round i. -/
def shortPlayer (i : ι) (l : Fin L.T) (x : A × FullRow L ι Rest) := (withoutShort l (x.1, x.2.1 i), withBlocks i 0 x.2)
/-- Everything but the long block l of round i. -/
def longPlayer (i : ι) (l : Fin L.T') (x : A × FullRow L ι Rest) := (withoutLong l (x.1, x.2.1 i), withBlocks i 0 x.2)

/-- The matrix g is simple for the blocks of the rounds in s, up to a copy of a seed that has 2^d₀ bits in each row. -/
def HasShape (s : Finset ι) (Λ d₀ : ℕ) (g : A × FullRow L ι Rest → F2) : Prop :=
  ∃ (C R : A × FullRow L ι Rest → F2) (ζ : A → (ι → L.Row) → V d₀) (seed : V d₀ → FullRow L ι Rest → F2),
    (Cyl fun k : s × Fin L.T => shortPlayer k.1.1 k.2).At Λ C ∧ (R ∈ ⨆ k : s × Fin L.T', Via (longPlayer k.1.1 k.2)) ∧
    ∀ x, g x = C x + R x + seed (ζ x.1 x.2.1) x.2

/-- One more round: a simple matrix for new blocks, plus a lookup at a digest that reads only these. -/
theorem HasShape.round [Fintype ι] [Fintype Rest] [NeZero L.T] {s : Finset ι} {i : ι} {Λ Λ' d₀ : ℕ} {g : A' × FullRow L ι Rest → F2}
    (inner : HasShape s Λ' d₀ g) (new : i ∉ s) (le : Λ ≤ Λ') {simple : FullRow L ι Rest → A × L.Row → F2}
    (isSimple : ∀ r, IsSimple Λ (simple r)) (ζ : A → L.Row → A') :
    HasShape (insert i s) (Λ' + 1) d₀ fun x => simple (withBlocks i 0 x.2) (x.1, x.2.1 i) + g (ζ x.1 (x.2.1 i), x.2) := by
  obtain ⟨C', R', ζ', seed, hC', hR', eq'⟩ := inner
  choose C hC R hR eq using isSimple
  let digest (x : A × FullRow L ι Rest) : A' × FullRow L ι Rest := (ζ x.1 (x.2.1 i), x.2)
  -- A player of a later round sees the address and the blocks of round i, and so computes the digest.
  let computed (u : (A × L.Row) × FullRow L ι Rest) : (A' × L.Row) × FullRow L ι Rest := ((ζ u.1.1 (u.2.1 i), u.1.2), u.2)
  have other (j : s) : i ≠ j.1 := fun e => new (e ▸ j.2)
  refine ⟨_, _, fun α y => ζ' (ζ α (y i)) y, seed,
    Filtration.add _ (Filtration.mono _ (cyl_substitute hC (fun x => withBlocks i 0 x.2) (fun x => (x.1, x.2.1 i))
      fun l => ⟨(⟨i, mem_insert_self ..⟩, l), fun _ _ => Prod.mk.inj⟩) le)
      (Cyl.comp hC' digest fun k => ⟨(⟨k.1, mem_insert_of_mem k.1.2⟩, k.2), fun x x' same => ?_⟩),
    add_mem (lin_substitute hR (fun x => withBlocks i 0 x.2) (fun x => (x.1, x.2.1 i))
      fun l => ⟨(⟨i, mem_insert_self ..⟩, l), fun _ _ => Prod.mk.inj⟩)
      (lin_substitute (fun _ : Unit => hR') (fun _ => ()) digest fun k =>
        ⟨(⟨k.1, mem_insert_of_mem k.1.2⟩, k.2), fun x x' same => ⟨?_, rfl⟩⟩), fun x => ?_⟩
  · simpa only [computed, digest, shortPlayer, withoutShort, withBlocks, update_of_ne (other k.1)] using congrArg computed same
  · simpa only [computed, digest, longPlayer, withoutLong, withBlocks, update_of_ne (other k.1)] using congrArg computed same
  · simp only [eq, eq', Pi.add_apply, digest]
    ring

end NearLinearGoldreich.Rounds
