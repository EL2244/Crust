import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import Foundations.Math.BinomialMod2

/-! # Layers for inner products and symmetric polynomials

In layers of quadratic polynomials (`HasTower`), an inner product of affine functions takes one layer, and a sum of
elementary symmetric polynomials of degree 2^a takes a + 1. These will be the lookups and the majority votes. Few layers
also give a small branching program.

This belongs to step 6 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoisyTools.DecP
open Pke Pke.Keys Pke.Split Finset

/-- An affine function plus an inner product of affine functions takes one layer. -/
theorem hasTower_affine_add_inner {α O : Type} [Bits α] [Fintype O] {c : α → F2} {u v : O → α → F2} (hc : IsAffine c)
    (hu : ∀ o, IsAffine (u o)) (hv : ∀ o, IsAffine (v o)) :
    HasTower (fun x => c x + ∑ o, u o x * v o x) 1 (2 * Fintype.card O + 1) := by
  let w : ℕ → Option (O ⊕ O) → α → F2
    | 0 => fun o => o.elim c (Sum.elim u v)
    | _ + 1 => fun _ x => c x + ∑ o, u o x * v o x
  refine ⟨Option (O ⊕ O), inferInstance, w, none, by simp [two_mul], ⟨?_, ?_⟩, rfl⟩
  · rintro (_ | o | o)
    exacts [hc, hu o, hv o]
  · rintro (_ | e) o
    · have e : w (0 + 1) o = c + ∑ o, u o * v o := funext fun x => by simp [w]
      rw [e]
      exact Submodule.add_mem _ (mem_quad (subset_affSpan ⟨none, rfl⟩)) (Submodule.sum_mem _ fun o _ =>
        mul_mem_quad (subset_affSpan ⟨some (.inl o), rfl⟩) (subset_affSpan ⟨some (.inr o), rfl⟩))
    · exact mem_quad (subset_affSpan ⟨o, rfl⟩)

variable {H L : Type} [Fintype H] [Fintype L]

/-- The sum, over the blocks, of the elementary symmetric polynomial of degree 2^a takes a + 1 layers. Layer e holds all
products of at most 2^e bits of a block. -/
theorem hasTower_sum_of_symmetric (a : ℕ) :
    HasTower (fun y : H → L → F2 => ∑ h, ∑ T ∈ univ.powersetCard (2 ^ a), ∏ j ∈ T, y h j) (a + 1)
      (Fintype.card H * 2 ^ Fintype.card L + 1) := by
  classical
  -- There is a wire for each subset of each block, and one for the output.
  let w (e : ℕ) : Option (H × Finset L) → (H → L → F2) → F2
    | none => fun y => if e = a + 1 then ∑ h, ∑ T ∈ univ.powersetCard (2 ^ a), ∏ j ∈ T, y h j else 0
    | some (h, T) => fun y => if #T ≤ 2 ^ e then ∏ j ∈ T, y h j else 0
  refine ⟨Option (H × Finset L), inferInstance, w, none, by simp, ⟨?_, ?_⟩, funext fun y => ite_eq_left rfl⟩
  -- Layer 0 holds constants and single bits.
  · rintro (_ | ⟨h, T⟩)
    · have e : w 0 none = fun _ => 0 := funext fun y => ite_eq_right (by omega)
      rw [e]
      exact .const _
    · by_cases hT : #T ≤ 2 ^ 0
      · have e : w 0 (some (h, T)) = fun y => ∏ j ∈ T, y h j := funext fun y => ite_eq_left hT
        rw [e]
        rcases T.eq_empty_or_nonempty with rfl | ne
        · simp only [prod_empty]
          exact .const _
        · obtain ⟨j, rfl⟩ := card_eq_one.1 (le_antisymm hT ne.card_pos)
          simp only [prod_singleton]
          exact (IsAffine.apply j).comp (IsAffine.apply h)
      · have e : w 0 (some (h, T)) = fun _ => 0 := funext fun y => ite_eq_right hT
        rw [e]
        exact .const _
  -- Each later layer is quadratic in the one before.
  · rintro e (_ | ⟨h, T⟩)
    -- The output is a sum of wires of layer a.
    · by_cases he : e = a
      · have eq : w (e + 1) none = ∑ h, ∑ T ∈ univ.powersetCard (2 ^ a), w e (some (h, T)) := funext fun y => by
          refine (ite_eq_left (by omega)).trans ?_
          rw [Finset.sum_apply]
          refine sum_congr rfl fun h _ => ?_
          rw [Finset.sum_apply]
          exact sum_congr rfl fun T hT => (ite_eq_left (he ▸ (mem_powersetCard.1 hT).2.le)).symm
        rw [eq]
        exact mem_quad (Submodule.sum_mem _ fun h _ => Submodule.sum_mem _ fun T _ => subset_affSpan ⟨some (h, T), rfl⟩)
      · have eq : w (e + 1) none = 0 := funext fun y => ite_eq_right (by omega)
        rw [eq]
        exact Submodule.zero_mem _
    -- A product is the product of its two halves.
    · by_cases hT : #T ≤ 2 ^ (e + 1)
      · obtain ⟨T', sub, card⟩ := exists_subset_card_eq (s := T) (Nat.div_le_self #T 2)
        have le := hT
        rw [pow_succ] at le
        have eq : w (e + 1) (some (h, T)) = w e (some (h, T \ T')) * w e (some (h, T')) := funext fun y => by
          have h₁ : w e (some (h, T \ T')) y = ∏ j ∈ T \ T', y h j := ite_eq_left (by rw [card_sdiff_of_subset sub]; omega)
          have h₂ : w e (some (h, T')) y = ∏ j ∈ T', y h j := ite_eq_left (by omega)
          rw [Pi.mul_apply, h₁, h₂, prod_sdiff sub]
          exact ite_eq_left hT
        rw [eq]
        exact mul_mem_quad (subset_affSpan ⟨some (h, T \ T'), rfl⟩) (subset_affSpan ⟨some (h, T'), rfl⟩)
      · have eq : w (e + 1) (some (h, T)) = 0 := funext fun y => ite_eq_right hT
        rw [eq]
        exact Submodule.zero_mem _

/-- D layers of quadratic polynomials of width 2^s give a parity branching program of size 2^((2s + 4) D). -/
theorem hasProg_of_tower {α : Type} [Bits α] {g : α → F2} {D s : ℕ} (h : HasTower g D (2 ^ s)) :
    HasProg g (2 ^ ((2 * s + 4) * D)) := by
  refine h.hasProg.mono ?_
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.two_pow_pos s
  rw [pow_add, pow_mul']
  generalize 2 ^ s = A at *
  nlinarith

/-- The keys and inputs of a shallow weak pseudorandom function may lie in any spaces of bits. Rename them as strings,
and get the branching program from the layers. -/
theorem hasShallowWeakPrf_of_spaces {K Pt Ω : Type} [Bits K] [AddCommGroup K] [LinearBits K] [Finite K] [Bits Pt]
    [AddCommGroup Pt] [LinearBits Pt] [Finite Ω] [Nonempty Ω] {n w D L s : ℕ} {f : K → Pt → F2}
    {P : Ω → K → V (4 * n + 3) → Pt} (hK : len K ≤ 2 ^ s) (hP : len Pt ≤ 2 ^ s)
    (tower : HasTower (fun p : K × Pt => f p.1 p.2) D (2 ^ s)) (hs : s ≤ w) (hw : (2 * s + 4) * D ≤ w)
    (shift : ∀ ω, IsShift (P ω))
    (sec : Hides (2 ^ L) (err L) (fun p : Ω × K => P p.1 p.2) fun p a => f p.2 (P p.1 p.2 a)) :
    HasShallowWeakPrf n w D L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨eK, rK⟩ := exists_isRenaming K
  obtain ⟨eP, rP⟩ := exists_isRenaming Pt
  have tw := tower.comp_affine (f := fun p : V (len K) × V (len Pt) => (eK.symm p.1, eP.symm p.2))
    ((rK.proj_symm.comp IsProj.id.fst).prodMk (rP.proj_symm.comp IsProj.id.snd)).isAffine
  have u : (law fun p : Ω × V (len K) => (p.1, eK.symm p.2)) = unif _ :=
    law_pair_unif (X := fun ω : Ω => ω) (Y := fun _ (k : V (len K)) => eK.symm k) law_id fun _ =>
      law_bijective eK.symm.bijective
  refine ⟨len K, len Pt, fun k p => f (eK.symm k) (eP.symm p), hK.trans (pow hs), hP.trans (pow hs),
    tw.mono le_rfl (pow hs),
    (hasProg_of_tower tw).mono (pow hw), Ω, inferInstance, inferInstance, fun ω k a => eP (P ω (eK.symm k) a),
    fun ω => .pi fun a => rP.proj.isShift.comp ((IsShift.apply a).comp ((shift ω).comp rK.proj_symm.isShift)), ?_⟩
  have ren : IsShift fun (y : V (4 * n + 3) → Pt) a => eP (y a) := .pi fun a => rP.proj.isShift.comp (IsShift.apply a)
  have main := (sec.pub_shift ren).comp_key u
  refine main.congr (fun _ => rfl) fun p => funext fun a => ?_
  simp only [Equiv.symm_apply_apply]

end NoisyTools.DecP
