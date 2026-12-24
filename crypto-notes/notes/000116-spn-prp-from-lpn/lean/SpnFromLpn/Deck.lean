import SpnFromLpn.Statements
import SpnFromLpn.Tree.Shuffles
import SpnFromLpn.WeakPRF
import Shared.Complexity.Math.F2
import Shared.Cryptography.Indist
import Shared.Cryptography.Noise.Circuits
import Shared.LinearAlgebra.GrowthTactic

/-!
# One deck of sixteen cards (Sections 2 and 3)

This is Theorem 7.1 for the even permutations of sixteen cards, with `t = (lg N)²`.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Filter Shared

/-- The cut of a single deck is decided by a single parity. -/
def oneCut (z : Unit → F2) : Shuffle := cutIf (z ())

theorem isCut_oneCut : IsCut oneCut where
  perfect := inferInstance
  map_add _ _ := cutIf_add ..
  generates := eq_top_iff.2 <|
    normalClosure_cut.ge.trans (Subgroup.normalClosure_mono (Set.singleton_subset_iff.2 ⟨fun _ => 1, cutIf_one⟩))

/-- Invert the shuffles of an input, and read each matrix with one row as a vector. -/
def invert {N m : ℕ} : (Fin m → Shuffle × Matrix Unit (Fin N) F2) ≃ (Fin m → Shuffle × Str N) :=
  .piCongrRight fun _ => (Equiv.inv Shuffle).prodCongr ⟨fun X => X (), fun X => .of fun _ => X, fun _ => rfl, fun _ => rfl⟩

/-- `finalOrder` is `shuffleAndCut` with the shuffles and the result inverted. -/
theorem finalOrder_invert {N m : ℕ} (σ : Str N) (x : Fin m → Shuffle × Matrix Unit (Fin N) F2) :
    finalOrder N m σ (invert x) = (shuffleAndCut oneCut N m σ x)⁻¹ := by
  have undo (z) : (oneCut z)⁻¹ = oneCut z :=
    inv_eq_of_mul_eq_one_right (by rw [oneCut, ← cutIf_add, ZModModule.add_self, cutIf_zero])
  simp only [shuffleAndCut, List.prod_inv_reverse, List.map_ofFn, Function.comp_def, mul_inv_rev, undo]
  rfl

/-- So the two functions are equally secure, up to a table of constant size for each shuffle. -/
theorem finalOrder_of_oneCut : ∃ K, ∀ {N m q S : ℕ} {ε : ℝ},
    WeaklyPseudorandom (shuffleAndCut oneCut N m) q (S + q * (m * K + K)) ε → WeaklyPseudorandom (finalOrder N m) q S ε := by
  obtain ⟨K, table⟩ : ∃ K, HasCirc (fun h : Shuffle => h⁻¹) K := have := Fintype.ofFinite Shuffle; ⟨_, HasCirc.table _⟩
  refine ⟨K, fun {N m q S ε} h => ?_⟩
  let invertAll := Equiv.piCongrRight fun _ : Fin q => (invert (N := N) (m := m)).prodCongr (Equiv.inv Shuffle)
  have input : HasCirc (invert (N := N) (m := m)) (m * K) :=
    (HasCirc.pi_const (s := K + 0) fun j => (table.comp_proj (IsProj.apply j).fst).prodMk
      (IsProj.pi fun k => Noise.isProj_entry (IsProj.apply j).snd () k).hasCirc).mono (by simp)
  have circuit : HasCirc invertAll (q * (m * K + K)) :=
    (HasCirc.pi_const fun i => (input.comp_proj (IsProj.apply i).fst).prodMk (table.comp_proj (IsProj.apply i).snd)).mono
      (by simp)
  have same : ((law (shuffleAndCut oneCut N m)).bind (examples q)).map invertAll =
      (law (finalOrder N m)).bind (examples q) := by
    rw [law_bind, law_bind, Law.bind_map]
    refine Law.bind_congr _ fun σ => Eq.trans ?_ (law_equiv (Equiv.piCongrRight fun _ : Fin q => invert) _)
    exact law_congr fun x => funext fun i => Prod.ext rfl (finalOrder_invert σ (x i)).symm
  have alike := Indist.map h circuit le_rfl
  rwa [same, unif_map, law_bijective invertAll.bijective] at alike

/-- **The decks look shuffled.** -/
theorem decks_look_shuffled : DecksLookShuffled := by
  obtain ⟨c, C, weak⟩ := shuffleAndCut_isWeakPRF _ _ _ isCut_oneCut
  obtain ⟨K, inverted⟩ := finalOrder_of_oneCut
  refine ⟨2 * c + 1, 2 * c, fun η low hard e => ?_⟩
  -- For `N ^ e` decks, the noise is low enough, the reduction has polynomial size, and the decoder almost never fails.
  have rate : ∀ᶠ N : ℕ in atTop, 1 / Real.logb 2 N ^ (2 * c + 1) ≤ 1 / (2 * (2 * (Nat.log 2 N ^ 2) ^ c : ℕ)) := by growth
  have samples : ∀ᶠ N : ℕ in atTop, N ^ e * (2 * (Nat.log 2 N ^ 2) ^ c) ≤ N ^ (e + C + 1) := by growth
  have size : ∀ᶠ N : ℕ in atTop,
      N ^ e + N ^ e * ((Nat.log 2 N ^ 2) ^ c * K + K) + N ^ e * (Nat.log 2 N ^ 2 * N) ^ C ≤ N ^ (e + C + 1) := by growth
  have error : ∀ᶠ N : ℕ in atTop,
      (1 / (N ^ (e + C + 1) : ℕ) + 2 * (N ^ e : ℕ) / 2 ^ Nat.log 2 N ^ 2 : ℝ) ≤ 1 / (N ^ e : ℕ) := by growth
  have large : ∀ᶠ N : ℕ in atTop, 2 ≤ Nat.log 2 N ^ 2 ∧ 1 ≤ N := by growth
  filter_upwards [low, hard (e + C + 1), rate, samples, size, error, large] with N low hard rate samples size error large
  have two : Nat.card Unit + 1 = 2 := by rw [Nat.card_unique]
  have decks := (weak _ N (N ^ e) _ large.1 large.2).1 _ _ (low.trans (by rwa [two]))
    (Indist.mono (hard _ (by rwa [two])) size le_rfl)
  suffices ∀ m, m = (Nat.log 2 N ^ 2) ^ c → WeaklyPseudorandom (finalOrder N m) (N ^ e) (N ^ e) (1 / (N ^ e : ℕ)) from
    this _ (pow_mul ..)
  rintro _ rfl
  exact inverted (Indist.mono decks le_rfl error)

end SpnFromLpn
