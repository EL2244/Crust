import Mathlib
import BlockCiphers.SchemeSecurity.Background.Translation.PropertiesAgainstClasses
import BlockCiphers.SchemeSecurity.Background.Translation.RationalExponents
import BlockCiphers.SchemeSecurity.PseudorandomTables.AmplifyingLargeness
import ThreeXors.Background.Translation.SumsProgramsAndCircuits

/-! A natural property (`Natural`) is the same as an `Avoider` that accepts at least half of all tables
(`natural_iff`). The proof converts between tables and bit vectors by mutually inverse projections. Natural
properties are monotone in size and property, and `FormsN` is monotone in the number of windows (`players`). -/

open scoped Classical

noncomputable section
namespace ThreeXors.Nat'
open ThreeXors ThreeXors.Bridge ThreeXors.Split Filter Pke Pke.Keys Pke.Natural Pke.BiasedNoise.Node

theorem players {X : Type} {T : Keys.Table X} {t t' R : ℕ} (h : FormsN T t R) (le : t ≤ t') : FormsN T t' R := fun D hD => by
  classical
  have inj := Fin.castLE_injective le
  obtain ⟨ι, _, g, card, free, e⟩ := h (fun v => D (v.castLE le)) fun v w ne => hD fun h => ne (inj h)
  refine ⟨ι, inferInstance, fun i => Function.extend (Fin.castLE le) (g i) 1, card, fun i j => ?_, e.trans ?_⟩
  · by_cases hj : ∃ v, Fin.castLE le v = j
    · obtain ⟨v, rfl⟩ := hj
      simpa only [inj.extend_apply] using free i v
    · simpa only [Function.extend_apply' _ _ _ hj, Pi.one_apply] using one_mem_Bl
  · refine Finset.sum_congr rfl fun i _ => Fintype.prod_of_injective _ inj _ _ (fun j hj => ?_) fun v => ?_
    · exact Function.extend_apply' _ _ _ hj
    · exact (inj.extend_apply ..).symm

theorem half_le {L : ℕ} (A : V L → F2) : (1 / 2 ≤ prob (bits L) fun z => @Eq (Fin 2) (A z) 1) ↔
    (1 : ℝ) / 2 ≤ (unif (V L)).pr fun z => A z = 1 := by
  have e := Bridge.prob_eq (Ω := V L) (full_bits L) fun z => A z = 1
  refine (iff_of_eq (congrArg (1 / 2 ≤ ·) e.symm)).trans ?_
  rw [← Rat.cast_le (K := ℝ), Pke.prob_eq]
  push_cast
  rfl

def tr {n : ℕ} (T : Keys.Table (Fin n)) : V (bits n).length := truth T
def back {n : ℕ} (z : V (bits n).length) : Keys.Table (Fin n) := fun x => z (Bridge.place x)
theorem back_tr {n : ℕ} (T : Keys.Table (Fin n)) : back (tr T) = T := funext fun x => congrArg T (at_place x)
theorem tr_back {n : ℕ} (z : V (bits n).length) : tr (back z) = z := funext fun j => congrArg z (place_at j)
theorem law_tr {n : ℕ} : law (tr (n := n)) = unif _ :=
  law_bijective ⟨Function.LeftInverse.injective back_tr, Function.RightInverse.surjective tr_back⟩
theorem law_back {n : ℕ} : law (back (n := n)) = unif _ :=
  law_bijective ⟨Function.LeftInverse.injective tr_back, Function.RightInverse.surjective back_tr⟩
theorem proj_tr {n : ℕ} : IsProj (tr (n := n)) := .pi fun j => IsProj.apply _
theorem proj_back {n : ℕ} : IsProj (back (n := n)) := .pi fun j => IsProj.apply _

theorem natural_iff {n S : ℕ} {P : Keys.Table (Fin n) → Prop} : Natural P S ↔ Avoider {T | P T} S (1 / 2) := by
  constructor
  · rintro ⟨A, c, d, r⟩
    refine ⟨fun T => A (tr T) (), ((IsProj.apply ()).comp_circ (circ_iff.1 c)).comp_proj proj_tr, ?_, r⟩
    have := (half_le fun z => A z ()).1 d
    rwa [← law_tr, pr_law] at this
  · rintro ⟨A, c, d, r⟩
    refine ⟨fun z _ => A (back z), hasCircuit (hasCircuit_unit_iff.2 (c.comp_proj proj_back)), (half_le fun z => A (back z)).2 ?_,
      fun T hT => (congrArg A (back_tr T)).trans (r T hT)⟩
    rwa [← law_back, pr_law] at d

theorem natural_mono {n S S' : ℕ} {P P' : Keys.Table (Fin n) → Prop} (h : Natural P S) (le : S ≤ S') (sub : ∀ T, P' T → P T) :
    Natural P' S' := natural_iff.2 ((natural_iff.1 h).mono sub le le_rfl)

end ThreeXors.Nat'
