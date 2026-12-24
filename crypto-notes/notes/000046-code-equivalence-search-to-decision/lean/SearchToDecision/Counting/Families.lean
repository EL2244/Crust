import SearchToDecision.Counting.Indices
import SearchToDecision.Invariants.Basic

/-!
# Families of terms

The terms of the count depend on a matrix `Y` and on *auxiliary variables* `D` and `V`, which are a few more columns and a few
more rows. Together they will be read off the generator matrix

    I  0  V
    0  D  Y

of a longer code. This file says what the terms must satisfy, and defines their joint moments over the auxiliary variables. See
part (e) of the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix MonomialMap
open Fintype (card)

/-- A function of a generator matrix `Y` and of the auxiliary variables `D` and `V`, whose components are indexed by `G`. -/
abbrev AuxFn (F G ρ ι : Type) : Type := Matrix ρ ι F → Matrix ρ G F → Matrix G ι F → ℝ

variable {F E G ρ ι : Type} [Field F] [Fintype F] [Fintype G] [Fintype ρ] [Fintype ι] {n : ℕ}

/-- `Θ` depends only on the longer code, and not on which of its generator matrices of the form above is used. -/
structure Admissible [DecidableEq ρ] (Θ : AuxFn F G ρ ι) : Prop where
  rows : ∀ (S : Matrix ρ ρ F) Y D V, IsUnit S → Θ (S * Y) (S * D) V = Θ Y D V
  shift : ∀ (Ξ : Matrix G ρ F) Y (D : Matrix ρ G F) V, Ξ * D = 0 → Θ Y D (V + Ξ * Y) = Θ Y D V

/-- The mean, over the auxiliary variables, of the product of the terms with the indices in the list `π`. -/
def jointMoment (Θ : Index F E ι → AuxFn F G ρ ι) (π : Fin n → Index F E ι) (Y : Matrix ρ ι F) : ℝ :=
  𝔼 D : Matrix ρ G F, 𝔼 V : Matrix G ι F, ∏ j, Θ (π j) Y D V

/-- The columns that are used by a list of indices. -/
def listColumns [Fintype E] [DecidableEq ι] (π : Fin n → Index F E ι) : Finset ι := Finset.univ.biUnion fun j => (π j).columns

omit [Fintype F] [Fintype ι] in
theorem mem_listColumns [Fintype E] [DecidableEq ι] {π : Fin n → Index F E ι} {c : ι} :
    c ∈ listColumns π ↔ ∃ j, c ∈ (π j).columns := by
  simp [listColumns]

omit [Fintype F] [Fintype ι] in
theorem card_listColumns_le [Fintype E] [DecidableEq ι] (π : Fin n → Index F E ι) : (listColumns π).card ≤ n * card E :=
  (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => (π j).card_columns_le).trans_eq (by rw [Finset.card_fin])

variable [Bits F] [DecidableEq ρ] [DecidableEq ι]

/-- One admissible function for each index. A circuit estimates each of them, and the monomial maps that fix `B` permute them. -/
structure Machine.Family (M : Machine F) (Θ : Index F E ι → AuxFn F G ρ ι) (B : Finset ι) (s : ℝ) : Prop where
  estimates : ∀ ν, M.Estimates (fun x : Matrix ρ ι F × Matrix ρ G F × Matrix G ι F => Θ ν x.1 x.2.1 x.2.2) s
  admissible : ∀ ν, Admissible (Θ ν)
  permuted : ∀ g ∈ fixing F B, ∀ (ν : Index F E ι) Y D V, Θ ν (Y * g.matrix) D (V * g.matrix) = Θ (g • ν) Y D V

namespace Machine.Family
variable {M : Machine F} {Θ : Index F E ι → AuxFn F G ρ ι} {B : Finset ι} {s t : ℝ}

theorem abs_le (hΘ : M.Family Θ B s) (ν : Index F E ι) (Y D V) : |Θ ν Y D V| ≤ 1 := (hΘ.estimates ν).abs_le (Y, D, V)

theorem mono (hΘ : M.Family Θ B s) (le : s ≤ t) : M.Family Θ B t :=
  ⟨fun ν => (hΘ.estimates ν).mono le, hΘ.admissible, hΘ.permuted⟩

theorem jointMoment_monomial (hΘ : M.Family Θ B s) {g : MonomialMap F ι} (hg : g ∈ fixing F B) (π : Fin n → Index F E ι)
    (Y : Matrix ρ ι F) : jointMoment Θ π (Y * g.matrix) = jointMoment Θ (g • π) Y := by
  refine Law.ex_congr _ fun D => ?_
  rw [← mean_mul_unit g.isUnit_matrix fun V => ∏ j, Θ (π j) (Y * g.matrix) D V]
  simp only [hΘ.permuted g hg, Pi.smul_apply]

theorem mean_jointMoment_smul (hΘ : M.Family Θ B s) {g : MonomialMap F ι} (hg : g ∈ fixing F B) (π : Fin n → Index F E ι) :
    𝔼 Y, jointMoment Θ (g • π) Y = 𝔼 Y, jointMoment Θ π Y := by
  simp only [← hΘ.jointMoment_monomial hg, mean_mul_unit g.isUnit_matrix (jointMoment Θ π)]

/-- A joint moment is an invariant, once the columns of its indices are marked. -/
theorem invariant [Fintype E] (hΘ : M.Family Θ B s) (π : Fin n → Index F E ι) :
    M.Invariant (jointMoment Θ π) (B ∪ listColumns π) (n * (s + 1)) where
  estimates := .ex _ fun D => .ex _ fun V =>
    (Estimates.prod fun j => (hΘ.estimates (π j)).comp (Computes.id.pair (.const (D, V)))).mono (by simp)
  rows S Y hS := by
    rw [jointMoment, ← mean_unit_mul hS fun D => 𝔼 V : Matrix G ι F, ∏ j, Θ (π j) (S * Y) D V]
    simp only [(hΘ.admissible _).rows S _ _ _ hS, jointMoment]
  marked g hg Y := by
    rw [hΘ.jointMoment_monomial (fixing_anti Finset.subset_union_left hg)]
    refine congrArg (jointMoment Θ · Y) (funext fun j => Index.smul_eq_self hg fun i => ?_)
    exact Finset.mem_union_right _ (mem_listColumns.2 ⟨j, (π j).mem_columns i⟩)

end Machine.Family

end SearchToDecision
