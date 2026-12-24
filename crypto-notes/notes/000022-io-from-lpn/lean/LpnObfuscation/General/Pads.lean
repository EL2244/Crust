import LpnObfuscation.General.Translate
import Shared.LinearAlgebra.Rank

/-! # Low rank at two scales, as an identity

Three XORs builds pads from a matrix that satisfies equation (8.1). Its first sum is a factorization of the part of low
rank, and its second sum factors the other part in every block. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Finset

/-- Three XORs writes a matrix as one string. -/
theorem LooksUniform.flat {G : GateSet} {n r L L' : ℕ} {θ : Fin (r + 1) → Table n} (h : LooksUniform G L (law θ))
    (le : L' ≤ L) :
    Quoted.Pseudorandom G (fun k => Generic.Tables.flat fun a o x => θ k (a, o) x) (2 ^ L') (Generic.inv L) := by
  let flat : Table n ≃ (Str n × Str n × Str n → F2) :=
    ⟨fun M i => M (i.1, i.2.1) i.2.2, fun t => .of fun r x => t (r.1, r.2, x), fun _ => rfl, fun _ => rfl⟩
  have wires : IsProj flat := fun ⟨i, _⟩ => .inl ⟨⟨(i.1, i.2.1), i.2.2, ()⟩, rfl⟩
  have uniform := (IndistWith.map_proj h wires).mono (Nat.pow_le_pow_right two_pos le) (Quoted.inv_eq L).ge
  rw [unif_map, law_bijective flat.bijective] at uniform
  exact (Quoted.ind_iff (Bridges.describes_finRange _) (describes_all _) (fun k => flat (θ k)) id _).2 uniform

/-- A placement of two groups of `f` bits. It sends some of the `n` coordinates to a group and a position in it, and no
two of them to the same position. -/
structure Placement (n f : ℕ) where
  target : Fin n → Option (Fin 2 × Fin f)
  distinct : ∀ ξ ξ' i i' c, target ξ = some (i, c) → target ξ' = some (i', c) → ξ = ξ'

namespace Placement
variable {n f : ℕ} (p : Placement n f)

/-- The paper's `o⟨y⟩`. -/
def put (o : Str n) (y : Fin 2 → Str f) : Str n := fun ξ => (p.target ξ).elim (o ξ) fun q => y q.1 q.2

open Classical in
/-- The coordinates that belong to group `i`. -/
def group (i : Fin 2) : Finset (Fin n) := {ξ | ∃ c, p.target ξ = some (i, c)}

theorem mem_group {i : Fin 2} {ξ : Fin n} : ξ ∈ p.group i ↔ ∃ c, p.target ξ = some (i, c) := by simp [group]

theorem disjoint : Disjoint (p.group 0) (p.group 1) := disjoint_left.2 fun ξ h₀ h₁ => by
  obtain ⟨c, h⟩ := p.mem_group.1 h₀
  simp [mem_group, h] at h₁

theorem mem_groups {ξ : Fin n} : ξ ∈ p.group 0 ∪ p.group 1 ↔ ∃ i c, p.target ξ = some (i, c) := by
  rw [mem_union, mem_group, mem_group, Fin.exists_fin_two]

theorem small : #(p.group 0) + #(p.group 1) ≤ f := by
  choose i c h using fun ξ : ↥(p.group 0 ∪ p.group 1) => p.mem_groups.1 ξ.2
  have few := Fintype.card_le_of_injective c fun ξ ξ' e => Subtype.ext (p.distinct _ _ _ _ _ (h ξ) (e ▸ h ξ'))
  rwa [Fintype.card_coe, Fintype.card_fin, card_union_of_disjoint p.disjoint] at few

/-- The rows `(a, o⟨y⟩)` form a block in each column. -/
def block (a o x : Str n) : Block n f := ⟨x, (a, o), p.group 0, p.group 1, p.disjoint, p.small⟩

/-- Where the row `(a, o⟨y⟩)` lies along side `i` of the block. -/
def side (o : Str n) (i : Fin 2) (y : Fin 2 → Str f) : p.group i → F2 := fun ξ => p.put o y ξ

theorem side_congr (o : Str n) {i : Fin 2} {y y' : Fin 2 → Str f} (h : y i = y' i) : p.side o i y = p.side o i y' :=
  funext fun ξ => by
    obtain ⟨c, hc⟩ := p.mem_group.1 ξ.2
    simp [side, put, hc, h]

theorem block_row (a o x : Str n) (y : Fin 2 → Str f) :
    (p.block a o x).row (p.side o 0 y) (p.side o 1 y) = (a, p.put o y) := by
  refine Prod.ext rfl (funext fun ξ => ?_)
  by_cases h₀ : ξ ∈ p.group 0
  · exact dite_eq_left h₀
  by_cases h₁ : ξ ∈ p.group 1
  · exact (dite_eq_right h₀).trans (dite_eq_left h₁)
  refine (dite_eq_right h₀).trans ((dite_eq_right h₁).trans ?_)
  rcases h : p.target ξ with _ | ⟨i, c⟩
  · simp [put, block, h]
  · exact ((mem_union.1 (p.mem_groups.2 ⟨i, c, h⟩)).elim h₀ h₁).elim

end Placement

/-- **Equation (8.1).** The functions `e` do not depend on `o`, and the factor `h ι i` does not depend on the group `i`. -/
theorem LowRankAtTwoScales.identity {n f k J : ℕ} {M : Table n} (low : LowRankAtTwoScales f k J M) (p : Placement n f)
    (a : Str n) :
    ∃ e : Fin k → Str n → F2, ∀ o, ∃ (W : Fin k → (Fin 2 → Str f) → F2)
      (h : Fin J → Fin 2 → Str n → (Fin 2 → Str f) → F2),
      (∀ ι i x, DependsOn (h ι i x) {i}ᶜ) ∧ ∀ x y, M (a, p.put o y) x = ∑ c, e c x * W c y + ∑ ι, ∏ i, h ι i x y := by
  obtain ⟨F, N, rfl, whole, blocks⟩ := low
  obtain ⟨V, e, hF⟩ := Matrix.rank_le_iff_exists_sum.1 whole
  refine ⟨e, fun o => ?_⟩
  choose u v hN using fun x => Matrix.rank_le_iff_exists_sum.1 (blocks (p.block a o x))
  refine ⟨fun c y => V c (a, p.put o y), fun ι i x y => if i = 0 then v x ι (p.side o 1 y) else u x ι (p.side o 0 y),
    fun ι i x y y' same => ?_, fun x y => ?_⟩
  · by_cases hi : i = 0
    · simp only [ite_eq_left hi, p.side_congr o (same 1 (by simp [hi]))]
    · simp only [ite_eq_right hi, p.side_congr o (same 0 (Ne.symm hi))]
  · refine congrArg₂ (· + ·) ((hF _ x).trans (sum_congr rfl fun c _ => mul_comm ..)) ?_
    rw [← p.block_row a o x y]
    exact (hN x _ _).trans (sum_congr rfl fun ι _ => by rw [Fin.prod_univ_two, mul_comm]; rfl)

end LpnObfuscation
