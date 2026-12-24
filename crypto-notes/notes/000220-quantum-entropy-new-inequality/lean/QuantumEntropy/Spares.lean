import QuantumEntropy.Tables
import QuantumEntropy.EqualityTest

/-!
# A state with good spares

The standing assumptions of Sections 4 to 6, and what they give: a tie between any two systems of a family, and an equality test
on the first half of each family.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {V : Type} [Fintype V] [DecidableEq V] {s : V → ℕ} {W : Finset V} {ι ι' : V → ℕ} {v : V} {x y : α}

/-! ## Names -/

/-- Some of the systems are named vᵢ, for each label `v` and 1 ≤ i ≤ 2 s(v). The others, which purify the state, have index 0. -/
structure Naming (α : Type) (s : V → ℕ) where
  label : α → V
  index : α → ℕ
  sys : V → ℕ → α
  label_sys : ∀ v i, label (sys v i) = v
  index_sys : ∀ v i, 1 ≤ i → i ≤ 2 * s v → index (sys v i) = i
  index_le : ∀ x, index x ≤ 2 * s (label x)
  sys_eq : ∀ x, 1 ≤ index x → sys (label x) (index x) = x
  three_le : ∀ v, 3 ≤ s v

/-- The names of one system for each label `v` in `W`, the one with the index `ι v`. -/
def names (W : Finset V) (ι : V → ℕ) : Finset (V × ℕ) := W.image fun v => (v, ι v)

theorem mem_names {p : V × ℕ} : p ∈ names W ι ↔ p.1 ∈ W ∧ p.2 = ι p.1 := by
  simp [names, Prod.ext_iff, eq_comm (a := p.2)]

/-- The names `names W ι` belong to systems. -/
def InRange (s : V → ℕ) (W : Finset V) (ι : V → ℕ) : Prop := ∀ v ∈ W, 1 ≤ ι v ∧ ι v ≤ 2 * s v

namespace Naming
variable (n : Naming α s)

theorem sys_spec (v : V) (i : ℕ) : n.label (n.sys v i) = v ∧ (1 ≤ i → i ≤ 2 * s v → n.index (n.sys v i) = i) :=
  ⟨n.label_sys v i, n.index_sys v i⟩

grind_pattern sys_spec => n.sys v i

def named (X : Finset (V × ℕ)) : Finset α := univ.filter fun x => (n.label x, n.index x) ∈ X

/-- One system for each label `v` in `W`, the one with the index `ι v`. -/
def row (W : Finset V) (ι : V → ℕ) : Finset α := n.named (names W ι)

/-- The paper's D_v: the systems v₁, …, v_s, which the equality test compares. The other s are their partners. -/
def tested (v : V) : Finset α := univ.filter fun x => n.label x = v ∧ 1 ≤ n.index x ∧ n.index x ≤ s v

theorem mem_named {X : Finset (V × ℕ)} : x ∈ n.named X ↔ (n.label x, n.index x) ∈ X := by simp [named]

theorem mem_row : x ∈ n.row W ι ↔ n.label x ∈ W ∧ n.index x = ι (n.label x) := n.mem_named.trans mem_names

theorem mem_tested : x ∈ n.tested v ↔ n.label x = v ∧ 1 ≤ n.index x ∧ n.index x ≤ s v := by simp [tested]

theorem mem_allTested : x ∈ univ.biUnion n.tested ↔ 1 ≤ n.index x ∧ n.index x ≤ s (n.label x) := by simp [mem_tested]

theorem laminar_named {𝓛 : Finset (Finset (V × ℕ))} (h : Laminar 𝓛) : Laminar (𝓛.image n.named) :=
  forall_mem_image.2 fun X hX => forall_mem_image.2 fun Y hY => (h X hX Y hY).imp (fun _ => by sets [= mem_named])
    (Or.imp (fun _ => by sets [= mem_named]) fun _ => by sets [= mem_named])

theorem row_eq_image (range : InRange s W ι) : n.row W ι = W.image fun v => n.sys v (ι v) := by
  ext x
  rw [mem_row, mem_image]
  constructor
  · rintro ⟨label, index⟩
    exact ⟨_, label, index ▸ n.sys_eq x (index ▸ (range _ label).1)⟩
  · rintro ⟨v, hv, rfl⟩
    rw [n.label_sys]
    exact ⟨hv, n.index_sys v _ (range v hv).1 (range v hv).2⟩

theorem card_row_le (range : InRange s W ι) : (n.row W ι).card ≤ W.card := n.row_eq_image range ▸ card_image_le

theorem row_singleton (range : InRange s {v} ι) : n.row {v} ι = {n.sys v (ι v)} := by rw [n.row_eq_image range, image_singleton]

theorem card_tested_le (v : V) : (n.tested v).card ≤ s v := by
  refine (card_le_card fun x hx => ?_).trans ((card_image_le (s := Icc 1 (s v)) (f := n.sys v)).trans (by simp))
  obtain ⟨rfl, range⟩ := n.mem_tested.1 hx
  exact mem_image.2 ⟨_, mem_Icc.2 range, n.sys_eq x range.1⟩

include n in
theorem inRange (h : ∀ v ∈ W, 1 ≤ s v → 1 ≤ ι v ∧ ι v ≤ s v + 2 := by intros; omega) : InRange s W ι := fun v hv => by
  have := n.three_le v
  have := h v hv
  omega

end Naming

/-- Proves a fact about named systems from the arithmetic of their indices. -/
macro "indices " n:term : tactic => `(tactic| (
  have := Naming.three_le $n
  sets [= Naming.mem_row, = Naming.mem_tested, = Naming.mem_allTested, usr Naming.sys_spec]))

theorem exists_third (i j : ℕ) : ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ k ≠ i ∧ k ≠ j := by
  by_contra! none
  have := And.intro (none 1) (And.intro (none 2) (none 3))
  omega

/-! ## The setting -/

/-- A pure state `Ω` with typical projectors, whose families consist of copies up to `ε`. In the application `Ω` purifies N
repetitions of a state, and `S`, `ε`, `δ` and `η` are N times the paper's. A typical projector moves `Ω` by at most `e`. -/
structure Setting (d : α → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)] (n : Naming α s) where
  Ω : Ket (Config d)
  S : Finset α → ℝ
  (ε δ η e : ℝ)
  basic : Basic S
  typical : HasTypicalProjectors Ω S δ e
  copies : ∀ x y, x ≠ y → n.label x = n.label y → 1 ≤ n.index x → 1 ≤ n.index y → condEntropy S {x} {y} ≤ ε
  ε_nonneg : 0 ≤ ε
  δ_nonneg : 0 ≤ δ
  η_eq : η = ε + 2 * δ
  /-- The paper's K = 2^η is large. -/
  large : 2 ^ (-η) ≤ e ^ 4

namespace Setting
variable {n : Naming α s} (σ : Setting d n)

/-- The entropy of the originals with labels in `W`. -/
def h (W : Finset V) : ℝ := σ.S (n.row W fun _ => 1)

theorem η_nonneg : 0 ≤ σ.η := by linarith [σ.η_eq, σ.ε_nonneg, σ.δ_nonneg]

theorem e_nonneg : 0 ≤ σ.e := let ⟨_, typical⟩ := σ.typical.typical ∅; typical.gentle.nonneg

/-- Equations (4.1) and (4.2), for distinct labels: it matters little which member of each family is taken. -/
theorem abs_row_sub_le (range : InRange s W ι) : |σ.S (n.row W ι) - σ.h W| ≤ 2 * W.card * σ.ε := by
  have le {ι ι' : V → ℕ} (range : InRange s W ι) (range' : InRange s W ι') :
      σ.S (n.row W ι ∪ ∅) ≤ σ.S (n.row W ι' ∪ ∅) + 2 * W.card * σ.ε := by
    refine σ.basic.replace σ.ε_nonneg (n.card_row_le range) (n.card_row_le range') (fun x hx new => ?_) fun x hx => ?_
    all_goals have := And.intro (range _ (n.mem_row.1 hx).1) (range' _ (n.mem_row.1 hx).1)
    · have copy : n.sys (n.label x) (ι' (n.label x)) ∈ n.row W ι' ∪ ∅ := by indices n
      exact ⟨_, copy, σ.copies _ _ (fun same => new (same ▸ copy)) (n.label_sys _ _).symm (by indices n) (by indices n)⟩
    · obtain ⟨i, third⟩ := exists_third (ι (n.label x)) (ι' (n.label x))
      exact ⟨n.sys (n.label x) i, by indices n, σ.copies _ _ (by indices n) (n.label_sys _ _).symm (by indices n) (by indices n)⟩
  simp only [union_empty] at le
  have first : InRange s W fun _ => 1 := n.inRange
  rw [abs_le, h]
  constructor <;> linarith [le range first, le first range]

/-- Any two systems of a family can be tied. -/
theorem exists_tie {i j : ℕ} (ne : i ≠ j) (hi : 1 ≤ i ∧ i ≤ 2 * s v) (hj : 1 ≤ j ∧ j ≤ 2 * s v) :
    ∃ F, IsTie σ.Ω (n.sys v i) (n.sys v j) F (σ.h {v}) σ.η σ.e := by
  have single {i : ℕ} (hi : 1 ≤ i ∧ i ≤ 2 * s v) : |σ.S {n.sys v i} - σ.h {v}| ≤ 2 * σ.ε := by
    have range : InRange s {v} fun _ => i := fun _ hw => mem_singleton.1 hw ▸ hi
    simpa [n.row_singleton range] using σ.abs_row_sub_le range
  have facts : n.sys v i ≠ n.sys v j ∧ n.label (n.sys v i) = n.label (n.sys v j) ∧ 1 ≤ n.index (n.sys v i) ∧
      1 ≤ n.index (n.sys v j) := by indices n
  obtain ⟨different, label, xi, yi⟩ := facts
  have xy := σ.copies _ _ different label xi yi
  have yx := σ.copies _ _ different.symm label.symm yi xi
  rw [condEntropy] at xy yx
  rw [union_comm] at yx
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (abs_le.1 (single hi)) (abs_le.1 (single hj))
  apply σ.typical.exists_tie different <;> linarith [σ.η_eq, σ.ε_nonneg, σ.δ_nonneg]

/-- The tested systems of a family have, together, little more entropy than the original. -/
theorem entropy_tested_le (v : V) : σ.S (n.tested v) + σ.δ ≤ σ.h {v} + (n.tested v).card * σ.η := by
  have sub : {n.sys v 1} ⊆ n.tested v := by indices n
  have := σ.basic.union_le (X := n.tested v \ {n.sys v 1}) (J := {n.sys v 1}) σ.ε_nonneg fun x hx _ =>
    ⟨_, mem_singleton_self _, σ.copies _ _ (by sets) (by indices n) (by indices n) (by indices n)⟩
  rw [sdiff_union_of_subset sub] at this
  rw [h, n.row_singleton n.inRange, ← card_sdiff_add_card_eq_card sub, card_singleton, Nat.cast_succ, σ.η_eq]
  linarith [σ.ε_nonneg, σ.δ_nonneg, mul_nonneg (n.tested v \ {n.sys v 1}).card.cast_nonneg σ.δ_nonneg]

/-- **The equality test C** for all the families at once. The partner of vᵢ is v_{s+i}. -/
theorem exists_equalityTest {t : ℕ} (largest : ∀ v, s v ≤ t) : ∃ C, IsEqualityTest σ.Ω univ n.tested C
    (Fintype.card V * ((8 * t + 8) * σ.η)) (Fintype.card V * ((9 * t + 2) * σ.e)) := by
  refine exists_equalityTest_of_each (fun v w _ => by indices n) (fun v => ?_) univ
  have tie (x : α) (hx : x ∈ n.tested v) : ∃ F, IsTie σ.Ω x (n.sys v (s v + n.index x)) F (σ.h {v}) σ.η σ.e := by
    obtain ⟨rfl, range⟩ := n.mem_tested.1 hx
    simpa only [n.sys_eq x range.1] using
      σ.exists_tie (v := n.label x) (i := n.index x) (j := s (n.label x) + n.index x) (by omega) (by omega) (by omega)
  choose! F tie using tie
  have ties : Ties σ.Ω (n.tested v) id (fun x => n.sys v (s v + n.index x)) F (fun _ => σ.h {v}) σ.η σ.e := by
    refine ⟨tie, fun x hx y hy => ?_⟩
    rw [n.mem_tested] at hx hy
    have := n.index_sys v (s v + n.index x) (by omega) (by omega)
    have := n.index_sys v (s v + n.index y) (by omega) (by omega)
    have := And.intro (n.sys_eq x hx.2.1) (n.sys_eq y hy.2.1)
    grind only [id]
  obtain ⟨P, hP⟩ := σ.typical.typical (n.tested v)
  have few := ((hP.allows σ.typical.unit).maxEntropyLE hP.actsOn σ.typical.unit.norm₂_eq.le).mono (σ.entropy_tested_le v)
  have card : ((n.tested v).card : ℝ) ≤ t := Nat.cast_le.2 ((n.card_tested_le v).trans (largest v))
  exact ⟨_, (ties.isEqualityTest ⟨n.sys v 1, by indices n⟩ σ.η_nonneg hP.gentle few σ.large).mono
    (mul_le_mul_of_nonneg_right (by linarith) σ.η_nonneg) (mul_le_mul_of_nonneg_right (by linarith) hP.gentle.nonneg)⟩

end Setting
end QuantumEntropy
