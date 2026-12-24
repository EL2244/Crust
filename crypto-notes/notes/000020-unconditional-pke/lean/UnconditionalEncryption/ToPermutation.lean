import UnconditionalEncryption.Construction
import UnconditionalEncryption.ToPermutation.Planting

/-!
# From a parity of the tables to a permutation (Section 14.3)

A parity of the cells is a sum of answers at independent random addresses. These addresses do not form a permutation. But
if the parity involves a constant fraction of the cells, then a constant fraction of them are distinct (`Selection`), the distinct
ones are in a uniform order (`Shuffle`), and after everything else is fixed the parity is `⟨πY, Z⟩` (`Planting`).

The guess `e` is any bounded real function, so it can be the expected sign of the output of a quantum circuit.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Matrix ToPermutation
open Superlinear (Lists meanCorrelation)
set_option synthInstance.maxSize 2048

/-- The argument for one word length. If no restriction of `e` is a predictor with mean correlation above `ε`, then the
correlation of `e` with the sum of the active answers is hardly larger. -/
theorem ToPermutation.correlation_le {Γ Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Q] {group : Q → Γ} {active : Finset Q}
    {t v w g : ℕ} (v_eq : v = w + g) (long : 4 ≤ g) (short : g ≤ w) (groups : Fintype.card Γ = 2 ^ g * t)
    (perGroup : ∀ γ, (activeIn group active γ).card ≤ 2 ^ g * 2 ^ w) (many : 4 * 2 ^ w * Fintype.card Γ ≤ active.card)
    {e : Data Γ Q v w → ℝ} (bounded : ∀ x, |e x| ≤ 1) {ε : ℝ} (nonneg : 0 ≤ ε)
    (small : ∀ (labels : Lists t w (2 * w)) (φ : PredictorInput t w → Data Γ Q v w), HasCirc φ (len (Data Γ Q v w)) →
      meanCorrelation labels (fun z => e (φ z)) ≤ ε) :
    |(unif (Data Γ Q v w)).ex fun x => e x * bitSign (parity group active x)| ≤ ε + 1 / 2 ^ (t * 2 ^ w) := by
  subst v_eq
  have fits : w + g ≤ 2 * w := by omega
  -- Steps 1 and 2: there is almost always a selection.
  have distinct := pr_no_selection_le group active long short groups perGroup many
  rw [← ex_unif_equiv assemble, ex_unif_pair]
  -- Step 3: it is enough to consider the shuffles of fixed addresses.
  refine (abs_ex_le_of_shuffles group (active := active) (t := t) (w := w) nonneg (fun a => ?_) fun a select selection => ?_).trans
    (by linarith)
  · exact Law.abs_ex_le_const _ fun x => by rw [abs_mul, abs_bitSign, mul_one]; exact bounded _
  -- Step 4: on these, `e` is an average of predictors.
  · exact selection.abs_ex_shuffle_le fits fun x => small _ _ (hasCirc_embed group active select a fits x)

namespace Layout
variable {k : ℕ} (Λ : Layout k) {Cell : Type} [Fintype Cell] (ξ : Fin k × Cell → F2)

/-- A look-up is active if the parity `ξ` involves its cell. -/
def active : Finset ((Fin k × Cell) × Fin Λ.perCell) := (univ.filter fun c => ξ c ≠ 0) ×ˢ univ

theorem card_active : (Λ.active ξ).card = hammingNorm ξ * Λ.perCell := by
  rw [active, card_product, card_univ, Fintype.card_fin, hammingNorm]

theorem parity_active (x : Λ.Data Cell) : parity (fun q => Λ.group q.1.1) (Λ.active ξ) x = ξ ⬝ᵥ Λ.cell x := by
  rw [parity, active, sum_product, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  rcases F2.eq_zero_or_one (ξ c) with h | h <;> simp [h, cell, answer]

theorem card_activeIn_le (γ : Fin Λ.groups) :
    (activeIn (fun q => Λ.group q.1.1) (Λ.active ξ) γ).card ≤ Λ.groupSize * (Fintype.card Cell * Λ.perCell) := by
  refine (card_le_card_of_injOn (t := range Λ.groupSize ×ˢ (univ : Finset (Cell × Fin Λ.perCell)))
    (fun q => (q.1.1 % Λ.groupSize, q.1.2, q.2)) (fun q _ => ?_) fun q mem q' mem' eq => ?_).trans (by simp)
  · have pos : 0 < Λ.groupSize := Nat.pos_of_mul_pos_left (q.1.1.pos.trans_eq Λ.split.symm)
    simpa using Nat.mod_lt _ pos
  · have sameGroup : q.1.1.val / Λ.groupSize = q'.1.1.val / Λ.groupSize :=
      congrArg Fin.val ((mem_filter.1 mem).2.trans (mem_filter.1 mem').2.symm)
    simp only [Prod.mk.injEq] at eq
    refine Prod.ext (Prod.ext (Fin.ext ?_) eq.2.1) eq.2.2
    rw [← Nat.div_add_mod q.1.1 Λ.groupSize, sameGroup, eq.1, Nat.div_add_mod]

/-- There are `2 ^ g · t` groups, each with `2 ^ (w + g)` addresses and as many look-ups in tables of `N` cells. -/
structure HasShape (N g t : ℕ) : Prop where
  v_eq : Λ.v = Λ.w + g
  long : 4 ≤ g
  short : g ≤ Λ.w
  groups_eq : Λ.groups = 2 ^ g * t
  groupSize_eq : Λ.groupSize * (N * Λ.perCell) = 2 ^ g * 2 ^ Λ.w

variable {Λ ξ} in
/-- If `ξ` involves a fraction `4 / 2 ^ g` of the cells, then a group has on average `4 · 2 ^ w` active look-ups. -/
theorem HasShape.many_active {N g t : ℕ} (shape : Λ.HasShape N g t) (heavy : 4 * (k * N) ≤ 2 ^ g * hammingNorm ξ) :
    4 * 2 ^ Λ.w * Λ.groups ≤ (Λ.active ξ).card := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos g)
  calc 2 ^ g * (4 * 2 ^ Λ.w * Λ.groups) = 4 * Λ.groups * (2 ^ g * 2 ^ Λ.w) := by ring
    _ = 4 * (Λ.groups * Λ.groupSize * N) * Λ.perCell := by rw [← shape.groupSize_eq]; ring
    _ ≤ 2 ^ g * hammingNorm ξ * Λ.perCell := by rw [Λ.split]; exact Nat.mul_le_mul_right _ heavy
    _ = 2 ^ g * (Λ.active ξ).card := by rw [card_active, mul_assoc]

end Layout

namespace Design
variable {ℓ : ℕ} (D : Design ℓ) (ξ : D.Cells → F2)

/-- When the data of the other word lengths are fixed, they add a constant to the parity. -/
theorem exists_parity_update (x : D.Description) (j : Fin D.lengths) : ∃ c, ∀ z, ξ ⬝ᵥ D.F (Function.update x j z) =
    parity (fun q => (D.layout j).group q.1.1) ((D.layout j).active ξ) z + c := by
  refine ⟨∑ j' ∈ univ.erase j, ξ ⬝ᵥ (D.layout j').cell (x j'), fun z => ?_⟩
  have sum : D.F (Function.update x j z) = ∑ j', (D.layout j').cell (Function.update x j z j') :=
    funext fun c => (Finset.sum_apply c _ _).symm
  rw [sum, dotProduct_sum, ← add_sum_erase _ _ (mem_univ j), Function.update_self, Layout.parity_active]
  exact congrArg _ (sum_congr rfl fun j' mem => by rw [Function.update_of_ne (ne_of_mem_erase mem)])

/-- **The heart of Lemma 14.6.** Let `e` be correlated with a parity `ξ` that involves a constant fraction of the cells. For
every word length, fixing and negating inputs of `e` gives a permutation predictor with almost the same correlation. -/
theorem parity_to_permutation (j : Fin D.lengths) {g t : ℕ} (shape : (D.layout j).HasShape D.protocol.N g t)
    (heavy : 4 * (D.k * D.protocol.N) ≤ 2 ^ g * hammingNorm ξ) {e : D.Description → ℝ} (bounded : ∀ x, |e x| ≤ 1) {ε : ℝ}
    (nonneg : 0 ≤ ε)
    (correlated : ε + 1 / 2 ^ (t * 2 ^ (D.layout j).w) < |(unif D.Description).ex fun x => e x * bitSign (ξ ⬝ᵥ D.F x)|) :
    ∃ (labels : Lists t (D.layout j).w (2 * (D.layout j).w)) (φ : PredictorInput t (D.layout j).w → D.Description),
      HasCirc φ (len D.Description) ∧ ε < meanCorrelation labels fun z => e (φ z) := by
  by_contra none
  refine absurd correlated (not_lt.2 ?_)
  -- Fix the data `x` of the other word lengths.
  rw [unif_pi, Law.ex_pi_update _ j]
  refine Law.abs_ex_le_const _ fun x => ?_
  obtain ⟨c, parity_eq⟩ := D.exists_parity_update ξ x j
  simp only [parity_eq, bitSign_add, ← mul_assoc]
  rw [Law.ex_mul_const, abs_mul, abs_bitSign, mul_one]
  refine correlation_le shape.v_eq shape.long shape.short ((Fintype.card_fin _).trans shape.groups_eq) (fun γ => ?_) ?_
    (e := fun z => e (Function.update x j z)) (fun _ => bounded _) nonneg fun labels φ circuit => ?_
  · rw [← shape.groupSize_eq, ← Protocol.card_cell]
    exact (D.layout j).card_activeIn_le ξ γ
  · rw [Fintype.card_fin]
    exact shape.many_active heavy
  · have part : len ((D.layout j).Data D.protocol.Cell) ≤ len D.Description :=
      (single_le_sum (f := fun j => len ((D.layout j).Data D.protocol.Cell)) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        len_pi.ge
    exact not_lt.1 fun large => none ⟨labels, _, ((IsProj.update j (.const x) .id).comp_circ circuit).mono part, large⟩

end Design
end UnconditionalEncryption
