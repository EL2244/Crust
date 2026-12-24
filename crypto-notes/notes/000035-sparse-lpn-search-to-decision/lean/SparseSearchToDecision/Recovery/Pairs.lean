import Shared.Probability.Coupling
import SparseSearchToDecision.Samples

/-!
# A key of `2 n` bits, arranged in pairs (Figure 3)

Choosing one position from each pair gives a key of `n` bits. The two halves of the long key are drawn independently
from a law `ρ` whose density depends only on the bits in `V`. As long as the same choice is made throughout `V`, the
chosen key and the key that is left over are again independent with the law `ρ`. So the choices are made block by block:
`V` is one block, and every other position is a block by itself.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {n d : ℕ} {V : Finset (Fin n)} {ρ : Law (Str n)}

/-! ## Choosing from the pairs -/

/-- A key of `2 n` bits, as two strings of `n` bits. -/
abbrev Pairs (n : ℕ) : Type := Str n × Str n

/-- The paper's `X[c]`: the key that takes the member `c v` of each pair `v`. -/
def chosen (c : Str n) (X : Pairs n) : Str n := fun v => if c v = 0 then X.1 v else X.2 v

/-- Exchanges the two members of each pair `v` with `c v = 1`. -/
def exchange (c : Str n) (X : Pairs n) : Pairs n := (chosen c X, chosen (c + 1) X)

theorem chosen_exchange (c c' : Str n) (X : Pairs n) : chosen c (exchange c' X) = chosen (c + c') X := by
  ext v
  obtain h | h := F2.eq_zero_or_one (c v) <;> simp [chosen, exchange, h, add_comm]

theorem exchange_involutive (c : Str n) : Involutive (exchange c) := fun X => by
  rw [exchange, chosen_exchange, chosen_exchange, add_right_comm, ZModModule.add_self]
  rfl

/-! ## Blocks -/

/-- The block of a position. The set `V` is the block 0. -/
def block (V : Finset (Fin n)) (v : Fin n) : Fin (n + 1) := if v ∈ V then 0 else v.succ

theorem card_block_le (small : #V ≤ d) (pos : 0 < d) (j : Fin (n + 1)) : #{v | block V v = j} ≤ d := by
  cases j using Fin.cases with
  | zero => simpa [block] using small
  | succ u =>
    have single : ({v | block V v = u.succ} : Finset (Fin n)) ⊆ {u} := fun v => by
      rw [mem_filter]
      by_cases mem : v ∈ V <;> simp [block, mem, (Fin.succ_ne_zero u).symm]
    exact (card_le_card single).trans pos

/-- Exchanging whole blocks does not change the law of the long key. -/
theorem ex_exchange (density : DependsOn ρ.mass V) (c : Str (n + 1)) (g : Pairs n → ℝ) :
    ((ρ.prod ρ).ex fun X => g (exchange (c ∘ block V) X)) = (ρ.prod ρ).ex g := by
  have mass_chosen (c : Str (n + 1)) (X : Pairs n) :
      ρ.mass (chosen (c ∘ block V) X) = ρ.mass (if c 0 = 0 then X.1 else X.2) :=
    density fun v (mem : v ∈ V) => by simp [chosen, block, mem, ite_apply]
  have invariant (X : Pairs n) : (ρ.prod ρ).mass (exchange (c ∘ block V) X) = (ρ.prod ρ).mass X := by
    rw [Law.mass_prod, Law.mass_prod]
    refine (congrArg₂ (· * ·) (mass_chosen c X) (mass_chosen (c + 1) X)).trans ?_
    obtain h | h := F2.eq_zero_or_one (c 0) <;> simp [h, CharTwo.add_self_eq_zero (1 : F2), mul_comm]
  exact congrArg (·.ex g) (Law.eq_map_of_mass_equiv ((exchange_involutive _).toPerm _) invariant).symm

/-! ## The law `ρ` is not far from uniform -/

theorem mass_le_of_dependsOn (density : DependsOn ρ.mass V) (x : Str n) :
    ρ.mass x ≤ 2 ^ #V * (unif (Str n)).mass x := by
  have agree : ((unif (Str n)).pr fun y => ∀ v ∈ V, y v = x v) = (2 ^ #V)⁻¹ := by
    rw [unif_fun, Law.pr_pi_forall_mem (fun _ => unif F2) V fun v b => b = x v]
    simp [pr_unif_eq]
  rw [← inv_mul_le_iff₀ (pow_pos two_pos _)]
  calc _ = (unif (Str n)).ex fun y => ind (∀ v ∈ V, y v = x v) * ρ.mass x := by
        rw [Law.ex_mul_const, ex_ind, agree]
    _ ≤ (unif (Str n)).ex ρ.mass := Law.ex_mono _ fun y => by
        by_cases same : ∀ v ∈ V, y v = x v
        · rw [ind_pos same, one_mul, density same]
        · rw [ind_neg same, zero_mul]
          exact ρ.mass_nonneg y
    _ = (unif (Str n)).mass x := by rw [ex_unif, ρ.sum_mass, mass_unif]

theorem pr_prod_le_of_dependsOn (density : DependsOn ρ.mass V) (E : Pairs n → Prop) :
    (ρ.prod ρ).pr E ≤ (2 ^ #V) ^ 2 * (unif (Pairs n)).pr E := by
  refine Law.pr_le_mul_pr_of_mass_le (fun X => ?_) E
  have each := mass_le_of_dependsOn density
  rw [← unif_prod_unif, Law.mass_prod, Law.mass_prod]
  exact (mul_le_mul (each X.1) (each X.2) (ρ.mass_nonneg _) ((ρ.mass_nonneg _).trans (each X.1))).trans_eq (by ring)

/-! ## Numbering the positions of the long key -/

/-- The position of the member `b` of the pair `v`. -/
def member : F2 × Fin n ≃ Fin (2 * n) := Fintype.equivFinOfCardEq (by simp)

/-- The paper's `ι_c`: the positions that `c` chooses. -/
def chosenPosition (c : Str n) (v : Fin n) : Fin (2 * n) := member (c v, v)

theorem chosenPosition_injective (c : Str n) : Injective (chosenPosition c) :=
  fun _ _ same => congrArg Prod.snd (member.injective same)

/-- The pairs, written as one string. -/
def longKey : Pairs n ≃ Str (2 * n) where
  toFun X w := if (member.symm w).1 = 0 then X.1 (member.symm w).2 else X.2 (member.symm w).2
  invFun Y := (fun v => Y (member (0, v)), fun v => Y (member (1, v)))
  left_inv X := by simp
  right_inv Y := by
    ext w
    obtain ⟨⟨b, v⟩, rfl⟩ := member.surjective w
    obtain rfl | rfl := F2.eq_zero_or_one b <;> simp

theorem longKey_member (X : Pairs n) (b : F2) (v : Fin n) : longKey X (member (b, v)) = chosen (fun _ => b) X v := by
  simp [longKey, chosen]

theorem longKey_comp_chosenPosition (c : Str n) (X : Pairs n) : longKey X ∘ chosenPosition c = chosen c X :=
  funext fun v => longKey_member X (c v) v

/-- Exchanging one block changes the long key in a fixed set of at most `2 d` positions. -/
theorem exists_changed_positions (small : #V ≤ d) (pos : 0 < d) (j : Fin (n + 1)) :
    ∃ B : Finset (Fin (2 * n)), #B ≤ 2 * d ∧
      ∀ X, ∀ w ∉ B, longKey X w = longKey (exchange (Pi.single j 1 ∘ block V) X) w := by
  refine ⟨(univ ×ˢ ({v | block V v = j} : Finset (Fin n))).image member, card_image_le.trans ?_, fun X w outside => ?_⟩
  · simpa [card_product] using card_block_le small pos j
  · obtain ⟨⟨b, v⟩, rfl⟩ := member.surjective w
    have other : block V v ≠ j := fun same => outside (mem_image_of_mem _ (by simpa using same))
    rw [longKey_member, longKey_member, chosen_exchange]
    simp [chosen, other]

end SparseSearchToDecision.Recovery
