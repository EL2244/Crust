import Shared.Probability.RandomLinear
import WhiteBox.Cipher.Basic
import WhiteBox.Definitions.Universal

/-!
# Random layers that hash the address

A random shear is a universal hash by linear algebra. A uniform permutation or invertible matrix is still uniform after a
shear, so it inherits the property.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Function Matrix

variable {p : Params}

/-- Independent layers, each of which follows a fixed permutation. -/
theorem isUniversal_of_layers {K : Type} [Finite K] [Nonempty K] (layer : K → Block p → Block p)
    (bijective : ∀ k, Bijective (layer k)) (hash : (law fun k => addr ∘ layer k).IsUniversalHash) (Q : Permutations p) :
    IsUniversal (law fun (k : Fin (p.L + 1) → K) ℓ x => layer (k ℓ) (Q ℓ x)) := by
  constructor
  · intro P hP ℓ
    obtain ⟨k, rfl⟩ := mem_support_law.1 hP
    exact (bijective _).comp (Q ℓ).bijective
  · rw [law_pi_eq_pi fun ℓ (k : K) x => layer k (Q ℓ x)]
    intro ℓ P hP y y' ne
    rw [Law.pi_cond (E := fun i f => i < ℓ.castSucc → f = P i) fun i =>
      Law.pr_pos_iff.2 ⟨P i, Law.mem_support_pi.1 hP i, fun _ => rfl⟩, Law.pr_map]
    refine (Law.pr_pi_apply (A := fun _ => Block p → Block p) _ ℓ.castSucc fun f => addr (f y) = addr (f y')).trans_le ?_
    rw [Law.cond_eq_self fun _ _ lt => absurd lt (lt_irrefl _)]
    exact hash _ _ ((Q _).injective.ne ne)

/-! ## Shears -/

/-- The bits after the address. -/
def afterAddr (x : Block p) : Str (p.n - p.a) := fun j => x ⟨p.a + j, by omega⟩

theorem Block.ext_addr {x y : Block p} (same : addr x = addr y) (same' : afterAddr x = afterAddr y) : x = y := by
  funext i
  by_cases h : i.val < p.a
  · exact congrFun same ⟨i, h⟩
  · have index : (⟨p.a + (i - p.a), by omega⟩ : Fin p.n) = i := Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))
    simpa only [afterAddr, index] using congrFun same' ⟨i - p.a, by omega⟩

variable (B : Matrix (Fin p.a) (Fin (p.n - p.a)) F2)

theorem addr_shear (x : Block p) : addr (shear B x) = addr x + B *ᵥ afterAddr x := funext fun i => dite_eq_left i.2

theorem afterAddr_shear (x : Block p) : afterAddr (shear B x) = afterAddr x :=
  funext fun _ => dite_eq_right (not_lt.2 (Nat.le_add_right ..))

theorem shear_involutive : Involutive (shear B) := fun x =>
  Block.ext_addr (by rw [addr_shear, addr_shear, afterAddr_shear, add_add_cancel_right]) (by simp only [afterAddr_shear])

theorem shear_add (x y : Block p) : shear B (x + y) = shear B x + shear B y := funext fun i => by
  simp only [shear, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  split_ifs
  exacts [add_add_add_comm .., rfl]

theorem isUniversalHash_shear : (law fun B => addr ∘ shear (p := p) B).IsUniversalHash := by
  intro x y ne
  simp only [pr_law, Function.comp_apply, addr_shear]
  by_cases same : afterAddr x = afterAddr y
  · rw [same]
    exact (Law.pr_eq_zero _ fun B e => ne (Block.ext_addr (add_right_cancel e) same)).trans_le (by positivity)
  · rw [Nat.card_eq_fintype_card, ← pr_eq_of_unif (law_mulVec (m := Fin p.a) (sub_ne_zero.2 same)) (addr y - addr x)]
    exact Law.pr_mono _ fun B e => by rw [mulVec_sub, sub_eq_sub_iff_add_eq_add, add_comm, e]

theorem exists_matrix_shear : ∃ A : Matrix (Fin p.n) (Fin p.n) F2, ∀ x, A *ᵥ x = shear B x :=
  ⟨_, ((AddMonoidHom.mk' (shear B) (shear_add B)).toZModLinearMap 2).toMatrix'_mulVec⟩

theorem exists_invertible_shear : ∃ A : GL (Fin p.n) F2, ∀ x : Block p, A • x = shear B x := by
  obtain ⟨S, hS⟩ := exists_matrix_shear B
  have twice : S * S = 1 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, hS, hS, shear_involutive B x, one_mulVec]
  exact ⟨⟨S, S, twice, twice⟩, hS⟩

/-! ## Groups that contain the shears -/

/-- The layers may be uniform elements of any group that acts on the blocks, provided that it contains the shears. -/
theorem isUniversal_of_shears {Γ : Type} [Group Γ] [Finite Γ] [MulAction Γ (Block p)]
    (shears : ∀ B, ∃ g : Γ, ∀ x : Block p, g • x = shear B x) (Q : Permutations p) :
    IsUniversal (law fun (g : Fin (p.L + 1) → Γ) ℓ x => g ℓ • Q ℓ x) := by
  refine isUniversal_of_layers (fun (g : Γ) x => g • x) MulAction.bijective (fun x y ne => ?_) Q
  have sheared (B) : ((unif Γ).pr fun h => addr (shear B (h • x)) = addr (shear B (h • y))) =
      (unif Γ).pr fun h => addr (h • x) = addr (h • y) := by
    obtain ⟨g, hg⟩ := shears B
    simpa only [mul_smul, hg] using pr_unif_comp (law_mul_left g) fun h => addr (h • x) = addr (h • y)
  calc _ = (unif _).ex fun B => (unif Γ).pr fun h => addr (shear B (h • x)) = addr (shear B (h • y)) := by
        simp only [sheared, Law.ex_const]; rfl
    _ = (unif Γ).ex fun h => (unif _).pr fun B => addr (shear B (h • x)) = addr (shear B (h • y)) := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_const _ fun h => isUniversalHash_shear _ _ ((MulAction.injective h).ne ne)

end WhiteBox
