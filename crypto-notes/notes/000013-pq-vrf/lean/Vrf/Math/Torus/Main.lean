import Vrf.Math.Torus.Proof.Near
/-! # Lemma 1 of designs/d-lattice/proofs.md -/
namespace Vrf.Torus
open Digest Finset

theorem cells : Cells := by
  intro d k q _ _ ι _ _ hd x l hl o s lo W
  have h1 : (1 : ℝ) ≤ l1 (x l) := by exact_mod_cast one_le_l1 hl
  refine (chance_mono fun a ha => InCells.near ha).trans ((near_l1 hd x hl o s _ _ fun u _ => ?_).trans_eq ?_)
  · have : (0 : ℝ) ≤ W u := Nat.cast_nonneg _
    linarith
  · exact prod_congr rfl fun u _ => by ring

theorem cellsTail : CellsTail := by
  intro d k q _ _ ι _ _ hd b X hb x hx hX o s lo W hW
  refine (chance_mono fun a ha => InCells.near ha).trans
    ((near_tail hd hb x hx hX o s _ _ fun u hu => ?_).trans_eq ?_)
  · have : (1 : ℝ) ≤ W u := by exact_mod_cast hW u hu
    linarith
  · exact congrArg _ (prod_congr rfl fun u _ => by ring)

theorem cube_le : Cube := by
  intro d k q _ _ ι _ _ hd b X E hb hE x hx hX o
  refine (chance_mono fun a ha => Small.near ha).trans
    ((near_tail hd hb x hx hX o univ _ _ fun u _ => hE).trans_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 3; ring

theorem cubeRows : CubeRows := by
  intro d k q _ _ ρ ι _ _ _ _ hd b X E hb hE x hx hX o
  rw [← card_univ, ← prod_const]
  exact (chance_pi fun r => {a | Small E (o r + dot a x)}).trans_le
    (prod_le_prod₀ (fun _ _ => chance_nonneg _) fun r _ => cube_le d k q ι hd b X E hb hE x hx hX (o r))

theorem cellsRows : CellsRows := by
  intro d k q _ _ ρ ι _ _ _ _ hd x l hl o s lo W
  exact (chance_pi fun r => {a | InCells (s r) (lo r) (W r) (o r + dot a x)}).trans_le
    (prod_le_prod₀ (fun _ _ => chance_nonneg _) fun r _ => cells d k q ι hd x l hl (o r) _ _ _)

/-- The factor `17.5` at `d = 256`. -/
theorem factor_256 : Factor 256 17.5 := by
  refine ⟨by norm_num, ?_⟩
  have h1 : (1024 : ℝ) ≤ Real.exp 1 ^ 7 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le) 7)
  rw [← Real.exp_nat_mul] at h1
  have h2 : Real.exp (-6 * 17.5 ^ 2 / (256 : ℕ)) ≤ Real.exp (-((7 : ℕ) * 1)) := Real.exp_le_exp.2 (by norm_num)
  rw [Real.exp_neg] at h2
  have h3 := h2.trans (inv_anti₀ (by norm_num) h1)
  push_cast at h3 ⊢
  linarith

theorem lemma1 : Lemma1 := by
  intro q m n _ X E hE x hx hX
  have := cubeRows 256 8 q (Fin m) (Fin n) rfl 17.5 X E factor_256 hE x hx hX 0
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at this
  convert this using 6; norm_num
end Vrf.Torus
