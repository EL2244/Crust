import TowerProofs.ReferenceLink
/-! The cell of a draw read as test word and coin words is uniform. -/
namespace TowerProofs.ReferenceVerifier
open TowerProofs.BlakeCipher TowerProofs.SlotProgramsModel Rows
attribute [local irreducible] instFintypeQ
variable (n0 : ℕ) [I : Fintype (NF.Cell0 n0)]
theorem q2_inj {a b c d : TowerField.K} (h : q2 a b = q2 c d) : a = c ∧ b = d := by
  have k := fun i => congrArg (fun q : BitVec 128 => q.getLsbD i) h
  refine ⟨BitVec.eq_of_getLsbD_eq fun i l => ?_, BitVec.eq_of_getLsbD_eq fun i l => ?_⟩
  · have := k i; simp only [q2] at this; rwa [BitVec.getLsbD_append, BitVec.getLsbD_append, if_pos l, if_pos l] at this
  · have := k (i + 64); simp only [q2] at this; rwa [BitVec.getLsbD_append, BitVec.getLsbD_append, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
theorem D_ext {x y : D} (a : q2 x.a x.b = q2 y.a y.b) (b : q2 x.c x.d = q2 y.c y.d) : x = y := by
  cases x; cases y; obtain ⟨_, _⟩ := q2_inj a; obtain ⟨_, _⟩ := q2_inj b; simp_all
noncomputable def coin0 : Coin (NF.Cell0 n0) where
  n := 1 + 4 * n0
  tw y := cw 0 y 1
  cw y i := cw 1 y i
  unif p := by
    have bi : Function.Bijective fun y : NF.Cell0 n0 => ((y.1.lo, cw 0 y 1, fun i => cw 1 y i) : D × Q × (Fin (1 + 4 * n0) → Q)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun y z e => ?_, ?_⟩
      · simp only [Prod.mk.injEq] at e
        have k : ∀ (j : Fin n0) t, t < 4 → (toQ ((y.2 j).lo.l ++ (y.2 j).hi.l)).getD t 0 = (toQ ((z.2 j).lo.l ++ (z.2 j).hi.l)).getD t 0 := fun j t l => by
          have := congrFun e.2.2 ⟨1 + 4 * j + t, by omega⟩
          simp only [cw, one_ne_zero, false_or, show 1 + 4 * j.1 + t ≠ 0 by omega, if_false, show ¬ 1 + 4 * j.1 + t + 1 < 2 by omega, show (1 + 4 * j.1 + t + 1 - 2) / 4 = j by omega,
            show (1 + 4 * j.1 + t + 1 - 2) % 4 = t by omega, sqz, j.2, dif_pos] at this
          exact this
        exact Prod.ext (eO.injective (Prod.ext e.1 (D_ext (congrFun e.2.2 ⟨0, by omega⟩) e.2.1)))
          (funext fun j => eO.injective (Prod.ext (D_ext (k j 0 (by omega)) (k j 1 (by omega))) (D_ext (k j 2 (by omega)) (k j 3 (by omega)))))
      · rw [Subsingleton.elim I (instFintypeProd _ _)]
        simp only [Fintype.card_prod, Fintype.card_fun, card_O, card_D, card_Q, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1; omega
    exact (pr_equiv (Equiv.ofBijective _ bi) fun x => p x.2).le.trans (pr_prod (pr_nonneg _) fun _ => le_rfl)
/-- the standard context -/
noncomputable def cx0 (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q) (x : List TowerField.K) : Cx (List TowerField.K) (NF.Cell0 n0) := ⟨coin0 n0, fl, fun m i => (toQ m).getD i 0, fun l i => by have := toQ_fl l []; rw [List.append_nil] at this; rw [this]; simp [toQ], tv, ρ, x⟩
theorem cx0_std (tv ρ x) : StdCx (cx0 n0 tv ρ x) := ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun y i => by
  unfold Coin.wd; split
  · rfl
  · next h =>
    replace h : ¬ i < 1 + 4 * n0 := h
    simp only [cw, one_ne_zero, false_or, show i ≠ 0 by omega, if_false, show ¬ i + 1 < 2 by omega, sqz, show ¬ (i + 1 - 2) / 4 < n0 by omega, dif_neg, not_false_eq_true]; rfl⟩
#print axioms cx0_std
end TowerProofs.ReferenceVerifier
