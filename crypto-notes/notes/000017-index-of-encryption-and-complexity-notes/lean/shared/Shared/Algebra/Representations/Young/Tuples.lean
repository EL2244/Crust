import Shared.Algebra.Representations.Young.Specht
import Shared.Algebra.Representations.Young.FirstRow

/-! # Young's rule for the action on tuples of distinct points

The vectors of a Specht module that all permutations of the first `m` points fix are spanned by the tableaux whose first
`m` entries lie in the first row. By Frobenius reciprocity, their number is the multiplicity of the module in the
functions on tuples of `n - m` distinct points. -/

noncomputable section

open Finset Matrix Equiv StandardTableau

namespace UnitaryRep

variable {n m t : ℕ} {μ : YoungDiagram} {X : Type*} [Fintype X] [DecidableEq X]

/-- A vector that the adjacent transpositions of an interval fix is fixed by all permutations of the interval. -/
theorem mulVec_eq_self_of_adjacent (ρ : UnitaryRep (Perm (Fin n)) X) {v : X → ℂ} {lo hi : ℕ}
    (h : ∀ i j : Fin n, lo ≤ i → i.val + 1 = j → j < hi → ρ (Equiv.swap i j) *ᵥ v = v) {g : Perm (Fin n)}
    (hg : ∀ a, g a ≠ a → lo ≤ a ∧ a < hi) : ρ g *ᵥ v = v := by
  have hmul {a b} (ha : ρ a *ᵥ v = v) (hb : ρ b *ᵥ v = v) : ρ (a * b) *ᵥ v = v := by
    rw [map_mul ρ, ← mulVec_mulVec, hb, ha]
  have key (d : ℕ) (i j : Fin n) (hlo : lo ≤ i) (hd : i.val + d + 1 = j) (hhi : j < hi) : ρ (Equiv.swap i j) *ᵥ v = v := by
    induction d generalizing j with
    | zero => exact h i j hlo hd hhi
    | succ d ih =>
      obtain ⟨k, hk⟩ : ∃ k : Fin n, k.val + 1 = j := ⟨⟨i + d + 1, by omega⟩, hd⟩
      rw [Equiv.swap_comm, ← swap_mul_swap_mul_swap (x := i) (y := k) (by omega) (by omega)]
      exact hmul (hmul (h k j (by omega) hk hhi) (ih k (by omega) (by omega))) (h k j (by omega) hk hhi)
  induction hk : #{a | g a ≠ a} using Nat.strong_induction_on generalizing g with | _ k ih => ?_
  by_cases h1 : ∀ a, g a = a
  · rw [show g = 1 from Equiv.ext h1, map_one, one_mulVec]
  obtain ⟨a, ha⟩ := not_forall.1 h1
  have h₁ := hg a ha
  have h₂ := hg (g a) (g.injective.ne ha)
  rw [← swap_mul_self_mul a (g a) g]
  refine hmul ?_ (ih _ (hk ▸ card_lt_card ⟨fun b hb => ?_, fun hsub => ?_⟩)
    (fun b hb => hg b (Perm.ne_and_ne_of_swap_mul_apply_ne_self hb).1) rfl)
  · rcases lt_or_gt_of_ne ha with hlt | hlt
    · exact Equiv.swap_comm (g a) a ▸ key (a - g a - 1) _ _ h₂.1 (by omega) h₁.2
    · exact key (g a - a - 1) _ _ h₁.1 (by omega) h₂.2
  · exact mem_filter.2 ⟨mem_univ _, (Perm.ne_and_ne_of_swap_mul_apply_ne_self (mem_filter.1 hb).2).1⟩
  · exact (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ _, ha⟩))).2 (swap_apply_right _ _)

theorem specht_mulVec_single_of_startsInRow {T : OfShape n μ} (hT : T.1.StartsInRow m) {g : Perm (Fin n)}
    (hg : ∀ a : Fin n, m ≤ a → g a = a) : specht n μ g *ᵥ Pi.single T 1 = Pi.single T 1 := by
  refine mulVec_eq_self_of_adjacent _ (lo := 0) (hi := m) (fun i j _ h hj => ?_) fun a ha =>
    ⟨Nat.zero_le _, not_le.1 (mt (hg a) ha)⟩
  have hc := startsInRow_iff_content.1 hT
  rw [specht_swap_mulVec_single h T (.inl rfl) (by rw [hc j hj, hc i (by omega)]; omega), Int.cast_one, one_smul]

/-- The vectors that all permutations of the first `m` points fix. -/
theorem forall_specht_mulVec_eq_self_iff {v : OfShape n μ → ℂ} :
    (∀ g : Perm (Fin n), (∀ a : Fin n, m ≤ a → g a = a) → specht n μ g *ᵥ v = v) ↔ ∀ T, v T ≠ 0 → T.1.StartsInRow m := by
  refine ⟨fun h T hT => startsInRow_iff_content.2 fun j hj => ?_, fun h g hg => ?_⟩
  · have hcard : #{i | i < j} = j := by rw [← Fin.card_Iio j]; congr 1; ext; simp
    have : (specht n μ).jucysMurphy j *ᵥ v = #{i | i < j} • v := by
      rw [jucysMurphy, sum_mulVec, ← sum_const]
      refine sum_congr rfl fun i hi => h _ fun a ha => ?_
      have := (mem_filter.1 hi).2
      exact swap_apply_of_ne_of_ne (by omega) (by omega)
    have := congrFun this T
    rw [specht_jucysMurphy, mulVec_diagonal, hcard, Pi.smul_apply, nsmul_eq_mul] at this
    exact_mod_cast mul_right_cancel₀ hT this
  · have hv : ∑ T, v T • Pi.single T (1 : ℂ) = v := by ext; simp [Finset.sum_apply, Pi.single_apply]
    rw [← hv, mulVec_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : v T = 0
    · simp [hT]
    · rw [mulVec_smul, specht_mulVec_single_of_startsInRow (h T hT) hg]

/-- Let the first row of `μ` have length `l` and its first column length `l'`. Some basis vector is symmetric in the first
`l` points and alternating in the next `l' - 1`. -/
theorem exists_symmetric_alternating (hμ : μ.card = n) : ∃ T : OfShape n μ,
    (∀ g : Perm (Fin n), (∀ a : Fin n, μ.rowLen 0 ≤ a → g a = a) → specht n μ g *ᵥ Pi.single T 1 = Pi.single T 1) ∧
    ∀ g : Perm (Fin n), (∀ a, g a ≠ a → μ.rowLen 0 ≤ a ∧ a < μ.rowLen 0 + μ.colLen 0 - 1) →
      specht n μ g *ᵥ Pi.single T 1 = ((Perm.sign g : ℤ) : ℂ) • Pi.single T 1 := by
  obtain ⟨T, hT, hrow, hcol⟩ := exists_hook hμ
  refine ⟨⟨T, hT⟩, fun g => specht_mulVec_single_of_startsInRow hrow, fun g hg => ?_⟩
  have := (specht n μ).signTwist.mulVec_eq_self_of_adjacent (v := Pi.single ⟨T, hT⟩ 1) (fun i j hi h hj => ?_) hg
  · nth_rewrite 2 [← this]
    rw [signTwist_apply, smul_mulVec, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [signTwist_apply, smul_mulVec, specht_swap_mulVec_single h _ (.inr rfl), Perm.sign_swap (by omega)]
  · simp
  · simp only [content_eq, hcol i hi (by omega), hcol j (by omega) (by omega)]
    omega

/-- The partition with one row gives the trivial representation. -/
theorem specht_of_rowLen_eq (hμ : μ.card = n) (h : μ.rowLen 0 = n) (g : Perm (Fin n)) : specht n μ g = 1 := by
  obtain ⟨T, hT, hrow, -⟩ := exists_hook hμ
  have hk : μ.tail.card = 0 := by have := μ.card_tail_add_rowLen; omega
  have : Subsingleton (OfShape n μ) := Fintype.card_le_one_iff_subsingleton.1 <| by
    simpa only [card_ofShape hμ, hk, YoungDiagram.numTableaux_of_card_eq_zero hk, Nat.choose_zero_right] using
      μ.numTableaux_le_choose_mul
  refine ext_of_mulVec_single fun S => ?_
  rw [Subsingleton.elim S ⟨T, hT⟩, one_mulVec]
  exact specht_mulVec_single_of_startsInRow hrow fun a ha => by omega

/-- The multiplicities in a transitive action whose stabilizer consists of the permutations of the first `m` points. -/
theorem multiplicity_specht_ofMulAction [MulAction (Perm (Fin n)) X] (hμ : μ.card = n) {x : X}
    (hx : ∀ y, ∃ g : Perm (Fin n), g • x = y) (hK : ∀ g : Perm (Fin n), g • x = x ↔ ∀ a : Fin n, m ≤ a → g a = a) :
    multiplicity (specht n μ) (ofMulAction (Perm (Fin n)) X) = μ.numSkewTableaux m := by
  rw [multiplicity_ofMulAction _ hx (MulAction.stabilizer _ x) fun _ => Iff.rfl]
  have hmem (v) : v ∈ ((specht n μ).comp (MulAction.stabilizer (Perm (Fin n)) x).subtype).invariants ↔
      ∀ T, v T ≠ 0 → T.1.StartsInRow m := by
    rw [← forall_specht_mulVec_eq_self_iff]
    exact ⟨fun h g hg => h ⟨g, (hK g).2 hg⟩, fun h g => h g ((hK g).1 g.2)⟩
  rw [YoungDiagram.numSkewTableaux_eq_card hμ, ← Fintype.card_subtype, ← Module.finrank_fintype_fun_eq_card ℂ]
  exact LinearEquiv.finrank_eq
    { toFun v T := v.1 ⟨T.1, T.2.1⟩
      invFun w := ⟨fun T => if h : T.1.StartsInRow m then w ⟨T.1, T.2, h⟩ else 0,
        (hmem _).2 fun T hT => by_contra fun h => hT (dite_eq_right h)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv v := Subtype.ext <| funext fun T => dite_eq_left_iff.2 fun h => (not_not.1 (mt ((hmem _).1 v.2 T) h)).symm
      right_inv w := funext fun T => dite_eq_left T.2.2 }

/-- The representation on the tuples of `t` distinct points out of `n`. -/
abbrev tuples (n t : ℕ) : UnitaryRep (Perm (Fin n)) (Fin t ↪ Fin n) := ofMulAction _ _

/-- **Young's rule** for tuples of distinct points. -/
theorem multiplicity_specht_tuples (hμ : μ.card = n) (ht : t ≤ n) :
    multiplicity (specht n μ) (tuples n t) = μ.numSkewTableaux (n - t) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin t ↪ Fin n, ∀ i, (x i).val = n - t + i :=
    ⟨⟨fun i => ⟨n - t + i, by omega⟩, fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩, fun _ => rfl⟩
  refine multiplicity_specht_ofMulAction hμ (x := x)
    (fun y => (Perm.exists_extending_pair x y x.injective y.injective).imp fun _ => Function.Embedding.ext) fun g =>
    ⟨fun h a ha => ?_, fun h => Function.Embedding.ext fun i => h _ (by rw [hx]; omega)⟩
  obtain ⟨i, rfl⟩ : ∃ i, x i = a := ⟨⟨a - (n - t), by omega⟩, Fin.ext ((hx _).trans (Nat.add_sub_cancel' ha))⟩
  exact DFunLike.congr_fun h i

/-- The partitions that occur on tuples of `t` points are those of level at most `t`. -/
theorem multiplicity_specht_tuples_pos_iff (hμ : μ.card = n) (ht : t ≤ n) :
    0 < multiplicity (specht n μ) (tuples n t) ↔ μ.tail.card ≤ t := by
  have := μ.card_tail_add_rowLen
  rw [multiplicity_specht_tuples hμ ht, YoungDiagram.numSkewTableaux_pos_iff (by omega)]
  omega

/-- On tuples of at most half of the points, the partition `(n - k, α)` occurs `C(t, k) f^α` times. -/
theorem multiplicity_specht_tuples_of_le (hμ : μ.card = n) (ht : 2 * t ≤ n) :
    multiplicity (specht n μ) (tuples n t) = t.choose μ.tail.card * μ.tail.numTableaux := by
  have := μ.card_tail_add_rowLen
  have h := μ.tail.card_tail_add_rowLen
  have := μ.rowLen_anti 0 1 zero_le_one
  rw [YoungDiagram.rowLen_tail, zero_add] at h
  rw [multiplicity_specht_tuples hμ (by omega), YoungDiagram.numSkewTableaux_eq (t := t) (by omega) (by omega)]

/-- On tuples of `t` points, the partition `(n - t, α)` occurs `f^α` times. -/
theorem multiplicity_specht_tuples_of_level_eq (hμ : μ.card = n) (ht : μ.tail.card = t) :
    multiplicity (specht n μ) (tuples n t) = μ.tail.numTableaux := by
  have := μ.card_tail_add_rowLen
  have := μ.rowLen_anti 0 1 zero_le_one
  rw [multiplicity_specht_tuples hμ (by omega), YoungDiagram.numSkewTableaux_eq (t := t) (by omega) (by omega), ht,
    Nat.choose_self, one_mul]

end UnitaryRep
