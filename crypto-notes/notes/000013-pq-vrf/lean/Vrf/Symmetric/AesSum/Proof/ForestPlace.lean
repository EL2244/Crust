import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
/-! # Placing one more component: the count of permutations, and the inequality between the counts -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Finset Nat
variable {X : Type} [Fintype X]

/-- A map that is injective on S extends to (N - |S|)! permutations. -/
theorem card_extend {S : Finset X} {g : X → X} (hg : Set.InjOn g S) :
    (univ.filter fun p : Equiv.Perm X => ∀ a ∈ S, p a = g a).card = (Fintype.card X - S.card)! := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (f := fun a : S => (a : X)) (g := fun a : S => g a)
    Subtype.val_injective fun a b h => Subtype.ext (hg a.2 b.2 h)
  have h1 : (univ.filter fun p : Equiv.Perm X => ∀ a ∈ S, p a = g a).card =
      (univ.filter fun p : Equiv.Perm X => ∀ a, ¬ a ∉ S → p a = a).card := by
    symm
    refine card_equiv (Equiv.mulLeft σ) fun p => ?_
    simp only [mem_filter, mem_univ, true_and, not_not, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
    refine forall₂_congr fun a ha => ?_
    rw [← hσ ⟨a, ha⟩, σ.apply_eq_iff_eq]
  rw [h1, ← Fintype.card_subtype, ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (· ∉ S)),
    Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe]

variable [AddCommGroup X]
/-- Among the permutations that agree with p on S, many move the set A as one piece. -/
theorem card_place {S A : Finset X} {f : X → X} (hd : Disjoint S A) (hA : A.Nonempty) (hf : Set.InjOn f A)
    (p : Equiv.Perm X) : (Fintype.card X - A.card * S.card) * (Fintype.card X - (S.card + A.card))! ≤
      (univ.filter fun q : Equiv.Perm X => (∀ a ∈ S, q a = p a) ∧ ∃ d, ∀ a ∈ A, q a = f a + d).card := by
  obtain ⟨a₀, ha₀⟩ := hA
  set D : Finset X := univ \ (A ×ˢ S).image fun z => p z.2 - f z.1 with hD
  have hc : Fintype.card X - A.card * S.card ≤ D.card := by
    rw [hD, card_univ_sdiff]
    exact Nat.sub_le_sub_left (card_image_le.trans (card_product _ _).le) _
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  have hg : ∀ d ∈ D, Set.InjOn (fun a => if a ∈ A then f a + d else p a) (S ∪ A : Finset X) := by
    intro d hd' a ha b hb h
    simp only [hD, mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and] at hd'
    simp only [coe_union, Set.mem_union, mem_coe] at ha hb
    by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> simp only [h1, h2, if_true, if_false] at h
    · exact hf h1 h2 (add_right_cancel h)
    · exact absurd (by rw [← h]; abel) (hd' (a, b) (mk_mem_product h1 (hb.resolve_right h2)))
    · exact absurd (by rw [h]; abel) (hd' (b, a) (mk_mem_product h2 (ha.resolve_right h1)))
    · exact p.injective h
  let E : X → Finset (Equiv.Perm X) := fun d =>
    univ.filter fun q => ∀ a ∈ S ∪ A, q a = if a ∈ A then f a + d else p a
  have hE : ∀ d q, q ∈ E d → (∀ a ∈ S, q a = p a) ∧ ∀ a ∈ A, q a = f a + d := by
    intro d q hq
    have := (mem_filter.1 hq).2
    exact ⟨fun a ha => by rw [this a (mem_union_left _ ha), if_neg (disjoint_left.1 hd ha)],
      fun a ha => by rw [this a (mem_union_right _ ha), if_pos ha]⟩
  calc _ = ∑ d ∈ D, (E d).card := by
        rw [sum_congr rfl fun d hd' => card_extend (hg d hd'), card_union_of_disjoint hd, sum_const, smul_eq_mul]
    _ = (D.biUnion E).card := by
        refine (card_biUnion fun d _ d' _ h => disjoint_left.2 fun q h1 h2 => h ?_).symm
        exact add_left_cancel (((hE d q h1).2 a₀ ha₀).symm.trans ((hE d' q h2).2 a₀ ha₀))
    _ ≤ _ := by
        refine card_le_card fun q hq => ?_
        obtain ⟨d, -, h⟩ := mem_biUnion.1 hq
        exact mem_filter.2 ⟨mem_univ _, (hE d q h).1, d, (hE d q h).2⟩

/-- One more piece: the count falls by at most (N - x s) / (N - s) ^ x. -/
theorem card_step {S A : Finset X} {f : X → X} (hd : Disjoint S A) (hA : A.Nonempty) (hf : Set.InjOn f A)
    {G G' : Finset (Equiv.Perm X)}
    (h : ∀ p ∈ G, ∀ q : Equiv.Perm X, (∀ a ∈ S, q a = p a) → (∃ d, ∀ a ∈ A, q a = f a + d) → q ∈ G') :
    G.card * (Fintype.card X - A.card * S.card) ≤ G'.card * (Fintype.card X - S.card) ^ A.card := by
  have hle : A.card ≤ Fintype.card X - S.card := by
    have := card_le_univ (S ∪ A)
    rw [card_union_of_disjoint hd] at this; omega
  have h1 := card_mul_le_card_mul (s := G) (t := G') (fun p q => ∀ a ∈ S, q a = p a)
    (m := (Fintype.card X - A.card * S.card) * (Fintype.card X - (S.card + A.card))!)
    (n := (Fintype.card X - S.card)!)
    (fun p hp => (card_place hd hA hf p).trans (card_le_card fun q hq => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hq
      exact (mem_bipartiteAbove _).2 ⟨h p hp q h1 h2, h1⟩))
    (fun q _ => by
      rw [← card_extend (S := S) (g := q) q.injective.injOn]
      exact card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, fun a ha => (((mem_bipartiteBelow _).1 hp).2 a ha).symm⟩)
  rw [← factorial_mul_descFactorial hle, Nat.sub_sub, ← mul_assoc, mul_comm (_ !), ← mul_assoc] at h1
  exact (Nat.le_of_mul_le_mul_right h1 (factorial_pos _)).trans (Nat.mul_le_mul_left _ (descFactorial_le_pow _ _))

theorem one_sub_pow_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (x : ℕ) :
    (1 - u) ^ x ≤ 1 - x * u + x * (x - 1) / 2 * u ^ 2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hx : (0 : ℝ) ≤ x * (x - 1) := by
      rcases x with _ | x
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    have := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 h1)
    have h3 : 0 ≤ x * (x - 1) * u ^ 3 := by positivity
    rw [pow_succ]; push_cast; nlinarith

theorem step_unit {u v T : ℝ} {x : ℕ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hv : u ≤ v) (hx : 1 ≤ x) (hT : x ≤ T) (hTv : T * v < 1) :
    (1 - x * (x - 1) / 2 * (v ^ 2 / (1 - T * v))) * (1 - u) ^ x ≤ 1 - x * u := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hC : (0 : ℝ) ≤ x * (x - 1) / 2 := by have := sub_nonneg.2 hx'; positivity
  have hxu : x * u ≤ T * v := mul_le_mul hT hv h0 (by linarith)
  have hb := one_sub_pow_le h0 h1 x
  have hp : 0 ≤ (1 - u) ^ x := pow_nonneg (sub_nonneg.2 h1) _
  have hk : u ^ 2 ≤ v ^ 2 / (1 - T * v) * (1 - x * u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    exact mul_le_mul (pow_le_pow_left₀ h0 hv 2) (by linarith) (by linarith) (by positivity)
  have hk0 : 0 ≤ v ^ 2 / (1 - T * v) := div_nonneg (by positivity) (by linarith)
  generalize v ^ 2 / (1 - T * v) = k at *
  generalize (x : ℝ) * (x - 1) / 2 = C at *
  rcases le_total (1 - C * k) 0 with h | h
  · nlinarith [mul_nonneg (neg_nonneg.2 h) hp]
  · have h4 := mul_le_mul_of_nonneg_left hb h
    have h5 := mul_le_mul_of_nonneg_left hk hC
    have h6 : 0 ≤ C * k * (C * u ^ 2) := by positivity
    nlinarith

theorem step_real {N s x g g' : ℕ} {v T : ℝ} (h : g * (N - x * s) ≤ g' * (N - s) ^ x) (hx : 1 ≤ x) (hs : s < N)
    (hv : s / (N : ℝ) ≤ v) (hT : x ≤ T) (hTv : T * v < 1) :
    g * (1 - x * (x - 1) / 2 * (v ^ 2 / (1 - T * v))) ≤ g' * (N : ℝ) ^ (x - 1) := by
  have hs' : (s : ℝ) < N := by exact_mod_cast hs
  have hN : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hs'
  have hu := step_unit (by positivity) ((div_le_one hN).2 hs'.le) hv hx hT hTv
  have h' : (g : ℝ) * (N - x * s) ≤ g' * (N - s) ^ x := by
    have h2 : (N : ℝ) - x * s ≤ (N - x * s : ℕ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [← Nat.cast_sub hs.le]; exact_mod_cast h
  have hp : 0 < (1 - s / (N : ℝ)) ^ x := pow_pos (sub_pos.2 ((div_lt_one hN).2 hs')) _
  refine le_of_mul_le_mul_right ?_ hp
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans (le_of_mul_le_mul_right ?_ hN)
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' hx
  refine le_of_eq_of_le ?_ (h'.trans_eq ?_)
  · field_simp
  · rw [Nat.add_sub_cancel, one_sub_div hN.ne', div_pow]; field_simp; ring
end Vrf.Symmetric.AesSum
