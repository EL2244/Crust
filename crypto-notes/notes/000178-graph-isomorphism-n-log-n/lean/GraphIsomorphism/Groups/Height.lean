import GraphIsomorphism.Groups.Chains

/-!
# The measure of progress

The height `Λ = log |O| + λ` of (7.4) never rises when the group shrinks. It falls when the orbit is halved or loses a
copy of `A₅`, and by Theorem 6.2 it starts below `3 log n`.
-/

noncomputable section

namespace GraphIsomorphism

open PermGroups

variable {A X : Type} [Group A] [MulAction A X] [Fintype X] {G H N : Subgroup A} {p q : X} {W W' : Finset X} {D n : ℕ}

theorem weight_sdiff [DecidableEq X] (sub : W' ⊆ W) : weight D G (W \ W') + weight D G W' = weight D G W :=
  Finset.sum_sdiff sub

variable [Finite A]

theorem copies_eq (h : q ∈ orb G p) : copies G q = copies G p := by
  obtain ⟨g, hg, rfl⟩ := mem_orb.1 h
  exact copies_smul hg p

theorem height_eq (h : q ∈ orb G p) : height G q = height G p := by rw [height, height, orb_eq h, copies_eq h]

theorem height_mono (le : H ≤ G) : height H p ≤ height G p :=
  Nat.add_le_add (Nat.log_mono_right (Finset.card_le_card (orb_mono le))) (copies_mono le)

theorem height_lt_of_halved (le : H ≤ G) (half : 2 * (orb H p).card ≤ (orb G p).card) : height H p < height G p :=
  Nat.add_lt_add_of_lt_of_le ((Nat.log_mul_base Nat.one_lt_two card_orb_pos.ne').ge.trans
    (Nat.log_mono_right (by rwa [Nat.mul_comm]))) (copies_mono le)

theorem TransitivePair.height_lt (h : TransitivePair p H N) : height N p < height H p :=
  let ⟨_, _, e⟩ := transitivePair_iff.1 h
  Nat.add_lt_add_of_le_of_lt (Nat.log_mono_right (Finset.card_le_card (orb_mono (e.trans_le inf_le_left)))) h.copies_lt

/-- `Λ < 3 log n`, by Theorem 6.2. -/
theorem height_lt (schreier : Schreier) (le : (orb G p).card ≤ n) : height G p < 3 * (Nat.log 2 n + 1) := by
  have bound := two_pow_copies_le schreier G p (n := 2 ^ (Nat.log 2 n + 1)) (Nat.le_self_pow (by omega) 2)
    (le.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le)
  rw [← Nat.pow_mul, Nat.pow_le_pow_iff_right Nat.one_lt_two] at bound
  have : Nat.log 2 (orb G p).card ≤ Nat.log 2 n := Nat.log_mono_right le
  rw [height]
  omega

theorem weight_mono (pos : 0 < D) (le : H ≤ G) (sub : W' ⊆ W) : weight D H W' ≤ weight D G W :=
  (Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right pos (height_mono le)).trans (Finset.sum_le_sum_of_subset sub)

theorem weight_orb : weight D G (orb G p) = (orb G p).card * D ^ height G p := by
  rw [weight, Finset.sum_congr rfl fun q hq => congrArg (D ^ ·) (height_eq hq), Finset.sum_const, smul_eq_mul]

/-- So every weight is `D ^ O(log n)`. -/
theorem weight_le (schreier : Schreier) (pos : 0 < D) (le : Fintype.card X ≤ n) :
    weight D G W ≤ n * D ^ (3 * (Nat.log 2 n + 1)) := by
  refine (Finset.sum_le_sum fun p _ => Nat.pow_le_pow_right pos
    (height_lt schreier ((orb G p).card_le_univ.trans le)).le).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (W.card_le_univ.trans le)

end GraphIsomorphism
