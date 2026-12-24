import SumsOfProducts.Blocks.Turn

/-!
# Merging a batch (Lemma 14.4)

Each factor of a batch belongs to the players `G` of the batch and to a team of its own. Its bits are added to the
digests, which leaves it with a large degree. The members of its team then take their turns, and after the last the
degree is low enough for the factor to join the merged ones.
-/

noncomputable section

namespace SumsOfProducts.Blocks.Batch

open Degrees
open scoped Function Pointwise

variable {k R P : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] [DecidableEq P]

/-- The coefficients of the current factor, when the members `A` are still to take their turn. -/
def pending (B : Batch k R P) (w : P → Fin B.V → R) (A : Finset P) : Submodule k R :=
  (knownTo B.C (B.G ∪ A)).toSubmodule * ∏ b ∈ A, alg k (w b)

variable [DecidableEq k] [CharP k 2] {B : Batch k R P} {S S₀ : Finset P} {s e : ℕ}

/-- The members of a team take their turns one after the other. -/
theorem run_team {w : P → Fin B.V → R} (group : B.G ⊆ S₀) (active : S₀ ⊆ S) (hs : s < 2 ^ B.ℓ) (he : e < 2 ^ (4 * B.ℓ))
    (hw : ∀ v, OnForehead B.C S v (w v)) (bits : ∀ v i, IsIdempotentElem (w v i)) :
    ∀ A ⊆ S \ S₀, A.card = teamSize B.ℓ →
      B.state (S₀ ∪ A) s (B.pending w A) (teamSize B.ℓ) (fun _ => 2 ^ (8 * B.ℓ)) * (∏ b ∈ A, taken B.C B.V S b e)
        ⇝[teamSize B.ℓ * turnCost B.ℓ] B.merged S₀ (s + 1) * ∏ b ∈ A, taken B.C B.V S b (e + 2 ^ (2 * B.ℓ)) := by
  let Enough (j : ℕ) (deg : P → ℕ) : Prop := j ≤ teamSize B.ℓ → ∀ A ⊆ S \ S₀, A.card = j →
    B.state (S₀ ∪ A) s (B.pending w A) j deg * (∏ b ∈ A, taken B.C B.V S b e)
      ⇝[j * turnCost B.ℓ] B.merged S₀ (s + 1) * ∏ b ∈ A, taken B.C B.V S b (e + 2 ^ (2 * B.ℓ))
  refine team_suffices B.fits.pos (B.card_group.trans_lt B.fits.group_lt) Enough ?_ ?_ ?_ le_rfl
  · exact fun j deg deg' h le hj A hA size =>
      (h hj A hA size).mono_left (Set.mul_subset_mul_right (state_mono le_rfl le))
  · intro _ A _ size
    obtain rfl := Finset.card_eq_zero.1 size
    simp only [pending, Finset.prod_empty, Finset.union_empty, mul_one]
    exact .of_subset state_subset_merged
  intro j x hx high hG later hj A' hA size
  obtain ⟨b, A, hb, rfl, remaining⟩ := Finset.card_eq_succ.1 size
  obtain ⟨member, hA⟩ := Finset.insert_subset_iff.1 hA
  rw [Finset.mem_sdiff] at member
  -- The coefficients without the bits on the forehead of `b`.
  obtain ⟨Z, before, one_Z, known, after⟩ : ∃ Z, B.pending w (insert b A) = Z * alg k (w b) ∧ 1 ≤ Z ∧
      Z ≤ (B.C b).toSubmodule ∧ (knownTo B.C (S₀ ∪ A)).toSubmodule * Z ≤ B.pending w A := by
    refine ⟨(knownTo B.C (B.G ∪ insert b A)).toSubmodule * ∏ b ∈ A, alg k (w b), ?_, ?_, ?_, ?_⟩
    · rw [pending, Finset.prod_insert hb, mul_comm (alg k (w b)), mul_assoc]
    · exact one_le_mul one_le_subalgebra (Finset.one_le_prod fun _ _ => one_le_alg)
    · exact mul_le_subalgebra (knownTo_le (by simp))
        (prod_le_subalgebra fun v hv => alg_le_subalgebra (hw v b member.1 fun e => hb (e ▸ hv)))
    · rw [← mul_assoc]
      exact mul_le_mul_left (mul_le_subalgebra (knownTo_anti (Finset.union_subset_union group (Finset.Subset.refl A)))
        (knownTo_anti (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert b A)))) _
  have first := turn (b := b) (S := S₀ ∪ A) (by simp [hb, member.2]) (group.trans Finset.subset_union_left)
    (Finset.union_subset active (hA.trans Finset.sdiff_subset)) hs he hj hx hG (hw b) (bits b) one_Z known
  have rest : B.lowered (S₀ ∪ A) s ((knownTo B.C (S₀ ∪ A)).toSubmodule * Z) j x high * (∏ b ∈ A, taken B.C B.V S b e)
      ⇝[j * turnCost B.ℓ] B.merged S₀ (s + 1) * ∏ b ∈ A, taken B.C B.V S b (e + 2 ^ (2 * B.ℓ)) :=
    fun f ⟨u, ⟨T, hT, hu⟩, product⟩ =>
      later T hT (by omega) A hA remaining f ⟨u, state_mono after (fun _ _ => le_rfl) hu, product⟩
  rw [before, Finset.union_insert, Finset.prod_insert hb, Finset.prod_insert hb, Nat.succ_mul j, add_comm (j * _),
    ← mul_assoc, ← mul_assoc]
  refine (first.mul_right _).trans ?_
  rw [mul_right_comm, mul_right_comm (B.merged S₀ (s + 1))]
  exact rest.mul_right _

/-- **Lemma 14.4.** One more factor is merged, and its team `A` leaves. -/
theorem absorb {A : Finset P} (group : B.G ⊆ S₀) (active : S₀ ⊆ S) (hA : A ⊆ S \ S₀) (size : A.card = teamSize B.ℓ)
    (hs : s < 2 ^ B.ℓ) (he : e < 2 ^ (4 * B.ℓ)) :
    factors B.C B.V S (B.G ∪ A) * B.merged (S₀ ∪ A) s * (∏ b ∈ A, taken B.C B.V S b e)
      ⇝[factorCost B.ℓ] B.merged S₀ (s + 1) * ∏ b ∈ A, taken B.C B.V S b (e + 2 ^ (2 * B.ℓ)) := by
  rintro f ⟨_, ⟨u, ⟨w, hw, bits, hu⟩, u', hu', rfl⟩, product⟩
  have disjoint : Disjoint B.G A := Finset.disjoint_left.2 fun v hv h => (Finset.mem_sdiff.1 (hA h)).2 (group hv)
  rw [Finset.prod_union disjoint, mul_comm (∏ v ∈ B.G, alg k (w v)), ← mul_assoc] at hu
  have load := (load_all (S := S₀ ∪ A) (Z := B.pending w A) (j := teamSize B.ℓ) hs
    (fun v => (hw v).mono (Finset.union_subset active (hA.trans Finset.sdiff_subset))) bits B.G
    (Finset.Subset.refl _)).mono (Nat.mul_le_mul_right _ B.card_group)
  exact (load.mul_right _).trans (run_team group active hs he hw bits A hA size) f ⟨_, mul_mem_state hu hu', product⟩

/-- The factors `i ∈ I` of a batch, whose teams `A i` are disjoint, are merged one after the other. -/
theorem merge_batch {ι : Type} {A : ι → Finset P} (size : ∀ i, (A i).card = teamSize B.ℓ)
    (disjoint : Pairwise (Disjoint on A)) (he : e < 2 ^ (4 * B.ℓ)) (I : Finset ι) (few : I.card ≤ 2 ^ B.ℓ)
    (group : B.G ⊆ S₀) (active : S₀ ⊆ S) (hA : ∀ i ∈ I, A i ⊆ S \ S₀) :
    (∏ i ∈ I, factors B.C B.V S (B.G ∪ A i)) * (∏ i ∈ I, ∏ b ∈ A i, taken B.C B.V S b e) ⇝[I.card * factorCost B.ℓ]
      B.merged S₀ I.card * ∏ i ∈ I, ∏ b ∈ A i, taken B.C B.V S b (e + 2 ^ (2 * B.ℓ)) := by
  classical
  induction I using Finset.induction_on generalizing S₀ with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact .of_subset (Set.singleton_subset_iff.2 one_mem_merged)
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi] at few ⊢
    have team := hA i (Finset.mem_insert_self i I)
    have earlier := ih (S₀ := S₀ ∪ A i) (by omega) (group.trans Finset.subset_union_left)
      (Finset.union_subset active (team.trans Finset.sdiff_subset)) fun i' hi' b hb => by
        have outside := Finset.mem_sdiff.1 (hA i' (Finset.mem_insert_of_mem hi') hb)
        have other : b ∉ A i := Finset.disjoint_left.1 (disjoint (ne_of_mem_of_not_mem hi' hi)) hb
        simp [outside, other]
    have last := absorb (s := I.card) group active team (size i) few he
    rw [Nat.succ_mul I.card, mul_mul_mul_comm]
    refine (earlier.mul_left _).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_right_comm (factors B.C B.V S (B.G ∪ A i))]
    exact last.mul_right _

end SumsOfProducts.Blocks.Batch
