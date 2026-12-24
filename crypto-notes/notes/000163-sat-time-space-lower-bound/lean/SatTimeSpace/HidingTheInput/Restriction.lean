import SatTimeSpace.HidingTheInput.Restriction.UnionBound
import SatTimeSpace.HidingTheInput.Restriction.ShortSeeds
/-!
# Restrictions of decision trees (Section 8.1)

`Restriction/UnionBound.lean` has the argument. It applies to any family that hides S given
positions with probability at most 1/r^S, and is used twice: here for the S-wise independent
families of Lemma 8.1, and in `Restriction/Runs.lean` for the family of the main proof.
-/
namespace SatTimeSpace
open HiddenBits Finset

/-- S positions are hidden with probability 1/r^S if they lie in distinct blocks, and otherwise
never. -/
theorem HiddenBits.Independent.rarely_hides {m r S : ℕ} {Seed : Type} {H : Seed → Fin m → Fin r}
    (independent : Independent S H) (P : Finset (Fin m × Fin r)) (size : #P = S) :
    Nat.card {seed // ∀ v ∈ P, v.2 = H seed v.1} * r ^ S ≤ Nat.card Seed := by
  rcases isEmpty_or_nonempty {seed // ∀ v ∈ P, v.2 = H seed v.1} with never | ⟨⟨seed₀, hides⟩⟩
  · rw [Nat.card_of_isEmpty, zero_mul]
    exact Nat.zero_le _
  have distinct : #(P.image Prod.fst) = S := size ▸ card_image_of_injOn fun v hv w hw same =>
    Prod.ext same (by rw [hides v hv, hides w hw, same])
  rw [← independent _ (H seed₀) distinct]
  refine Nat.mul_le_mul_right _ (Nat.card_congr (Equiv.subtypeEquivRight fun seed => ?_)).le
  rw [forall_mem_image]
  exact forall₂_congr fun v mem => by rw [hides v mem, eq_comm]

/-- **Lemma 8.1.** -/
theorem restriction_lemma : RestrictionLemma := by
  intro m r S β Seed _ _ trees H few shallow independent Good
  let Γ (seed : Seed) (v : Fin m × Fin r) := v.2 = H seed v.1
  have good (seed) (findFew : FindFew trees S (Γ seed)) : Good seed := fun X T tree => by
    rw [found, ← card_image_of_injective (f := fun i => (i, H seed i)) _ fun _ _ => congrArg Prod.fst]
    exact findFew (hide (H seed) X) (fun _ visible => ite_eq_right visible) T tree _
      (forall_mem_image.2 fun i mem => ⟨rfl, (mem_filter.1 mem).2⟩)
  refine ⟨le_trans (Nat.mul_le_mul_right _ ?_) (few_bad_seeds Γ few shallow independent.rarely_hides),
    fun large => (exists_seed Γ large few shallow independent.rarely_hides).imp good⟩
  exact Nat.card_le_card_of_injective (fun bad => ⟨bad.1, mt (good _) bad.2⟩)
    fun _ _ same => Subtype.ext (Subtype.mk.inj same)

end SatTimeSpace
