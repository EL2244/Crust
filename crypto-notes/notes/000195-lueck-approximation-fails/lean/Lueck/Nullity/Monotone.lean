import Lueck.Background.PGroups
import Lueck.Nullity.Basic
import Lueck.Nullity.Chains

/-!
# Lemma 3.2: why the limits exist

The group `N / N'` acts on the kernel at `N'` by left translation, and the fixed vectors come from the kernel at `N`.
Nothing here depends on the matrix or on the group.
-/

noncomputable section

open Filter Module

namespace Lueck

variable {k Γ I J : Type*} [Field k] [Group Γ] [Fintype J] (M : Matrix I J (MonoidAlgebra k Γ))

/-- The equations translate on the right, so the group of the cover acts on their solutions by translation on the
left. -/
def translate (N : Subgroup Γ) [N.Normal] : Representation k (Γ ⧸ N) (kernel M N) where
  toFun x :=
    { toFun f := ⟨fun j g => f.1 j (x⁻¹ * g),
        mem_kernel.2 fun i g => by simpa only [mul_assoc] using mem_kernel.1 f.2 i (x⁻¹ * g)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

variable {p : ℕ} [Fact p.Prime] [CharP k p] {N N' : Subgroup Γ} [N.Normal] [N'.Normal] [N'.FiniteIndex]

theorem nullity_le_relIndex_mul (le : N' ≤ N) (hp : ∃ e, N'.relIndex N = p ^ e) :
    nullity M N' ≤ N'.relIndex N * nullity M N := by
  have := Subgroup.finiteIndex_of_le le
  let P := N.map (QuotientGroup.mk' N')
  let ρ : Representation k P (kernel M N') := (translate M N').comp P.subtype
  have descends (f : ρ.invariants) (j : J) (g g' : Γ) (e : (g : Γ ⧸ N) = g') : f.1.1 j g = f.1.1 j g' := by
    have fixed := f.2 ⟨_, g' / g, QuotientGroup.eq_iff_div_mem.1 e.symm, rfl⟩
    simpa [ρ, translate] using congrFun₂ (congrArg Subtype.val fixed) j g'
  let descend : ρ.invariants →ₗ[k] kernel M N :=
    { toFun f := ⟨fun j g => f.1.1 j g.out, mem_kernel.2 fun i g => by
        have (j : J) (γ : Γ) := descends f j (g * γ).out (g.out * γ) (by simp)
        simpa only [this, QuotientGroup.mk_mul] using mem_kernel.1 f.1.2 i g.out⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have injective : Function.Injective descend := fun f f' e => by
    ext j g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    rw [descends f j g (g : Γ ⧸ N).out (by simp), descends f' j g (g : Γ ⧸ N).out (by simp)]
    exact congrFun₂ (congrArg Subtype.val e) j g
  rw [← card_map_mk'] at hp ⊢
  exact (finrank_le_card_mul_finrank_invariants ρ (IsPGroup.iff_card.2 hp)).trans
    (Nat.mul_le_mul_left _ (LinearMap.finrank_le_finrank_of_injective injective))

/-- **Lemma 3.2.** -/
theorem normalizedNullity_le (le : N' ≤ N) (hp : ∃ e, N'.relIndex N = p ^ e) :
    normalizedNullity M N' ≤ normalizedNullity M N := by
  have := Subgroup.finiteIndex_of_le le
  rw [normalizedNullity, normalizedNullity, div_le_div_iff₀ (index_cast_pos N') (index_cast_pos N),
    ← Subgroup.relIndex_mul_index le]
  exact_mod_cast (Nat.mul_le_mul_right N.index (nullity_le_relIndex_mul M le hp)).trans_eq (by ring)

theorem normalizedNullity_le_of_hasPowerIndex (le : N' ≤ N) (hp : HasPowerIndex p N') :
    normalizedNullity M N' ≤ normalizedNullity M N := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.relIndex_mul_index le).trans he))
  exact normalizedNullity_le M le ⟨a, ha⟩

variable {c c' : ResidualChain Γ}

theorem ResidualChain.IsPChain.antitone (hc : c.IsPChain p) : Antitone fun n => normalizedNullity M (c.term n) :=
  fun _ n h => normalizedNullity_le_of_hasPowerIndex M (c.antitone h) (hc n)

/-- Along a chain whose indices are powers of `p`, the normalized nullities decrease to a limit. -/
theorem ResidualChain.IsPChain.exists_hasLimit (hc : c.IsPChain p) : ∃ L, HasLimit M c L :=
  ⟨_, tendsto_atTop_ciInf (hc.antitone M) ⟨0, by rintro _ ⟨n, rfl⟩; exact normalizedNullity_nonneg M _⟩⟩

variable {M} {L L' : ℝ}

theorem HasLimit.nonneg (h : HasLimit M c L) : 0 ≤ L := ge_of_tendsto' h fun _ => normalizedNullity_nonneg M _

/-- The limit is smallest along a cofinal chain. -/
theorem HasLimit.le_of_isCofinal (h' : HasLimit M c' L') (h : HasLimit M c L) (hc' : c'.IsCofinal p)
    (hc : c.IsPChain p) : L' ≤ L := by
  refine ge_of_tendsto' h fun n => ?_
  obtain ⟨m, hm⟩ := hc'.2 (c.term n) inferInstance (hc n)
  exact ((hc'.1.antitone M).le_of_tendsto h' m).trans (normalizedNullity_le_of_hasPowerIndex M hm (hc'.1 m))

end Lueck
