import SumsOfProducts.Blocks.Loading

/-!
# The turn of one member of a team (Step 3 of Lemma 14.4)

The member `b` knows everything in the current factor but the vector `β` on their own forehead. By interpolation, the
masks in the place of `b` are replaced by chains from `β`. Lemma 13.4 then splits the current factor. The member takes
over the terms of low degree in `β`, and in each other term at least half of the high degrees have fallen.

A term that is taken over leaves 1 as the current factor. So all terms go on to the next member, and there is no need to
stop early.
-/

noncomputable section

namespace SumsOfProducts.Blocks.Batch

open Degrees
open scoped Pointwise

variable {k R P : Type} [Field k] [CommRing R] [Algebra k R]

theorem mem_sumsOf_of_mem_sum {ι : Type} {I : Finset ι} {U : ι → Submodule k R} {𝒜 : Set R} {u : R}
    (hu : u ∈ ∑ i ∈ I, U i) (h : ∀ i ∈ I, ∀ t ∈ U i, t ∈ 𝒜) : u ∈ sumsOf I.card 𝒜 := by
  obtain ⟨t, rfl⟩ :=
    (Submodule.mem_iSup_finset_iff_exists_sum U u).1 (Submodule.sum_le_iff.2 (fun _ hi => le_biSup U hi) hu)
  exact sum_mem_sumsOf le_rfl fun i hi => h i hi _ (t i).2

variable [Fintype k] [DecidableEq P] {B : Batch k R P} {S high : Finset P} {b : P} {s j x : ℕ} {Z : Submodule k R}
  {β : Fin B.V → R}

/-- The digests after the masks in the place `j` have been replaced by chains from `β`. The member `b`, who does not
know `β`, no longer sees them. -/
def Digests.chained (M : B.Digests (insert b S)) (j x : ℕ) (hβ : ∀ u ∈ S, ∀ i, β i ∈ B.C u) (θ : k) : B.Digests S where
  α := M.α
  d v z := if z.1.val = j then chain x (M.α v) β (fun slot => M.d v (z.1, slot)) θ z.2 else M.d v z
  α_on v := (M.α_on v).mono (Finset.subset_insert b S)
  d_on v u hu ne z := by
    have masks := M.d_on v u (Finset.mem_insert_of_mem hu) ne
    dsimp only
    split_ifs
    exacts [chain_mem (M.α_on v u (Finset.mem_insert_of_mem hu) ne) (hβ u hu) (fun _ => masks _) _, masks z]

/-- Lemma 13.4, applied to the current factor. -/
theorem Digests.current_le (M : B.Digests (insert b S)) (hb : b ∉ B.G) (hj : j < teamSize B.ℓ) (hx : 0 < x)
    (hG : high ⊆ B.G) (hβ : ∀ u ∈ S, ∀ i, β i ∈ B.C u) (hZ : Z ≤ (B.C b).toSubmodule) {θ : k} (hθ : θ ≠ 0) :
    M.current (Z * aff k β ^ 2 ^ rounds B.ℓ) (j + 1) (degrees (rounds B.ℓ) (halfDegree (rounds B.ℓ) x) high) ≤
      (B.C b).toSubmodule * aff k β ^ 2 ^ (2 * B.ℓ) + ∑ T ∈ minorities high, (M.chained j x hβ θ).current
        ((knownTo B.C S).toSubmodule * Z) j (degrees (rounds B.ℓ) (halfDegree (rounds B.ℓ) x) T) := by
  have sees_α (v) (hv : v ∈ B.G) := M.α_on v b (Finset.mem_insert_self b S) fun e => hb (e ▸ hv)
  have sees_d (v) (hv : v ∈ B.G) := M.d_on v b (Finset.mem_insert_self b S) fun e => hb (e ▸ hv)
  obtain ⟨𝔪, h𝔪⟩ : ∃ 𝔪, aff k ((M.chained j x hβ θ).masks j) = 𝔪 := ⟨_, rfl⟩
  have one_𝔪 : 1 ≤ 𝔪 := h𝔪 ▸ one_le_aff
  have entry (v) (hv : v ∈ B.G) (z : Fin (teamSize B.ℓ) × Slot (rounds B.ℓ) B.V) (hz : j ≤ z.1.val) :
      (if z.1.val = j then chain x (M.α v) β (fun slot => M.d v (z.1, slot)) θ z.2 else M.d v z) ∈ 𝔪 :=
    h𝔪.le (mem_aff ((M.chained j x hβ θ).masks j) ⟨(v, z), hv, hz⟩)
  have kept : aff k (M.masks (j + 1)) ≤ 𝔪 := aff_le one_𝔪 fun ⟨(v, z), hv, (hz : j + 1 ≤ z.1.val)⟩ => by
    have same := entry v hv z (by omega)
    rwa [ite_eq_right (by omega)] at same
  have free : aff k β ≤ (knownTo B.C S).toSubmodule * 𝔪 :=
    (aff_le_subalgebra fun i => mem_knownTo.2 fun u hu => hβ u hu i).trans (le_mul_of_one_le_right' one_𝔪)
  have raise : 𝔪 ≤ (knownTo B.C S).toSubmodule * 𝔪 := le_mul_of_one_le_left' one_le_subalgebra
  have lowered := lower_degrees (L := rounds B.ℓ) (𝔞 := fun v => aff k (M.α v))
    (Nat.mul_pos (by omega) B.fits.pos) (by unfold groupSize; omega) B.card_group hG one_le_aff free
    (fun v hv => aff_le_subalgebra (sees_α v hv)) fun v hv =>
      chain_halves (d := fun slot => M.d v (⟨j, hj⟩, slot)) hx hθ (sees_α v hv) (fun _ => sees_d v hv _) free
        fun slot => raise <| by
          have new := entry v hv (⟨j, hj⟩, slot) le_rfl
          rwa [ite_eq_left rfl] at new
  refine le_of_eq_of_le (by rw [Digests.current, Digests.ofDegrees]; ring)
    ((mul_le_mul_right lowered (Z * aff k (M.masks (j + 1)) ^ ((teamSize B.ℓ - (j + 1)) * maskDegree B.ℓ))).trans ?_)
  rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (mul_le_mul' ?_ (aff_pow_mono B.fits.taken_le)) (Finset.sum_le_sum fun T _ => ?_)
  · exact mul_le_subalgebra
      (mul_le_subalgebra hZ (pow_le_subalgebra (aff_le_subalgebra fun z => sees_d _ z.2.1 _))) le_rfl
  have new : ((knownTo B.C S).toSubmodule * 𝔪) ^ maskDegree B.ℓ ≤ (knownTo B.C S).toSubmodule * 𝔪 ^ maskDegree B.ℓ :=
    (one_mul _).ge.trans (mul_pow_le_subalgebra_mul one_le_subalgebra le_rfl)
  refine (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' kept _) Z)
    (mul_le_mul_left new ((M.chained j x hβ θ).ofDegrees _))).trans (le_of_eq ?_)
  rw [Digests.current, h𝔪, show teamSize B.ℓ - j = teamSize B.ℓ - (j + 1) + 1 by omega]
  generalize teamSize B.ℓ - (j + 1) = used
  ring

variable (B) in
/-- The states in which at most half of the degrees in `high` are still high. -/
def lowered (S : Finset P) (s : ℕ) (Z : Submodule k R) (j x : ℕ) (high : Finset P) : Set R :=
  {f | ∃ T ∈ minorities high, f ∈ B.state S s Z j (degrees (rounds B.ℓ) (halfDegree (rounds B.ℓ) x) T)}

variable [DecidableEq k] [CharP k 2]

/-- The merged factors are a sum of polynomials in the chained digests. -/
theorem Digests.exists_chained (M : B.Digests (insert b S)) (j x : ℕ) (hβ : ∀ u ∈ S, ∀ i, β i ∈ B.C u)
    (hs : s < 2 ^ B.ℓ) {u : R} (hu : u ∈ M.store s) :
    ∃ f : k → R, (∀ θ, f θ ∈ (M.chained j x hβ θ).store s) ∧ ∑ θ : kˣ, f θ = u := by
  have start : (M.chained j x hβ 0).masks 0 = M.masks 0 := funext fun z => by
    simp only [Digests.masks, Digests.chained, chain_zero]
    split_ifs <;> rfl
  have curve (z) : (fun θ => (M.chained j x hβ θ).masks 0 z) ∈ curves k R (links (rounds B.ℓ)) := by
    by_cases e : z.1.2.1.val = j
    · simpa only [Digests.masks, Digests.chained, ite_eq_left e] using
        chain_mem_curves (k := k) (x := x) (α := M.α z.1.1) (β := β) (d := fun i => M.d z.1.1 (z.1.2.1, i)) z.1.2.2
    · simpa only [Digests.masks, Digests.chained, ite_eq_right e] using const_mem_curves (k := k) (M.d z.1.1 z.1.2)
  have low : links (rounds B.ℓ) * (s * (teamSize B.ℓ * maskDegree B.ℓ)) ≤ 2 ^ (8 * B.ℓ) := by
    rw [mul_left_comm]
    refine (Nat.mul_le_mul hs.le B.fits.masks_le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [Digests.store, ← start] at hu
  obtain ⟨f, mem, sum⟩ := interpolate (v := fun θ => (M.chained j x hβ θ).masks 0) curve (B.lt_card low) hu
  refine ⟨f, fun θ => ?_, sum⟩
  rw [Digests.store, show (M.chained j x hβ θ).ofDegrees = M.ofDegrees from rfl]
  exact mem θ

/-- The turn of `b`, once the bits on that forehead are in `β`. -/
theorem split_current (hb : b ∉ B.G) (hs : s < 2 ^ B.ℓ) (hj : j < teamSize B.ℓ) (hx : 0 < x) (hG : high ⊆ B.G)
    (hβ : ∀ u ∈ S, ∀ i, β i ∈ B.C u) (one_Z : 1 ≤ Z) (hZ : Z ≤ (B.C b).toSubmodule) :
    B.state (insert b S) s (Z * aff k β ^ 2 ^ rounds B.ℓ) (j + 1)
        (degrees (rounds B.ℓ) (halfDegree (rounds B.ℓ) x) high) ⇝[fieldBits B.ℓ + (groupSize B.ℓ + 1)]
      B.lowered S s ((knownTo B.C S).toSubmodule * Z) j x high *
        {t | t ∈ (B.C b).toSubmodule * aff k β ^ 2 ^ (2 * B.ℓ)} := by
  rintro _ ⟨M, u, hu, u', hu', rfl⟩
  obtain ⟨f, mem, rfl⟩ := M.exists_chained j x hβ hs hu'
  have count : 1 + (minorities high).card * 1 ≤ 2 ^ (groupSize B.ℓ + 1) := by
    have : (minorities high).card ≤ 2 ^ high.card := (Finset.card_filter_le _ _).trans (Finset.card_powerset _).le
    have := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_add_one_of_le ((Finset.card_le_card hG).trans B.card_group))
    omega
  rw [Finset.mul_sum, pow_add]
  refine sumsOf_mono (Nat.mul_le_mul B.card_units_le count) le_rfl (sum_mem_sumsOf_mul fun θ _ => ?_)
  obtain ⟨t, ht, rest, hrest, rfl⟩ :=
    Submodule.mem_sup.1 (M.current_le hb hj hx hG hβ hZ θ.ne_zero hu)
  rw [add_mul]
  refine add_mem_sumsOf (subset_sumsOf Nat.one_pos ⟨1 * f θ, ⟨∅, by simp [mem_minorities], ?_⟩, t, ht, by ring⟩)
    (mul_mem_sumsOf (S := {u | u * f θ ∈ B.lowered S s ((knownTo B.C S).toSubmodule * Z) j x high})
      (mem_sumsOf_of_mem_sum hrest fun T hT u hu => ⟨T, hT, _, u, hu, f θ, mem θ, rfl⟩)
      (subset_sumsOf Nat.one_pos (Set.mem_singleton (f θ))) ?_)
  · exact mul_mem_state (Submodule.one_le.1 (one_le_mul one_le_subalgebra one_Z)) ⟨_, mem θ⟩
  · rintro u hu _ rfl
    exact ⟨u * f θ, hu, 1, Submodule.one_le.1 (one_le_mul one_le_subalgebra one_le_aff_pow), mul_one _⟩

/-- The whole turn of the member `b`. -/
theorem turn {S' : Finset P} {e : ℕ} {w : Fin B.V → R} (hb : b ∉ S) (group : B.G ⊆ S) (active : S ⊆ S')
    (hs : s < 2 ^ B.ℓ) (he : e < 2 ^ (4 * B.ℓ)) (hj : j < teamSize B.ℓ) (hx : 0 < x) (hG : high ⊆ B.G)
    (hw : OnForehead B.C S' b w) (bits : ∀ i, IsIdempotentElem (w i)) (one_Z : 1 ≤ Z) (hZ : Z ≤ (B.C b).toSubmodule) :
    B.state (insert b S) s (Z * alg k w) (j + 1) (degrees (rounds B.ℓ) (halfDegree (rounds B.ℓ) x) high) *
        taken B.C B.V S' b e ⇝[turnCost B.ℓ]
      B.lowered S s ((knownTo B.C S).toSubmodule * Z) j x high * taken B.C B.V S' b (e + 2 ^ (2 * B.ℓ)) := by
  refine (load_member he hw bits).trans fun f ⟨β, hβ, hf⟩ => ?_
  have seen (u) (hu : u ∈ S) := hβ u (active hu) fun e => hb (e ▸ hu)
  refine ((split_current (fun h => hb (group h)) hs hj hx hG seen one_Z hZ).mul_right _).mono_right ?_ f hf
  rw [mul_assoc]
  refine Set.mul_subset_mul_left ?_
  rintro _ ⟨t, ht, t', ht', rfl⟩
  have product : (B.C b).toSubmodule * aff k β ^ 2 ^ (2 * B.ℓ) * ((B.C b).toSubmodule * aff k β ^ e) ≤
      (B.C b).toSubmodule * aff k β ^ (e + 2 ^ (2 * B.ℓ)) := by
    rw [mul_mul_mul_comm, add_comm e, pow_add]
    exact mul_le_mul_left (mul_le_subalgebra le_rfl le_rfl) _
  exact ⟨β, hβ, product (Submodule.mul_mem_mul ht ht')⟩

end SumsOfProducts.Blocks.Batch
