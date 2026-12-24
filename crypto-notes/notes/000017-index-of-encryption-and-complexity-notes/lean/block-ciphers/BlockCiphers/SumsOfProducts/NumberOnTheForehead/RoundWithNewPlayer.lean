import BlockCiphers.SumsOfProducts.NumberOnTheForehead.NextMergingState

/-! One round of the reduction to number-on-the-forehead form uses a single new player. Either this player receives
the unit, or the degree of the unit is lowered and the next state is reached (`red_round`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

variable {K Y R P : Type} [Field K] [CommRing R] [Algebra K R] (μ : Gauge K Y R)
  {C : P → Subalgebra K R} {p : Params} {S : Set P} {G : Finset P} {X : Set P} {B : Fin p.q → P} {V s e : ℕ}

/-- A round ends in a state after one further unit, or in a `(j + 1)`-state. -/
private def outcome (C : P → Subalgebra K R) (p : Params) (S : Set P) (G : Finset P) (X : Set P) (B : Fin p.q → P)
    (V s e : ℕ) (j : Fin p.q) : Set (Sized (Y → R)) :=
  store μ C p S G (X ∪ Set.range B) V (s + 1) * load μ C S (B j) V (e + p.N) ∪
    ⋃ t' : Stage C p S G X B V (j + 1), t'.state μ s * load μ C S (B j) V e

variable {j : Fin p.q} (t : Stage C p S G X B V j) {β : Fin V → R}

/-- With the masks `d(θ)`, the merged family counts as a merged family after one further unit. -/
private theorem atom_subset_store (hβ : ∀ i, β i ∈ known C (S \ {B j})) (θ : K) :
    μ.atom (storeSpace C G t.α (t.mask β (algebraMap K R θ)) (s * (p.q * p.E)) (s * p.D p.Λ)) ⊆
      store μ C p S G (X ∪ Set.range B) V (s + 1) := by
  have hd : ∀ v ∈ G, ∀ j' k, t.mask β (algebraMap K R θ) v j' k ∈ known C (S \ insert v (X ∪ Set.range B)) :=
    fun v hv j' k => known_anti C (by grind) (t.mask_mem hβ θ hv j' k)
  refine Set.subset_iUnion₂_of_subset t.α _ (Set.subset_iUnion₂_of_subset t.α_mem hd (μ.atom_mono ?_))
  exact mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod fun v _ => aff_pow_mono _ (by gcongr; omega)))
    (aff_pow_mono _ (by gcongr; omega))

/-- Splitting the unit according to the lowering of the degree. -/
private theorem red_lower (hp : p.Valid) (hV : V ≤ p.Vmax) (hB : Seating p S G X B) (ht : t.high.Nonempty)
    (hβ : ∀ i, β i ∈ known C (S \ {B j})) (θ : Kˣ) :
    Red (μ.atom (t.rest * (∏ v ∈ t.high, aff K (t.α v) ^ p.D (t.n v)) * aff K β ^ 2 ^ p.L) *
        (μ.atom (storeSpace C G t.α (t.mask β (algebraMap K R θ)) (s * (p.q * p.E)) (s * p.D p.Λ)) *
          μ.atom ((C (B j)).toSubmodule * aff K β ^ e)))
      (outcome μ C p S G X B V s e j) (p.g + 1) (1 + 1) := by
  classical
  have card : Fintype.card (Option t.halves) ≤ 2 ^ (p.g + 1) := by
    have := t.card_halves.trans (Nat.pow_le_pow_right two_pos hB.card_le)
    have := Nat.two_pow_pos p.g
    rw [Fintype.card_option, Fintype.card_coe, pow_succ]
    omega
  have split := μ.red_iSup card <| (t.rest_mul_le hB hp hV ht hβ θ.ne_zero).trans_eq
    (iSup_option_elim _ fun T => (t.next hβ θ T).space).symm
  refine (split.mul_right _).trans (c' := 0) (.iUnion_mul fun T => ?_)
  obtain _ | T := T
  · rw [mul_left_comm]
    refine ((μ.red_mul _ _).mul_left _).mono_right (Set.subset_union_of_subset_left
      (Set.mul_subset_mul (atom_subset_store μ t hβ θ) (Set.subset_iUnion₂_of_subset β hβ (μ.atom_mono ?_))) _)
    rw [Option.elim_none, mul_mul_mul_comm, ← pow_add, add_comm]
    exact mul_le_mul' (mul_le_toSubmodule le_rfl le_rfl) le_rfl
  · refine (Red.of_subset (Set.subset_union_of_subset_right (Set.subset_iUnion_of_subset (t.next hβ θ T) ?_) _)).mono
      le_rfl zero_le_one
    rw [← mul_assoc]
    exact Set.mul_subset_mul_left (Set.subset_iUnion₂_of_subset β hβ subset_rfl)

variable [Fintype K]

/-- Substituting `d(θ)` for the masks `d` in the merged family. -/
private theorem red_remask (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hs : s < p.m) (β : Fin V → R) :
    Red (μ.atom (storeSpace C G t.α t.d (s * (p.q * p.E)) (s * p.D p.Λ)))
      (⋃ θ : Kˣ, μ.atom (storeSpace C G t.α (t.mask β (algebraMap K R θ)) (s * (p.q * p.E)) (s * p.D p.Λ)))
      p.lam 1 := by
  rw [← t.mask_zero β]
  refine μ.red_mask (v := fun θ (k : G × Fin p.q × MaskIdx p.L V) => t.mask β θ k.1 k.2.1 k.2.2) hK.le _
    (fun k => t.isPolyFun_mask β _ _ _) (lt_of_le_of_lt ?_ (hp.mask_field.trans_eq hK.symm))
  gcongr

theorem red_round [CharP K 2] (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hV : 1 ≤ V) (hV' : V ≤ p.Vmax)
    (hB : Seating p S G X B) (hs : s < p.m) {e : ℕ} (he : e < 2 ^ p.a') (j : Fin p.q) (t : Stage C p S G X B V j)
    (ht : ∃ v ∈ G, t.n v < p.Λ) :
    Red (t.state μ s * load μ C S (B j) V e)
      (store μ C p S G (X ∪ Set.range B) V (s + 1) * load μ C S (B j) V (e + p.N) ∪
        ⋃ t' : Stage C p S G X B V (j + 1), t'.state μ s * load μ C S (B j) V e)
      (2 * p.lam + p.g + 1) 5 := by
  refine .mul_iUnion fun β₀ => .mul_iUnion fun hβ₀ => ?_
  have hQ : 2 ^ p.a' * Fintype.card (Fin V) ≤ 2 ^ p.L :=
    (Nat.mul_le_mul_left _ ((Fintype.card_fin V).trans_le hV')).trans hp.load_le
  have loaded := μ.red_load hK.le (C (B j)).toSubmodule (t.rest * ∏ v ∈ t.high, aff K (t.α v) ^ p.D (t.n v)) β₀
    (fun i => (t.w_mem j i).1) he (hV.trans_eq (Fintype.card_fin V).symm)
    ((Nat.succ_le_succ hQ).trans_lt (hp.load_field.trans_eq hK.symm))
  rw [Stage.state, t.space_eq, mul_right_comm, mul_comm (μ.atom _) (μ.atom (_ * aff K β₀ ^ e))]
  refine ((loaded.mul_right _).trans (.iUnion_mul fun a => ?_)).mono (c := p.lam + (p.lam + (p.g + 1)))
    (σ := 2 + (1 + (1 + 1))) (by omega) le_rfl
  have hβ (i) : (β₀ + a • t.w j) i ∈ known C (S \ {B j}) := add_mem (hβ₀ i) (Subalgebra.smul_mem _ (t.w_mem j i).2 a)
  refine ((red_remask μ t hp hK hs (β₀ + a • t.w j)).mul_left _).trans (.mul_iUnion fun θ => ?_)
  refine (red_lower μ t hp hV' hB (Finset.filter_nonempty_iff.2 ht) hβ θ).mono_left ?_
  rw [mul_rotate, mul_assoc]
  exact Set.mul_subset_mul_right (μ.atom_mono (mul_le_mul' le_rfl (aff_pow_mono _ hQ)))

end Pke.Keys.Forehead
