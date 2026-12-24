import BlockCiphers.SumsOfProducts.NumberOnTheForehead.PlayersAndMergingStates

/-! The next state of merging (`Stage.next`) replaces the masks of index `j` by chains and lowers the degree for at
least half of the old players whose degree is still high. This shrinks the potential. Each resulting summand lies in
a next state or has bounded degree in the new player's vector (`Stage.rest_mul_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {K R P : Type} [Field K] [CommRing R] [Algebra K R] {C : P → Subalgebra K R} {p : Params} {S : Set P}
  {G : Finset P} {X : Set P} {B : Fin p.q → P} {V : ℕ} {j : Fin p.q}

namespace Stage
variable (t : Stage C p S G X B V j) {β : Fin V → R}

/-- The old players whose degree remains high; this set is called `G'`. -/
def high : Finset P := G.filter fun v => t.n v < p.Λ

/-- The subsets of `G'` that contain at least half of its elements. -/
def halves : Finset (Finset P) := t.high.powerset.filter fun T => t.high.card ≤ 2 * T.card

theorem high_subset : t.high ⊆ G := Finset.filter_subset _ _

theorem card_halves : t.halves.card ≤ 2 ^ G.card :=
  (Finset.card_filter_le _ _).trans <| (Finset.card_powerset _).trans_le <|
    Nat.pow_le_pow_right two_pos (Finset.card_le_card t.high_subset)

/-- When the degrees are lowered for half of `G'`, the potential shrinks by the factor `1 - 1 / 2Λ`. -/
theorem potential_step [DecidableEq P] (T : t.halves) :
    (∑ v ∈ G, (p.Λ - if v ∈ T.1 then t.n v + 1 else t.n v)) * (2 * p.Λ) ≤
      (∑ v ∈ G, (p.Λ - t.n v)) * (2 * p.Λ - 1) := by
  obtain ⟨hT, hcard⟩ := Finset.mem_filter.1 T.2
  have hT := Finset.mem_powerset.1 hT
  have drop : ∑ v ∈ G, (p.Λ - t.n v) = ∑ v ∈ G, (p.Λ - if v ∈ T.1 then t.n v + 1 else t.n v) + T.1.card := by
    rw [Finset.card_eq_sum_ite (hT.trans t.high_subset), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · have := (Finset.mem_filter.1 (hT hv)).2
      omega
    · rfl
  have bound : ∑ v ∈ G, (p.Λ - t.n v) ≤ T.1.card * (2 * p.Λ) :=
    calc ∑ v ∈ G, (p.Λ - t.n v) = ∑ v ∈ t.high, (p.Λ - t.n v) := (Finset.sum_filter_of_ne fun v _ h => by omega).symm
      _ ≤ t.high.card * p.Λ := Finset.sum_le_card_nsmul _ _ _ fun v _ => Nat.sub_le _ _
      _ ≤ 2 * T.1.card * p.Λ := Nat.mul_le_mul_right _ hcard
      _ = T.1.card * (2 * p.Λ) := by ac_rfl
  rw [Nat.mul_sub_one]
  refine Nat.le_sub_of_add_le ((Nat.add_le_add_left bound _).trans_eq ?_)
  rw [← add_mul, ← drop]

/-- The masks `d(θ)`, in which the masks of index `j` are replaced by the chains. -/
def mask (β : Fin V → R) (θ : R) (v : P) : Fin p.q → MaskIdx p.L V → R :=
  Function.update (t.d v) j (masked p.L (t.α v) β (t.d v j) θ (p.D (t.n v)))

theorem mask_zero (β : Fin V → R) : t.mask β 0 = t.d := by
  funext v
  rw [mask, masked_zero, Function.update_eq_self]

theorem isPolyFun_mask (β : Fin V → R) (v : P) (j' : Fin p.q) (k : MaskIdx p.L V) :
    IsPolyFun (steps p.L) fun θ => t.mask β θ v j' k := by
  obtain rfl | h := eq_or_ne j' j
  · simpa only [mask, Function.update_self] using isPolyFun_masked _ _ _ _ _
  · simpa only [mask, Function.update_of_ne h] using IsPolyFun.const _ _

theorem mask_mem (hβ : ∀ i, β i ∈ known C (S \ {B j})) (θ : K) {v : P} (hv : v ∈ G) (j' : Fin p.q) (k : MaskIdx p.L V) :
    t.mask β (algebraMap K R θ) v j' k ∈ known C (S \ insert v (if j' < j.val + 1 then insert (B j') X else X)) := by
  obtain rfl | h := eq_or_ne j' j
  · rw [mask, Function.update_self, ite_eq_left (Nat.lt_succ_self _)]
    refine masked_mem (fun i => known_anti C ?_ (t.α_mem v hv i)) (fun i => known_anti C ?_ (hβ i))
      (fun k => known_anti C ?_ (t.d_mem v hv j' k)) θ _ k
    all_goals grind
  · rw [mask, Function.update_of_ne h]
    refine known_anti C ?_ (t.d_mem v hv j' k)
    grind

/-- The space spanned by `1` and those masks `d(θ)` whose index is at most `j`. -/
def maskSpace (β : Fin V → R) (θ : R) : Submodule K R :=
  aff K fun k : G × {j' : Fin p.q // j' < j.val + 1} × MaskIdx p.L V => t.mask β θ k.1 k.2.1 k.2.2

theorem masked_mem_maskSpace (β : Fin V → R) (θ : R) {v : P} (hv : v ∈ G) (k : MaskIdx p.L V) :
    masked p.L (t.α v) β (t.d v j) θ (p.D (t.n v)) k ∈ t.maskSpace β θ := by
  have : _ ∈ t.maskSpace β θ := mem_aff _ (⟨v, hv⟩, ⟨j, Nat.lt_succ_self _⟩, k)
  simpa only [mask, Function.update_self] using this

theorem aff_le_maskSpace (β : Fin V → R) (θ : R) :
    aff K (fun k : G × {j' : Fin p.q // j' < j.val} × MaskIdx p.L V => t.d k.1 k.2.1 k.2.2) ≤ t.maskSpace β θ := by
  refine aff_le.2 ⟨one_le_aff _, fun ⟨v, ⟨j', hj⟩, k⟩ => ?_⟩
  have : _ ∈ t.maskSpace β θ := mem_aff _ (v, ⟨j', Nat.lt_succ_of_lt hj⟩, k)
  simpa only [mask, Function.update_of_ne (Fin.ne_of_lt hj)] using this

/-- The `(j + 1)`-state that has the masks `d(θ)` and lowered degrees for the players in `T`. -/
def next [DecidableEq P] (hβ : ∀ i, β i ∈ known C (S \ {B j})) (θ : K) (T : t.halves) :
    Stage C p S G X B V (j + 1) where
  α := t.α
  d := t.mask β (algebraMap K R θ)
  w := t.w
  n v := if v ∈ T.1 then t.n v + 1 else t.n v
  α_mem := t.α_mem
  d_mem _ := t.mask_mem hβ θ
  w_mem := t.w_mem
  n_le v hv := by
    split_ifs with h
    · exact (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 T.2).1 h)).2
    · exact t.n_le v hv
  potential := by
    rw [pow_succ', ← mul_assoc _ (2 * p.Λ), pow_succ, ← mul_assoc (p.g * p.Λ)]
    exact (Nat.mul_le_mul_right _ (t.potential_step T)).trans <|
      (mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ t.potential)

/-- The space `𝒰`, made of those factors of the space of the unit that belong neither to `B j` nor to `G'`. -/
def rest : Submodule K R :=
  (known C (G ∪ B '' {j' | j.val ≤ j'})).toSubmodule *
    (∏ j' : Fin p.q with j.val + 1 ≤ j'.val, (alg K (t.w j')).toSubmodule) *
      aff K (fun k : G × {j' : Fin p.q // j' < j.val} × MaskIdx p.L V => t.d k.1 k.2.1 k.2.2) ^ (j * p.E) *
        ∏ v ∈ G with ¬t.n v < p.Λ, aff K (t.α v) ^ p.D (t.n v)

theorem space_eq : t.space = t.rest * (∏ v ∈ t.high, aff K (t.α v) ^ p.D (t.n v)) * (alg K (t.w j)).toSubmodule := by
  have split : (Finset.univ.filter fun j' : Fin p.q => j.val ≤ j'.val) =
      insert j (Finset.univ.filter fun j' : Fin p.q => j.val + 1 ≤ j'.val) := by grind
  rw [space, rest, high, split, Finset.prod_insert (by simp),
    ← Finset.prod_filter_mul_prod_filter_not G fun v => t.n v < p.Λ]
  ac_rfl

/-- In the summand indexed by `T`, the unit belongs to the space of the next state. -/
theorem rest_mul_le_next [DecidableEq P] (hp : p.Valid) (hβ : ∀ i, β i ∈ known C (S \ {B j})) (θ : K) (T : t.halves) :
    t.rest * ((known C (G ∪ B '' {j' | j.val + 1 ≤ j'})).toSubmodule * t.maskSpace β (algebraMap K R θ) ^ p.E *
      ∏ v ∈ t.high, aff K (t.α v) ^ if v ∈ T.1 then lower p.L (p.D (t.n v)) else p.D (t.n v)) ≤
        (t.next hβ θ T).space := by
  have hT := Finset.mem_powerset.1 (Finset.mem_filter.1 T.2).1
  have regroup (a b c d e f g : Submodule K R) : a * b * c * d * (e * f * g) = a * e * b * (c * f) * (d * g) := by
    ac_rfl
  rw [rest, regroup, space, add_mul, one_mul, pow_add,
    ← Finset.prod_filter_not_mul_prod_filter G fun v => t.n v < p.Λ]
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_toSubmodule (known_anti C ?_) le_rfl) le_rfl)
    (mul_le_mul' (pow_le_pow_left' (t.aff_le_maskSpace β _) _) le_rfl))
    (mul_le_mul' (Finset.prod_le_prod fun v hv => aff_pow_mono _ ?_)
      (Finset.prod_le_prod fun v _ => aff_pow_mono _ ?_))
  · grind
  · have : v ∉ T.1 := fun h => (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 (hT h)).2
    simp [next, this]
  · by_cases h : v ∈ T.1 <;> simp [next, h, hp.lower_le]

variable (hB : Seating p S G X B)
include hB

theorem α_mem_new {v : P} (hv : v ∈ G) (i : Fin V) : t.α v i ∈ C (B j) :=
  known_le C (by grind [Seating]) (t.α_mem v hv i)

theorem d_mem_new {v : P} (hv : v ∈ G) {j' : Fin p.q} (k : MaskIdx p.L V) : t.d v j' k ∈ C (B j) := by
  refine known_le C ?_ (t.d_mem v hv j' k)
  have := hB.inj.eq_iff (a := j) (b := j')
  grind [Seating]

theorem rest_le : t.rest ≤ (C (B j)).toSubmodule := by
  refine mul_le_toSubmodule (mul_le_toSubmodule (mul_le_toSubmodule ?_ (prod_le_toSubmodule fun j' hj' => ?_))
    (aff_pow_le_toSubmodule (fun k => t.d_mem_new hB k.1.2 _) _))
    (prod_le_toSubmodule fun v hv => aff_pow_le_toSubmodule (t.α_mem_new hB (Finset.mem_filter.1 hv).1) _)
  · exact known_le C (.inr ⟨j, Nat.le_refl _, rfl⟩)
  · refine alg_le.2 fun i => known_le C ?_ (t.w_mem j' i).2
    have := hB.inj.eq_iff (a := j) (b := j')
    grind [Seating]

/-- The inclusion that lowers the degree, after multiplication by `𝒰`. -/
theorem rest_mul_le [DecidableEq P] (hp : p.Valid) (hV : V ≤ p.Vmax) (ht : t.high.Nonempty)
    (hβ : ∀ i, β i ∈ known C (S \ {B j})) {θ : K} (hθ : θ ≠ 0) :
    t.rest * (∏ v ∈ t.high, aff K (t.α v) ^ p.D (t.n v)) * aff K β ^ 2 ^ p.L ≤
      (C (B j)).toSubmodule * aff K β ^ p.N ⊔ ⨆ T, (t.next hβ θ T).space := by
  have hg : t.high.card ≤ p.g := (Finset.card_le_card t.high_subset).trans hB.card_le
  have later (i) : β i ∈ known C (G ∪ B '' {j' | j.val + 1 ≤ j'}) := by
    refine known_anti C ?_ (hβ i)
    have := fun j' => hB.inj.eq_iff (a := j') (b := j)
    grind [Seating]
  have low := aff_pow_mul_prod_le (W := t.maskSpace β (algebraMap K R θ)) hp.one_le_L ht hθ (fun v _ => hp.le_D (t.n v))
    (fun v hv => t.α_mem_new hB (t.high_subset hv)) (fun v hv => t.d_mem_new hB (t.high_subset hv)) later
    (one_le_aff _) fun v hv => t.masked_mem_maskSpace β _ (t.high_subset hv)
  rw [mul_assoc, mul_comm (∏ v ∈ t.high, _)]
  refine (mul_le_mul_right low _).trans ?_
  rw [Submodule.mul_sup, ← mul_assoc]
  refine sup_le_sup (mul_le_mul' (mul_le_toSubmodule (t.rest_le hB) le_rfl) (aff_pow_mono β ?_)) ?_
  · refine le_trans (Nat.mul_le_mul hg ?_) hp.le_N
    rw [width_eq, width_eq]
    gcongr
  · simp only [Submodule.mul_iSup]
    refine iSup₂_le fun T hT => le_iSup_of_le ⟨T, hT⟩ (le_trans ?_ (t.rest_mul_le_next hp hβ θ ⟨T, hT⟩))
    exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right
      (pow_le_pow_right' (one_le_aff _) (Nat.mul_le_mul_left _ hg)) _) _) _

end Stage

end Pke.Keys.Forehead
