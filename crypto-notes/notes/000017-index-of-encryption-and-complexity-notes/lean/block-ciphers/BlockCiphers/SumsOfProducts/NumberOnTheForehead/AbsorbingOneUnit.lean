import BlockCiphers.SumsOfProducts.NumberOnTheForehead.RoundWithNewPlayer

/-! A unit is either merged into the family of its group or passed to a new player (`red_absorb`). There is one
round for each new player. After the last round every degree of the unit is low, so it can be multiplied into the
merged family (`store`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

variable {K Y R P : Type} [Field K] [CommRing R] [Algebra K R] (μ : Gauge K Y R)
  {C : P → Subalgebra K R} {p : Params} {S : Set P} {G : Finset P} {X : Set P} {B : Fin p.q → P} {V s : ℕ}

theorem storeSpace_mul_le {q L : ℕ} (α : P → Fin V → R) (d : P → Fin q → MaskIdx L V → R) (e₁ e₁' e₂ e₂' : ℕ) :
    storeSpace C G α d e₁ e₁' * storeSpace C G α d e₂ e₂' ≤ storeSpace C G α d (e₁ + e₂) (e₁' + e₂') := by
  simp only [storeSpace, pow_add, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (known C G).toSubmodule]
  exact mul_le_mul_left (mul_le_mul_left (mul_le_toSubmodule le_rfl le_rfl) _) _

/-- When all degrees are low, the unit belongs to the space of a merged family, since the words that remain
are known to `G`. -/
theorem Stage.space_le_storeSpace (hB : Seating p S G X B) {j : ℕ} (hj : j ≤ p.q) (t : Stage C p S G X B V j)
    (ht : ∀ v ∈ G, t.n v = p.Λ) : t.space ≤ storeSpace C G t.α t.d (p.q * p.E) (p.D p.Λ) := by
  have hw (j' : Fin p.q) : alg K (t.w j') ≤ known C G := alg_le.2 fun i =>
    known_anti C (Set.subset_sdiff_singleton hB.subset (hB.notMem_group j')) (t.w_mem j' i).2
  rw [Stage.space, storeSpace, mul_right_comm]
  refine mul_le_mul' (mul_le_mul' (mul_le_toSubmodule (known_anti C Set.subset_union_left)
    (prod_le_toSubmodule fun j' _ => hw j')) (Finset.prod_congr rfl fun v hv => by rw [ht v hv]).le) ?_
  refine (pow_le_pow_left' (aff_le.2 ⟨one_le_aff _, fun k => ?_⟩) _).trans
    (aff_pow_mono _ (Nat.mul_le_mul_right _ hj))
  exact mem_aff (fun k : G × Fin p.q × MaskIdx p.L V => t.d k.1 k.2.1 k.2.2) (k.1, k.2.1, k.2.2)

/-- The case where all degrees are low: the unit is multiplied into the merged family. -/
theorem red_state_low (hB : Seating p S G X B) {j : ℕ} (hj : j ≤ p.q) (t : Stage C p S G X B V j)
    (ht : ∀ v ∈ G, t.n v = p.Λ) : Red (t.state μ s) (store μ C p S G (X ∪ Set.range B) V (s + 1)) 0 1 := by
  have hd : ∀ v ∈ G, ∀ j' k, t.d v j' k ∈ known C (S \ insert v (X ∪ Set.range B)) := fun v hv j' k => by
    refine known_anti C (Set.sdiff_subset_sdiff_right (Set.insert_subset_insert ?_)) (t.d_mem v hv j' k)
    split_ifs
    · exact Set.insert_subset (.inr ⟨j', rfl⟩) Set.subset_union_left
    · exact Set.subset_union_left
  refine (μ.red_mul _ _).mono_right (Set.subset_iUnion₂_of_subset t.α t.d (Set.subset_iUnion₂_of_subset t.α_mem hd ?_))
  rw [Nat.succ_mul, Nat.succ_mul, mul_comm]
  exact μ.atom_mono ((mul_le_mul_right (t.space_le_storeSpace hB hj ht) _).trans (storeSpace_mul_le ..))

/-- Once the last new player has been treated, every degree is low. -/
theorem Stage.n_eq (hp : p.Valid) (t : Stage C p S G X B V p.q) : ∀ v ∈ G, t.n v = p.Λ := fun v hv => by
  have h : ∑ v ∈ G, (p.Λ - t.n v) < 1 :=
    Nat.lt_of_mul_lt_mul_right ((t.potential.trans_lt hp.rounds).trans_eq (one_mul _).symm)
  have := Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 h) v hv
  have := t.n_le v hv
  omega

variable [Fintype K] [CharP K 2]

/-- The reduction for a `j`-state, by downward induction on `j`. -/
theorem red_state (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hV : 1 ≤ V) (hV' : V ≤ p.Vmax)
    (hB : Seating p S G X B) (hs : s < p.m) {e : ℕ} (he : e < 2 ^ p.a') {j : ℕ} (hj : j ≤ p.q)
    (t : Stage C p S G X B V j) :
    Red (t.state μ s * ∏ j', load μ C S (B j') V e)
      (store μ C p S G (X ∪ Set.range B) V (s + 1) * ∏ j', load μ C S (B j') V (e + p.N))
      ((p.q - j) * (2 * p.lam + p.g + 1)) (5 * (p.q - j) + 1) := by
  have hload (T : Finset (Fin p.q)) : ∏ j' ∈ T, load μ C S (B j') V e ⊆ ∏ j' ∈ T, load μ C S (B j') V (e + p.N) :=
    Set.finsetProd_subset_finsetProd T _ _ fun j' _ => load_mono μ C S _ V (Nat.le_add_right _ _)
  have low {j : ℕ} (hj : j ≤ p.q) (t : Stage C p S G X B V j) (ht : ∀ v ∈ G, t.n v = p.Λ) :=
    (((red_state_low μ (s := s) hB hj t ht).mul_right _).mono_right (Set.mul_subset_mul_left (hload .univ))).mono
      (Nat.zero_le ((p.q - j) * (2 * p.lam + p.g + 1))) (Nat.le_add_left 1 (5 * (p.q - j)))
  induction hj using Nat.decreasingInduction with
  | self => exact low le_rfl t (t.n_eq hp)
  | of_succ j hj ih =>
    by_cases ht : ∀ v ∈ G, t.n v = p.Λ
    · exact low hj.le t ht
    have ht : ∃ v ∈ G, t.n v < p.Λ := by
      push Not at ht
      exact ht.imp fun v hv => ⟨hv.1, (t.n_le v hv.1).lt_of_ne hv.2⟩
    have split (e : ℕ) : ∏ j', load μ C S (B j') V e =
        load μ C S (B ⟨j, hj⟩) V e * ∏ j' ∈ Finset.univ.erase ⟨j, hj⟩, load μ C S (B j') V e :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
    have round := (red_round μ hp hK hV hV' hB hs he ⟨j, hj⟩ t ht).mul_right
      (∏ j' ∈ Finset.univ.erase ⟨j, hj⟩, load μ C S (B j') V e)
    rw [mul_assoc, ← split, Set.union_mul, Set.iUnion_mul] at round
    refine (round.trans (.union ((Red.of_subset ?_).mono (Nat.zero_le _) (Nat.zero_le _)) (.iUnion fun t' => ?_))).mono
      (c := _ + (p.q - (j + 1)) * (2 * p.lam + p.g + 1)) (σ := _ + (5 * (p.q - (j + 1)) + 1)) ?_ (by omega)
    · rw [split, mul_assoc]
      exact Set.mul_subset_mul_left (Set.mul_subset_mul_left (hload _))
    · rw [mul_assoc, ← split]
      exact ih t'
    · rw [show p.q - j = p.q - (j + 1) + 1 by omega, add_one_mul, add_comm]

/-- Going through the players `v` of `G` one at a time, we add a multiple of the word `w v` to the vector `α v`. -/
theorem Gauge.red_load_prod {lam : ℕ} (hK : Fintype.card K ≤ 2 ^ lam) (hV : 1 ≤ V) (U U' : Submodule K R)
    (α : P → Fin V → R) {w : P → Fin V → R} (hw : ∀ v ∈ G, ∀ i, IsIdempotentElem (w v i)) {a e : ℕ} (he : e < 2 ^ a)
    (hQ : 2 ^ a * V + 1 < Fintype.card K) :
    Red (μ.atom (U * ∏ v ∈ G, aff K (α v) ^ e) * μ.atom (U' * ∏ v ∈ G, (alg K (w v)).toSubmodule))
      (⋃ t : P → K, μ.atom (U * ∏ v ∈ G, aff K (α v + t v • w v) ^ e) *
        μ.atom (U' * ∏ v ∈ G, aff K (α v + t v • w v) ^ (2 ^ a * V)))
      (G.card * lam) (G.card * 2) := by
  classical
  induction G using Finset.induction_on generalizing U U' with
  | empty => simpa using Red.of_subset (Set.subset_iUnion (fun _ : P → K => μ.atom U * μ.atom U') 0)
  | insert u G hu ih =>
    have first := μ.red_load hK (U * ∏ v ∈ G, aff K (α v) ^ e) (U' * ∏ v ∈ G, (alg K (w v)).toSubmodule) (α u)
      (hw u (Finset.mem_insert_self u G)) he (by simpa) (by simpa)
    simp only [Finset.prod_insert hu, Finset.card_insert_of_notMem hu, Nat.succ_mul, ← mul_assoc]
    rw [mul_right_comm U, mul_right_comm U', add_comm _ lam, add_comm _ 2]
    refine first.trans (.iUnion fun t₀ => ?_)
    rw [mul_right_comm U, mul_right_comm U', Fintype.card_fin]
    refine (ih _ _ fun v hv => hw v (Finset.mem_insert_of_mem hv)).mono_right (Set.iUnion_subset fun t => ?_)
    refine Set.subset_iUnion_of_subset (Function.update t u t₀) (subset_of_eq ?_)
    have rest (e : ℕ) : ∏ v ∈ G, aff K (α v + Function.update t u t₀ v • w v) ^ e =
        ∏ v ∈ G, aff K (α v + t v • w v) ^ e :=
      Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]
    rw [rest, rest, Function.update_self]

/-- The word of each old player is added to that player's vector. -/
theorem red_stage_zero [DecidableEq P] (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hV : 1 ≤ V) (hV' : V ≤ p.Vmax)
    (hB : Seating p S G X B) (hs : s < p.m) :
    Red (unit μ C S (G ∪ Finset.univ.image B) V * store μ C p S G X V s)
      (⋃ t : Stage C p S G X B V 0, t.state μ s) (p.g * p.lam) (2 * p.g) := by
  have hD : 2 ^ p.a * V ≤ p.D 0 := (Nat.mul_le_mul_left _ hV').trans hp.store_le
  have hdisj : Disjoint (Finset.univ.image B) G := by simpa [Finset.disjoint_left] using hB.notMem_group
  rw [unit, store]
  refine .iUnion_mul fun w => .iUnion_mul fun hw => .mul_iUnion fun α => .mul_iUnion fun d =>
    .mul_iUnion fun hα => .mul_iUnion fun hd => ?_
  have hwG := fun v hv => hw v (Finset.mem_union_left _ hv)
  rw [mul_comm, storeSpace, mul_right_comm, Finset.union_comm, Finset.prod_union hdisj,
    ← mul_assoc _ (∏ v ∈ _, _), Finset.prod_image hB.inj.injOn]
  refine ((μ.red_load_prod hK.le hV _ _ α (fun v hv i => (hwG v hv i).1)
    ((Nat.mul_le_mul_right _ hs.le).trans_lt hp.store_lt) (by have := hp.store_field; omega)).mono
    (Nat.mul_le_mul_right _ hB.card_le) (by have := hB.card_le; omega)).mono_right (Set.iUnion_subset fun t => ?_)
  let t₀ : Stage C p S G X B V 0 :=
    { α v := α v + t v • w v
      d := d
      w j := w (B j)
      n _ := 0
      α_mem v hv i := add_mem (hα v hv i) (Subalgebra.smul_mem _ (hwG v hv i).2 _)
      d_mem := by simpa using hd
      w_mem j := hw _ (by simp)
      n_le _ _ := Nat.zero_le _
      potential := by simpa using Nat.mul_le_mul_right _ hB.card_le }
  refine Set.subset_iUnion_of_subset t₀ ?_
  rw [Stage.state, storeSpace, mul_comm (μ.atom t₀.space), mul_right_comm _ (∏ v ∈ G, _)]
  refine Set.mul_subset_mul_left (μ.atom_mono ?_)
  simp only [Stage.space, zero_le, zero_mul, pow_zero, mul_one, Finset.filter_true]
  refine mul_le_mul' (le_of_eq ?_) (Finset.prod_le_prod fun v _ => aff_pow_mono _ hD)
  simp [t₀, Set.union_comm]

theorem red_absorb [DecidableEq P] (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hV : 1 ≤ V) (hV' : V ≤ p.Vmax)
    (hB : Seating p S G X B) (hs : s < p.m) {e : ℕ} (he : e < 2 ^ p.a') :
    Red (unit μ C S (G ∪ Finset.univ.image B) V * store μ C p S G X V s * ∏ j, load μ C S (B j) V e)
      (store μ C p S G (X ∪ Set.range B) V (s + 1) * ∏ j, load μ C S (B j) V (e + p.N)) p.c₁ p.σ₁ :=
  ((red_stage_zero μ hp hK hV hV' hB hs).mul_right _).trans
    (.iUnion_mul fun t => red_state μ hp hK hV hV' hB hs he (Nat.zero_le _) t)

end Pke.Keys.Forehead
