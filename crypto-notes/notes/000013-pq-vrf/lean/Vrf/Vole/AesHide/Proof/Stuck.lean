import Vrf.Vole.AesHide.Proof.Fill
import Vrf.Math.Ideal.Proof.Beside
/-! # The chance that no counter serves -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal

section Search
variable {X C : Type} [Fintype X] [Fintype C] [Zero C] {n : ℕ} (A : Finset X) {x : Fin n → X} (hx : Injective x)
/-- None of the first k counters serves. -/
def Fails (x : Fin n → X) (k : ℕ) (p : Equiv.Perm X × (Fin n → C)) : Prop := ∀ i, i.val < k → ¬ (p.1 (x i) ∈ A ∧ p.2 i ≠ 0)
omit [Fintype C] in
include hx in
theorem lands (k : Fin n) (c : Fin n → C) : ((A.card - n : ℕ) : ℝ≥0∞) * mean (unif (Equiv.Perm X)) (fun π => ind (Fails A x k (π, c))) ≤
    card X * mean (unif (Equiv.Perm X)) fun π => ind (Fails A x k (π, c) ∧ π (x k) ∈ A) := by
  let S : Finset X := univ.filter fun t => ∀ i, i ≠ k → x i ≠ t
  have e (t) (ht : t ∈ S) : mean (unif (Equiv.Perm X)) (fun π => ind (Fails A x k (π, c) ∧ π t ∈ A)) =
      mean (unif (Equiv.Perm X)) fun π => ind (Fails A x k (π, c) ∧ π (x k) ∈ A) := by
    rw [← mean_unif_equiv (Equiv.mulRight (Equiv.swap (x k) t))]
    refine mean_congr _ fun π _ => ind_congr (and_congr (forall₂_congr fun i hi => ?_) (by simp))
    have : i ≠ k := fun a => lt_irrefl _ (a ▸ hi)
    simp [Equiv.swap_apply_of_ne_of_ne (hx.ne this) ((mem_filter.1 ht).2 i this)]
  calc _ ≤ mean (unif (Equiv.Perm X)) fun π => ∑ t ∈ S, ind (Fails A x k (π, c) ∧ π t ∈ A) := by
        rw [← mean_mul]
        refine mean_mono _ fun π _ => ?_
        by_cases f : Fails A x k (π, c)
        · rw [ind_pos f, mul_one]
          simp only [f, true_and, ind, sum_boole]
          refine Nat.cast_le.2 (tsub_le_iff_right.2 ?_)
          calc A.card = (A.map π.symm.toEmbedding).card := (card_map _).symm
            _ ≤ (S.filter (π · ∈ A) ∪ univ.image x).card := card_le_card fun t ht => by
              obtain ⟨y, hy, rfl⟩ := mem_map.1 ht
              by_cases s : π.symm y ∈ S
              · exact mem_union_left _ (mem_filter.2 ⟨s, by simpa using hy⟩)
              · obtain ⟨i, -, h⟩ : ∃ i, i ≠ k ∧ x i = π.symm y := by simpa [S] using s
                exact mem_union_right _ (mem_image.2 ⟨i, mem_univ _, h⟩)
            _ ≤ _ := (card_union_le ..).trans (by gcongr; exact card_image_le.trans (by simp))
        · simp [ind_neg f]
    _ ≤ _ := by
      rw [mean_sum, sum_congr rfl e, sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.2 (card_le_univ S)) _
theorem mean_update {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B] (a : A) (g : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) g = mean (unif B) fun b => mean (unif (A → B)) fun f => g (update f a b) := by
  convert Ideal.mean_unif_update a g
theorem serves (k : Fin n) (π : Equiv.Perm X) :
    (card C - 1 : ℕ) * mean (unif (Fin n → C)) (fun c => ind (Fails A x k (π, c) ∧ π (x k) ∈ A)) =
      card C * mean (unif (Fin n → C)) fun c => ind (Fails A x k (π, c) ∧ π (x k) ∈ A ∧ c k ≠ 0) := by
  rw [mean_update k fun c => ind (Fails A x k (π, c) ∧ π (x k) ∈ A ∧ c k ≠ 0), mean_comm, ← mean_mul, ← mean_mul]
  refine mean_congr _ fun c _ => ?_
  have f (b) : Fails A x k (π, update c k b) ↔ Fails A x k (π, c) :=
    forall₂_congr fun i hi => by dsimp only; rw [update_of_ne fun a => lt_irrefl _ (a ▸ hi)]
  simp only [f, update_self, ← and_assoc, ind_and, mean_mul]
  rw [mul_comm, mul_comm (card C : ℝ≥0∞), mul_assoc _ (mean _ _)]
  congr 1
  simp only [mean, PMF.uniformOfFintype_apply, tsum_fintype, ← mul_sum, ind]
  rw [mul_right_comm, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul, ← card_univ, ← card_erase_of_mem (mem_univ 0), ← filter_ne',
    ← sum_boole]
  exact sum_congr rfl fun _ _ => by congr
include hx in
theorem fails_le [Nonempty X] (k : ℕ) (hk : k ≤ n) :
    (mean (unif (Equiv.Perm X × (Fin n → C))) fun p => ind (Fails A x k p)).toReal ≤
      (1 - ((A.card - n : ℕ) : ℝ) / card X * ((card C - 1 : ℕ) / card C)) ^ k := by
  have pX : (0 : ℝ) < card X := Nat.cast_pos.2 card_pos
  have pC : (0 : ℝ) < card C := Nat.cast_pos.2 card_pos
  have one : ((A.card - n : ℕ) : ℝ) / card X * ((card C - 1 : ℕ) / card C) ≤ 1 :=
    mul_le_one₀ ((div_le_one pX).2 (Nat.cast_le.2 ((Nat.sub_le ..).trans (card_le_univ A)))) (by positivity)
      ((div_le_one pC).2 (Nat.cast_le.2 (Nat.sub_le ..)))
  induction k with
  | zero => simp [Fails]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    let m (E : Equiv.Perm X × (Fin n → C) → Prop) := mean (unif (Equiv.Perm X × (Fin n → C))) fun p => ind (E p)
    have fin (E) : m E ≠ ⊤ := mean_ind_ne_top _ _
    have a : ((A.card - n : ℕ) : ℝ≥0∞) * m (Fails A x k) ≤ card X * m fun p => Fails A x k p ∧ p.1 (x j) ∈ A := by
      simp only [m, mean_unif_prod]
      rw [mean_comm, mean_comm (unif (Equiv.Perm X)), ← mean_mul, ← mean_mul]
      exact mean_mono _ fun c _ => lands A hx j c
    have b : (card C - 1 : ℕ) * m (fun p => Fails A x k p ∧ p.1 (x j) ∈ A) = card C * m fun p => Fails A x k p ∧ p.1 (x j) ∈ A ∧ p.2 j ≠ 0 := by
      simp only [m, mean_unif_prod, ← mean_mul (unif (Equiv.Perm X))]
      exact mean_congr _ fun π _ => serves A j π
    have c : m (Fails A x (k + 1)) + m (fun p => Fails A x k p ∧ p.1 (x j) ∈ A ∧ p.2 j ≠ 0) ≤ m (Fails A x k) := by
      simp only [m, ← mean_add]
      refine mean_mono _ fun p _ => ?_
      by_cases f : Fails A x (k + 1) p
      · rw [ind_neg (p := _ ∧ _) fun h => f j (Nat.lt_succ_self k) h.2, add_zero]
        exact ind_mono fun _ i hi => f i (Nat.lt_succ_of_lt hi)
      · rw [ind_neg f, zero_add]; exact ind_mono And.left
    have a' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (fin _)) a
    have b' := congrArg ENNReal.toReal b
    have c' := ENNReal.toReal_mono (fin _) c
    rw [ENNReal.toReal_add (fin _) (fin _)] at c'
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at a' b'
    have ih := ih (Nat.le_of_succ_le hk)
    change (m (Fails A x k)).toReal ≤ _ at ih
    change (m (Fails A x (k + 1))).toReal ≤ _
    generalize (m (Fails A x k)).toReal = p at *
    generalize (m (Fails A x (k + 1))).toReal = p' at *
    generalize (m fun p => Fails A x k p ∧ p.1 (x j) ∈ A).toReal = u at *
    generalize (m fun p => Fails A x k p ∧ p.1 (x j) ∈ A ∧ p.2 j ≠ 0).toReal = v at *
    have h1 : ((A.card - n : ℕ) : ℝ) / card X * p ≤ u := by rw [div_mul_eq_mul_div, div_le_iff₀ pX]; linarith
    have h2 : ((card C - 1 : ℕ) : ℝ) / card C * u = v := by rw [div_mul_eq_mul_div, div_eq_iff pC.ne']; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((card C - 1 : ℕ) : ℝ) / card C)
    have h4 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 one)
    rw [pow_succ']; linarith
include hx in
theorem fails_le' [Nonempty X] [i : Fintype (Equiv.Perm X × (Fin n → C))] (k : ℕ) (hk : k ≤ n) :
    (mean (unif (Equiv.Perm X × (Fin n → C))) fun p => ind (Fails A x k p)).toReal ≤
      (1 - ((A.card - n : ℕ) : ℝ) / card X * ((card C - 1 : ℕ) / card C)) ^ k := by
  have := fails_le (C := C) A hx k hk
  rwa [Subsingleton.elim (instFintypeProd _ _) i] at this
end Search

theorem sum_bits (a n : ℕ) : ∑ b : Fin n, (if a.testBit b then 1 else 0) * 2 ^ b.val = a % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ, ← ih, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ n) with h | h <;> simp [h]
theorem card_low_blocks {thr : ℕ} (h : thr ≤ 2 ^ 64) : thr * 2 ^ 64 ≤ (univ.filter fun y : Blk => low y < thr).card := by
  let f : Fin thr × Bits (Fin 64) → Blk := fun x b => if c : b.val < 64 then num x.1 b else x.2 ⟨b - 64, by omega⟩
  have l (x) : low (f x) = x.1 := by
    rw [← Nat.mod_eq_of_lt (x.1.2.trans_le h), ← sum_bits]
    refine sum_congr rfl fun b _ => ?_
    simp only [f, Fin.val_castLE, b.2, dite_true, num]
    split <;> rfl
  have : card (Fin thr × Bits (Fin 64)) = thr * 2 ^ 64 := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  rw [← this, ← card_univ]
  refine card_le_card_of_injOn f (fun x _ => by simpa only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] using (l x).trans_lt x.1.2) fun x _ y _ e => ?_
  refine Prod.ext (Fin.ext (by rw [← l x, e, l])) (funext fun b => ?_)
  simpa [f] using congrFun e ⟨b + 64, by omega⟩
theorem num_inj' {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : num a = num b) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← sum_bits, ← sum_bits]
  refine sum_congr rfl fun i _ => ?_
  have := congrFun h (i.castLE (by omega))
  simp only [num, Fin.val_castLE] at this
  cases e : a.testBit i <;> cases e' : b.testBit i <;> simp_all
attribute [local irreducible] List.finRange
theorem stuck_le (P : Params) (h : P.thr ≤ 2 ^ 64) (pos : 0 < P.thr) (k : ℕ) (hk : k = 2 ^ 32) :
    (faker P).stuck ≤ (1 - (P.thr / 2 ^ 64 - 1 / 2 ^ 96) * (1 - 1 / card P.G.Chal)) ^ k := by
  let A := univ.filter fun y : Blk => low y < P.thr
  have inj : Injective fun i : Fin (2 ^ 32) => num i.val := fun i j e =>
    Fin.ext (num_inj' (i.2.trans (by norm_num)) (j.2.trans (by norm_num)) e)
  have a := fails_le' (C := P.G.Chal) A inj k hk.le
  have e : (faker P).stuck = (mean (unif (Plan P)) fun p => ind (Fails A (fun i : Fin (2 ^ 32) => num i.val) k p)).toReal := by
    rw [mean_ind]
    refine congrArg (fun s => ((unif (Plan P)).toOuterMeasure s).toReal) (Set.ext fun p => ?_)
    show (faker P).found p = none ↔ Fails A _ k p
    refine Option.map_eq_none_iff.trans (List.find?_eq_none.trans ?_)
    simp only [List.mem_finRange, decide_eq_true_eq, forall_const, Fails, hk, Fin.is_lt, A, mem_filter, mem_univ, true_and]
  rw [e]
  have pC : (0 : ℝ) < card P.G.Chal := Nat.cast_pos.2 card_pos
  have c : ((card P.G.Chal - 1 : ℕ) : ℝ) / card P.G.Chal = 1 - 1 / card P.G.Chal := by
    rw [Nat.cast_pred card_pos, sub_div, div_self pC.ne']
  have c0 : (0 : ℝ) ≤ 1 - 1 / card P.G.Chal := c ▸ by positivity
  have d : (P.thr / 2 ^ 64 - 1 / 2 ^ 96 : ℝ) ≤ ((A.card - 2 ^ 32 : ℕ) : ℝ) / card Blk := by
    have l : P.thr * 2 ^ 64 ≤ A.card := card_low_blocks h
    rw [card_Blk, Nat.cast_sub (by omega), le_div_iff₀ (by positivity)]
    have : (P.thr : ℝ) * 2 ^ 64 ≤ A.card := by exact_mod_cast l
    push_cast; linarith
  have d1 : ((A.card - 2 ^ 32 : ℕ) : ℝ) / card Blk ≤ 1 :=
    (div_le_one (Nat.cast_pos.2 card_pos)).2 (Nat.cast_le.2 ((Nat.sub_le ..).trans (card_le_univ A)))
  rw [c] at a
  refine le_trans a (pow_le_pow_left₀ (sub_nonneg.2 (mul_le_one₀ d1 c0 ?_)) ?_ _)
  · exact sub_le_self _ (by positivity)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right d c0) _
theorem stuck : Stuck := fun P h pos => stuck_le P h pos _ rfl
end Vrf.Vole.Cipher
