import Mathlib
/-! Pin lemma and load lemma. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace StoredVectorPages.Pages
variable {M ι A F : Type} [Fintype M] [Fintype ι] [Field F] [Fintype F]

/-- any k positions determine the message -/
def MDS (enc : M → ι → A) (k : ℕ) : Prop :=
  ∀ w w' (S : Finset ι), S.card = k → (∀ i ∈ S, enc w i = enc w' i) → w = w'

/-- positions where the partial oracle f agrees with the encoding of w -/
noncomputable def agree (enc : M → ι → A) (f : ι → Option A) (w : M) : Finset ι :=
  univ.filter fun i => f i = some (enc w i)

noncomputable def lst (enc : M → ι → A) (f : ι → Option A) (a : ℕ) : Finset M :=
  univ.filter fun w => a ≤ (agree enc f w).card

theorem list_bound (enc : M → ι → A) (k a : ℕ) (h : MDS enc k) (f : ι → Option A) :
    (lst enc f a).card * a.choose k ≤ (Fintype.card ι).choose k := by
  have hd : ∀ w ∈ lst enc f a, ∀ w' ∈ lst enc f a, w ≠ w' →
      Disjoint ((agree enc f w).powersetCard k) ((agree enc f w').powersetCard k) := by
    intro w _ w' _ hne
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [mem_powersetCard] at h1 h2
    refine hne (h w w' S h1.2 fun i hi => ?_)
    have e1 := (mem_filter.1 (h1.1 hi)).2
    have e2 := (mem_filter.1 (h2.1 hi)).2
    exact Option.some.inj (e1.symm.trans e2)
  calc (lst enc f a).card * a.choose k = ∑ _w ∈ lst enc f a, a.choose k := by simp
    _ ≤ ∑ w ∈ lst enc f a, ((agree enc f w).powersetCard k).card := by
        refine sum_le_sum fun w hw => ?_
        rw [card_powersetCard]
        exact Nat.choose_le_choose k (mem_filter.1 hw).2
    _ = ((lst enc f a).biUnion fun w => (agree enc f w).powersetCard k).card :=
        (card_biUnion hd).symm
    _ ≤ ((univ : Finset ι).powersetCard k).card := by
        refine card_le_card fun S hS => ?_
        obtain ⟨w, _, hw⟩ := mem_biUnion.1 hS
        exact mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hw).2⟩
    _ = _ := by rw [card_powersetCard, card_univ]

theorem eq_points (p q : F[X]) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hne : p ≠ q) :
    (univ.filter fun z : F => p.eval z = q.eval z).card ≤ d := by
  have h0 : p - q ≠ 0 := sub_ne_zero.2 hne
  calc _ ≤ (p - q).roots.toFinset.card := by
        refine card_le_card fun z hz => ?_
        have := (mem_filter.1 hz).2
        simp [h0, this]
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ d := (natDegree_sub_le _ _).trans (max_le hp hq)

theorem tuples {B : Type} [Fintype B] (S : Finset B) (s : ℕ) :
    (univ.filter fun z : Fin s → B => ∀ j, z j ∈ S).card = S.card ^ s := by
  have : (univ.filter fun z : Fin s → B => ∀ j, z j ∈ S) = Fintype.piFinset fun _ => S := by
    ext z; simp
  rw [this, Fintype.card_piFinset]; simp

/-- bad pin points -/
noncomputable def badPins (enc : M → ι → A) (φ : M → F[X]) (f : ι → Option A) (a s : ℕ) (w1 : M) :
    Finset (Fin s → F) :=
  univ.filter fun z => ∃ w2, w2 ≠ w1 ∧ a ≤ (agree enc f w2).card ∧
    ∀ j, (φ w2).eval (z j) = (φ w1).eval (z j)

/-- Pin lemma (abstract): #bad * C(a,k) ≤ C(n,k) * d^s, out of |F|^s points. -/
theorem pin_count (enc : M → ι → A) (k a d s : ℕ) (h : MDS enc k) (φ : M → F[X])
    (hinj : Function.Injective φ) (hdeg : ∀ w, (φ w).natDegree ≤ d) (f : ι → Option A) (w1 : M) :
    (badPins enc φ f a s w1).card * a.choose k ≤ (Fintype.card ι).choose k * d ^ s := by
  have h1 : (badPins enc φ f a s w1).card ≤ (lst enc f a).card * d ^ s := by
    calc _ ≤ (((lst enc f a).erase w1).biUnion fun w2 => univ.filter fun z : Fin s → F =>
              ∀ j, z j ∈ univ.filter fun x : F => (φ w2).eval x = (φ w1).eval x).card := by
          refine card_le_card fun z hz => ?_
          obtain ⟨w2, hne, ha, hz⟩ := (mem_filter.1 hz).2
          refine mem_biUnion.2 ⟨w2, mem_erase.2 ⟨hne, mem_filter.2 ⟨mem_univ _, ha⟩⟩, ?_⟩
          simpa using hz
      _ ≤ ((lst enc f a).erase w1).card * d ^ s := by
          refine card_biUnion_le_card_mul _ _ _ fun w2 hw => ?_
          rw [tuples]
          exact Nat.pow_le_pow_left (eq_points _ _ d (hdeg _) (hdeg _)
            fun e => (mem_erase.1 hw).1 (hinj e)) s
      _ ≤ _ := Nat.mul_le_mul_right _ card_erase_le
  calc _ ≤ (lst enc f a).card * d ^ s * a.choose k := Nat.mul_le_mul_right _ h1
    _ = (lst enc f a).card * a.choose k * d ^ s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (list_bound enc k a h f)

/-- The pin lemma as a probability. -/
theorem pin_prob (enc : M → ι → A) (k a d s : ℕ) (hk : k ≤ a) (h : MDS enc k) (φ : M → F[X])
    (hinj : Function.Injective φ) (hdeg : ∀ w, (φ w).natDegree ≤ d) (f : ι → Option A) (w1 : M) :
    ((badPins enc φ f a s w1).card : ℚ) / Fintype.card (Fin s → F) ≤
      ((Fintype.card ι).choose k : ℚ) / a.choose k * ((d : ℚ) / Fintype.card F) ^ s := by
  have h1 := pin_count enc k a d s h φ hinj hdeg f w1
  have hc : (0 : ℚ) < a.choose k := by exact_mod_cast Nat.choose_pos hk
  have hF : (0 : ℚ) < (Fintype.card F : ℚ) ^ s := by
    have : 0 < Fintype.card F := Fintype.card_pos
    positivity
  have h2 : ((badPins enc φ f a s w1).card : ℚ) * a.choose k ≤
      ((Fintype.card ι).choose k : ℚ) * (d : ℚ) ^ s := by exact_mod_cast h1
  have h3 : (Fintype.card (Fin s → F) : ℚ) = (Fintype.card F : ℚ) ^ s := by simp
  rw [h3, div_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hF.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]; exact h2

/-- Load lemma: agreement < a ⇒ at most (a-1)^t of the n^t position tuples pass. -/
theorem load_count (enc : M → ι → A) (f : ι → Option A) (w : M) (a t : ℕ)
    (h : (agree enc f w).card < a) :
    (univ.filter fun I : Fin t → ι => ∀ j, f (I j) = some (enc w (I j))).card ≤ (a - 1) ^ t := by
  have : (univ.filter fun I : Fin t → ι => ∀ j, f (I j) = some (enc w (I j))) =
      univ.filter fun I : Fin t → ι => ∀ j, I j ∈ agree enc f w := by
    ext I; simp [agree]
  rw [this, tuples]
  exact Nat.pow_le_pow_left (by omega) t

/-- Load lemma, exact form: f is (a restriction of) the encoding of v and agrees with w on ≥ k positions. -/
theorem load_exact (enc : M → ι → A) (k : ℕ) (h : MDS enc k) (f : ι → Option A) (v w : M)
    (hf : ∀ i y, f i = some y → y = enc v i) (ha : k ≤ (agree enc f w).card) : w = v := by
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq ha
  exact h w v S hc fun i hi => hf i _ (mem_filter.1 (hS hi)).2

/-- Store/load consistency: a member of the list that meets w1 at pin points that are not bad equals w1. -/
theorem link_consistent (enc : M → ι → A) (φ : M → F[X]) (f : ι → Option A) (a s : ℕ) (w1 w2 : M)
    (z : Fin s → F) (hz : z ∉ badPins enc φ f a s w1) (ha : a ≤ (agree enc f w2).card)
    (hy : ∀ j, (φ w2).eval (z j) = (φ w1).eval (z j)) : w2 = w1 := by
  by_contra hne
  exact hz (mem_filter.2 ⟨mem_univ _, w2, hne, ha, hy⟩)

/-! Interleaved Reed-Solomon instance -/
noncomputable def ofVec {n : ℕ} (v : Fin n → F) : F[X] := ∑ j : Fin n, monomial j.val (v j)

theorem ofVec_coeff {n : ℕ} (v : Fin n → F) (j : Fin n) : (ofVec v).coeff j = v j := by
  simp [ofVec, coeff_monomial, Fin.val_inj]

theorem ofVec_inj {n : ℕ} : Function.Injective (ofVec : (Fin n → F) → F[X]) := fun v w e => by
  funext j; rw [← ofVec_coeff v, e, ofVec_coeff]

theorem ofVec_deg {n : ℕ} (v : Fin n → F) : (ofVec v).natDegree ≤ n - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans ?_
  have := j.2; omega

noncomputable def rsEnc {m k : ℕ} (x : ι → F) (w : Fin m → Fin k → F) (i : ι) : Fin m → F :=
  fun c => (ofVec (w c)).eval (x i)

/-- Row by row: the entry in row r of column c is the coefficient of Z ^ (r * m + c). -/
noncomputable def flat {m k : ℕ} (w : Fin m → Fin k → F) : F[X] :=
  ofVec fun i : Fin (k * m) => w (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1

theorem flat_inj {m k : ℕ} : Function.Injective (flat : (Fin m → Fin k → F) → F[X]) := fun v w e => by
  have := ofVec_inj e
  funext c j
  have h := congrFun this (finProdFinEquiv (j, c))
  simpa only [Equiv.symm_apply_apply] using h

theorem flat_coeff {m k : ℕ} (w : Fin m → Fin k → F) (r : Fin k) (c : Fin m) :
    (flat w).coeff (r * m + c) = w c r := by
  have h := ofVec_coeff (fun i : Fin (k * m) => w (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1)
    (finProdFinEquiv (r, c))
  simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val] at h
  rw [← h, flat, mul_comm (r : ℕ) m, add_comm]

theorem rs_mds {m k : ℕ} (x : ι → F) (hx : Function.Injective x) :
    MDS (rsEnc x : (Fin m → Fin k → F) → ι → Fin m → F) k := by
  intro w w' S hS h
  funext c
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · funext j; exact j.elim0
  by_contra hne
  have h1 := eq_points _ _ (k - 1) (ofVec_deg (w c)) (ofVec_deg (w' c)) fun e => hne (ofVec_inj e)
  have h2 : (S.image x).card ≤ (univ.filter fun z : F =>
      (ofVec (w c)).eval z = (ofVec (w' c)).eval z).card := by
    refine card_le_card fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    exact mem_filter.2 ⟨mem_univ _, congrFun (h i hi) c⟩
  rw [card_image_of_injective _ hx] at h2
  omega

/-- The pin lemma for interleaved Reed-Solomon, d = km - 1. -/
theorem pin_prob_rs {m k : ℕ} (x : ι → F) (hx : Function.Injective x) (a s : ℕ) (hk : k ≤ a)
    (f : ι → Option (Fin m → F)) (w1 : Fin m → Fin k → F) :
    ((badPins (rsEnc x) flat f a s w1).card : ℚ) / Fintype.card (Fin s → F) ≤
      ((Fintype.card ι).choose k : ℚ) / a.choose k * (((k * m - 1 : ℕ) : ℚ) / Fintype.card F) ^ s :=
  pin_prob _ k a _ s hk (rs_mds x hx) flat flat_inj (fun _ => ofVec_deg _) f w1

#print axioms list_bound
#print axioms pin_count
#print axioms pin_prob
#print axioms load_count
#print axioms load_exact
#print axioms link_consistent
#print axioms rs_mds
#print axioms pin_prob_rs
end StoredVectorPages.Pages
