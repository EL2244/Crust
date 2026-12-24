import QuantumSponge.Worlds.Masks
import Shared.Quantum.Permutation.Compression

/-! # Rewriting databases almost commutes with compression

Let `ι` rewrite the databases in `S` in another form, in which the forgotten entry is still one entry. Decompression puts a
uniform superposition into that entry in either form. The two superpositions are close if most answers stay in `S` and few are
possible only in the new form. This one estimate is behind Lemma 9.6 and the remaining cases of Lemma 9.7. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Classical
variable {D D' : Type} [Fintype D] [Fintype D'] [DecidableEq D']

/-- Rewrites the databases in `S` by `ι`, and discards the others. -/
def rewrite (S : D → Prop) (ι : D → D') (h : Ket D) : Ket D' := basisMap ι *ᵥ mask S h

variable {S : D → Prop} {ι : D → D'} {h : Ket D} {I J : D}

omit [Fintype D'] in
theorem exists_of_rewrite_ne_zero {x : D'} (hx : rewrite S ι h x ≠ 0) : ∃ I, S I ∧ h I ≠ 0 ∧ ι I = x := by
  obtain ⟨I, image, hI⟩ := exists_ne_zero_of_mulVec_ne_zero hx
  exact ⟨I, (mask_ne_zero.1 hI).1, (mask_ne_zero.1 hI).2, by_contra fun ne => image (ite_eq_right (Ne.symm ne))⟩

omit [Fintype D'] in
theorem rewrite_sub (h h' : Ket D) : rewrite S ι (h - h') = rewrite S ι h - rewrite S ι h' := by simp only [rewrite, mask_sub, mulVec_sub]

omit [Fintype D'] in
theorem rewrite_apply (inj : ∀ I I', S I → S I' → ι I = ι I' → I = I') (hI : S I) : rewrite S ι h (ι I) = h I := by
  refine (sum_eq_single I (fun I' _ ne => ?_) (by simp)).trans (by simp [basisMap_apply, mask_pos hI])
  by_cases hI' : S I'
  · simp [basisMap_apply, mt (inj I I' hI hI') ne.symm]
  · simp [mask_neg hI']

theorem outcomeProb_le_cover {α : Type} {E : D → Prop} (B : Finset α) (s : α → Finset D)
    (cover : ∀ I, E I → h I ≠ 0 → ∃ a ∈ B, I ∈ s a) : outcomeProb h E ≤ ∑ a ∈ B, ∑ I ∈ s a, ‖h I‖ ^ 2 := by
  have spread (a) : ∑ I ∈ s a, ‖h I‖ ^ 2 = ∑ I, if I ∈ s a then ‖h I‖ ^ 2 else 0 := by simp
  have pos (I a) : 0 ≤ if I ∈ s a then ‖h I‖ ^ 2 else 0 := by split_ifs <;> positivity
  simp only [spread]
  rw [sum_comm]
  refine sum_le_sum fun I _ => ?_
  by_cases hI : E I ∧ h I ≠ 0
  · obtain ⟨a, ha, mem⟩ := cover I hI.1 hI.2
    exact le_trans (by rw [ite_eq_left hI.1, ite_eq_left mem]) (single_le_sum (fun a _ => pos I a) ha)
  · refine le_trans ?_ (sum_nonneg fun a _ => pos I a)
    split_ifs with hE
    · simp [of_not_not fun ne => hI ⟨hE, ne⟩]
    · rfl

theorem normSq_rewrite_le (inj : ∀ I I', S I → S I' → ι I = ι I' → I = I') : normSq (rewrite S ι h) ≤ outcomeProb h S := by
  rw [← outcomeProb_true]
  refine (outcomeProb_le_cover (univ.filter S) (fun I => {ι I}) fun x _ hx => ?_).trans_eq ?_
  · obtain ⟨I, hI, -, rfl⟩ := exists_of_rewrite_ne_zero hx
    exact ⟨I, by simpa using hI, by simp⟩
  · rw [outcomeProb, ← sum_filter]
    exact sum_congr rfl fun I hI => by rw [sum_singleton, rewrite_apply inj (mem_filter.1 hI).2]

/-- The squared distance of two uniform superpositions, of which one is cut down to the part that they share. -/
theorem overlap_le {x y η : ℝ} (hη : 0 ≤ η) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (x1 : x ^ 2 ≤ 1) (hx : 1 ≤ (1 + η) * x ^ 2)
    (hy : 1 ≤ (1 + η) * y ^ 2) : 1 - 2 * x * y + x ^ 2 ≤ η := by
  rcases le_total x y with le | le
  · linarith [mul_le_mul_of_nonneg_left le x0, mul_le_mul_of_nonneg_left x1 hη]
  · have x1' : x ≤ 1 := by nlinarith
    have far : 2 - 2 * y ≤ η := le_of_mul_le_mul_right (a := y ^ 2)
      (by linarith [mul_nonneg (sq_nonneg (1 - y)) (by linarith : 0 ≤ 1 + 2 * y)])
      (lt_of_le_of_ne (sq_nonneg y) fun zero => by rw [← zero] at hy; linarith)
    linarith [mul_nonneg (sub_nonneg.2 x1') (by linarith : 0 ≤ 1 + x - 2 * y)]

variable [DecidableEq D] {f : D → D} {f' : D' → D'} {η : ℝ}

/-- `ι` is injective on `S`, and turns forgetting by `f` into forgetting by `f'`. -/
structure RespectsFibres (f : D → D) (f' : D' → D') (S : D → Prop) (ι : D → D') : Prop where
  idem : ∀ I, f (f I) = f I
  idem' : ∀ x, f' (f' x) = f' x
  closed : ∀ I, S I → S (f I)
  inj : ∀ I I', S I → S I' → ι I = ι I' → I = I'
  comm : ∀ I, S I → f' (ι I) = ι (f I)

/-- In either form, `J` has at most `1 + η` times as many extensions as it has in `S`. -/
def MostlyKept (f : D → D) (f' : D' → D') (S : D → Prop) (ι : D → D') (η : ℝ) (J : D) : Prop :=
  0 < #((extensions f J).filter S) ∧ (#(extensions f J) : ℝ) ≤ (1 + η) * #((extensions f J).filter S) ∧
    (#(extensions f' (ι J)) : ℝ) ≤ (1 + η) * #((extensions f J).filter S)

/-- Rewriting and then decompressing, less decompressing and then rewriting. -/
def defect (f : D → D) (f' : D' → D') (S : D → Prop) (ι : D → D') (h : Ket D) : Ket D' :=
  compressAlong f' *ᵥ rewrite S ι h - rewrite S ι (compressAlong f *ᵥ h)

namespace RespectsFibres

/-- The estimate for one database `J` and its extensions. -/
theorem fibre_le (R : RespectsFibres f f' S ι) (hη : 0 ≤ η) (valid : ValidAlong f h) (hJ : S J) (most : MostlyKept f f' S ι η J) :
    ∑ x ∈ extensions f' (ι J), ‖defect f f' S ι h x‖ ^ 2 ≤ 1.62 * (η * ‖h J‖ ^ 2) + 2.62 * (η * ∑ I ∈ extensions f J, ‖h I‖ ^ 2) ∧
    ‖defect f f' S ι h (ι J)‖ ^ 2 ≤ η * ∑ I ∈ extensions f J, ‖h I‖ ^ 2 ∧
    ∑ I ∈ (extensions f J).filter (¬S ·), ‖(compressAlong f *ᵥ h - h) I‖ ^ 2 ≤ η * ‖h J‖ ^ 2 := by
  obtain ⟨some, many, many'⟩ := most
  set kept := (extensions f J).filter S with hkept
  set lost := (extensions f J).filter (¬S ·)
  have mem {I} (hI : S I) : ι I ∈ extensions f' (ι J) ↔ I ∈ kept := by
    simp only [hkept, mem_filter, mem_extensions, R.comm I hI, hI, and_true]
    exact and_congr ⟨R.inj _ _ (R.closed I hI) hJ, congrArg ι⟩ (not_congr ⟨R.inj _ _ hI hJ, congrArg ι⟩)
  have inj : Set.InjOn ι kept := fun I hI I' hI' => R.inj I I' (mem_filter.1 hI).2 (mem_filter.1 hI').2
  have sub : kept.image ι ⊆ extensions f' (ι J) := image_subset_iff.2 fun I hI => (mem (mem_filter.1 hI).2).2 hI
  have new (g : Ket D) (x) (hx : x ∈ extensions f' (ι J)) (hx' : x ∉ kept.image ι) : rewrite S ι g x = 0 := by
    by_contra ne
    obtain ⟨I, hI, -, rfl⟩ := exists_of_rewrite_ne_zero ne
    exact hx' (mem_image_of_mem ι ((mem hI).1 hx))
  have ne : (extensions f J).Nonempty := (card_pos.1 some).mono (filter_subset _ _)
  have ne' : (extensions f' (ι J)).Nonempty := ((card_pos.1 some).image ι).mono sub
  -- The amplitudes `a` and `a'` of the two uniform superpositions.
  have a0 := extensionAmp_nonneg f J
  have a0' := extensionAmp_nonneg f' (ι J)
  have ha : #(extensions f J) * extensionAmp f J ^ 2 = 1 := by exact_mod_cast card_mul_extensionAmp_sq ne
  have ha' : #(extensions f' (ι J)) * extensionAmp f' (ι J) ^ 2 = 1 := by exact_mod_cast card_mul_extensionAmp_sq ne'
  have total : ∑ x ∈ extensions f' (ι J), rewrite S ι h x = ∑ I ∈ kept, h I := by
    rw [← sum_subset sub (new h), sum_image inj]
    exact sum_congr rfl fun I hI => rewrite_apply R.inj (mem_filter.1 hI).2
  have base : defect f f' S ι h (ι J) = extensionAmp f' (ι J) * ∑ I ∈ kept, h I := by
    rw [defect, Pi.sub_apply, compressAlong_mulVec_base R.idem' _ ne', total, rewrite_apply R.inj hJ,
      valid.compress_base R.idem ne, sub_zero]
  have above (x) (hx : x ∈ extensions f' (ι J)) : defect f f' S ι h x =
      ((extensionAmp f' (ι J) - if x ∈ kept.image ι then extensionAmp f J else 0 : ℝ) : ℂ) * h J -
        extensionAmp f' (ι J) * defect f f' S ι h (ι J) := by
    rw [base, defect, Pi.sub_apply, compressAlong_mulVec_extension R.idem' _ hx, total, rewrite_apply R.inj hJ]
    split_ifs with image
    · obtain ⟨I, hI, rfl⟩ := mem_image.1 image
      obtain ⟨hI, hS⟩ := mem_filter.1 hI
      rw [rewrite_apply R.inj hS, rewrite_apply R.inj hS, valid.compress_extension R.idem hI]
      push_cast; ring
    · rw [new _ x hx image, new _ x hx image]; push_cast; ring
  have leak (I) (hI : I ∈ lost) : ‖(compressAlong f *ᵥ h - h) I‖ ^ 2 = extensionAmp f J ^ 2 * ‖h J‖ ^ 2 := by
    simp [valid.compress_extension R.idem (mem_filter.1 hI).1, mul_pow]
  generalize extensionAmp f J = a at *
  generalize extensionAmp f' (ι J) = a' at *
  have split : (#kept : ℝ) + #lost = #(extensions f J) := by exact_mod_cast card_filter_add_card_filter_not (s := extensions f J) S
  have few : (#lost : ℝ) ≤ η * #kept := by linarith
  have ka : #kept * a ^ 2 ≤ 1 := by rw [← ha, ← split]; gcongr; simp
  have ka' : #kept * a' ^ 2 ≤ 1 := by rw [← ha', ← card_image_of_injOn inj]; gcongr
  have la {a : ℝ} (ka : #kept * a ^ 2 ≤ 1) : #lost * a ^ 2 ≤ η := by
    linarith [mul_le_mul_of_nonneg_right few (sq_nonneg a), mul_le_mul_of_nonneg_left ka hη]
  -- By validity, the amplitudes that are kept add up to minus those that are lost, which are few.
  have base_le : ‖defect f f' S ι h (ι J)‖ ^ 2 ≤ η * ∑ I ∈ extensions f J, ‖h I‖ ^ 2 := calc
    _ = a' ^ 2 * ‖∑ I ∈ lost, h I‖ ^ 2 := by
      rw [base, eq_neg_of_add_eq_zero_left ((sum_filter_add_sum_filter_not _ S h).trans (valid J))]
      simp [mul_pow, lost]
    _ ≤ a' ^ 2 * (∑ I ∈ lost, ‖h I‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ a' ^ 2 * (#lost * ∑ I ∈ lost, ‖h I‖ ^ 2) := by gcongr; exact sq_sum_le_card_mul_sum_sq
    _ = #lost * a' ^ 2 * ∑ I ∈ lost, ‖h I‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul (la ka') (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) hη
  refine ⟨?_, base_le, ?_⟩
  · have distance : ∑ x ∈ extensions f' (ι J), (a' - if x ∈ kept.image ι then a else 0) ^ 2 ≤ η := by
      have expand (x) : (a' - if x ∈ kept.image ι then a else 0) ^ 2 =
          a' ^ 2 + if x ∈ kept.image ι then a ^ 2 - 2 * a * a' else 0 := by split_ifs <;> ring
      simp only [expand]
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 sub, sum_const, sum_const, card_image_of_injOn inj, nsmul_eq_mul,
        nsmul_eq_mul, ha']
      obtain ⟨k, k0, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ #kept = k ^ 2 := ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (Nat.cast_nonneg _)).symm⟩
      rw [hk] at ka many many' ⊢
      linarith [overlap_le hη (mul_nonneg k0 a0) (mul_nonneg k0 a0') (by linarith)
        (by linarith [mul_le_mul_of_nonneg_right many (sq_nonneg a)]) (by linarith [mul_le_mul_of_nonneg_right many' (sq_nonneg a')])]
    have young (u w : ℂ) : ‖u - w‖ ^ 2 ≤ 1.62 * ‖u‖ ^ 2 + 2.62 * ‖w‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u w) 2, sq_nonneg (0.62 * ‖u‖ - ‖w‖), sq_nonneg ‖w‖]
    refine (sum_le_sum fun x hx => (congrArg (‖·‖ ^ 2) (above x hx)).trans_le (young _ _)).trans ?_
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc _ (a' ^ 2), ha', one_mul]
    linarith [mul_le_mul_of_nonneg_right distance (sq_nonneg ‖h J‖)]
  · rw [sum_congr rfl leak, sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (la ka) (sq_nonneg _)

/-- The defect is small. So is the part of the fresh answers that leaves `S`. -/
theorem defect_le (R : RespectsFibres f f' S ι) (hη : 0 ≤ η) (valid : ValidAlong f h)
    (most : ∀ I, h I ≠ 0 → S (f I) → MostlyKept f f' S ι η (f I)) :
    outcomeProb (defect f f' S ι h) (fun x => f' x ≠ x) + outcomeProb (compressAlong f *ᵥ h - h) (fun I => S (f I) ∧ ¬S I) ≤
      2.62 * (η * outcomeProb h fun I => S (f I)) ∧
    outcomeProb (defect f f' S ι h) (fun x => f' x = x) ≤ η * outcomeProb h fun I => S (f I) := by
  obtain ⟨B, hB⟩ : ∃ B : Finset D, ∀ J, J ∈ B ↔ ∃ I, h I ≠ 0 ∧ S (f I) ∧ f I = J :=
    ⟨univ.filter fun J => ∃ I, h I ≠ 0 ∧ S (f I) ∧ f I = J, by simp⟩
  have each (J) (hJ : J ∈ B) := R.fibre_le (J := J) hη valid (by obtain ⟨I, -, hS, rfl⟩ := (hB J).1 hJ; exact hS)
    (by obtain ⟨I, hI, hS, rfl⟩ := (hB J).1 hJ; exact most I hI hS)
  have quiet {I} (hS : S (f I)) (hI : f I ∉ B) : h I = 0 ∧ (compressAlong f *ᵥ h) I = 0 :=
    have zero (I') (e : f I' = f I) : h I' = 0 := by_contra fun ne => hI ((hB _).2 ⟨I', ne, e ▸ hS, e⟩)
    ⟨zero I rfl, compressAlong_mulVec_eq_zero R.idem zero⟩
  have support (x) (hx : defect f f' S ι h x ≠ 0) : ∃ J ∈ B, f' x = ι J := by
    by_contra none
    have zero (g : Ket D) (hg : ∀ I, S (f I) → f I ∉ B → g I = 0) (y) (e : f' y = f' x) : rewrite S ι g y = 0 := by
      by_contra ne
      obtain ⟨I, hS, hI, rfl⟩ := exists_of_rewrite_ne_zero ne
      exact hI (hg I (R.closed I hS) fun mem => none ⟨_, mem, e.symm.trans (R.comm I hS)⟩)
    refine hx ?_
    rw [defect, Pi.sub_apply, compressAlong_mulVec_eq_zero R.idem' (zero h fun _ hS hI => (quiet hS hI).1),
      zero _ (fun _ hS hI => (quiet hS hI).2) x rfl, sub_zero]
  have weight : ∑ J ∈ B, (‖h J‖ ^ 2 + ∑ I ∈ extensions f J, ‖h I‖ ^ 2) ≤ outcomeProb h fun I => S (f I) := by
    have fibre (J) (hJ : J ∈ B) : ‖h J‖ ^ 2 + ∑ I ∈ extensions f J, ‖h I‖ ^ 2 = ∑ I, if f I = J then ‖h I‖ ^ 2 else 0 := by
      obtain ⟨I₀, -, -, rfl⟩ := (hB J).1 hJ
      rw [← sum_filter, ← sum_insert (f := fun I => ‖h I‖ ^ 2) (by simp)]
      refine sum_congr (Finset.ext fun I => ?_) fun _ _ => rfl
      by_cases e : I = f I₀ <;> simp [e, R.idem]
    rw [sum_congr rfl fibre, sum_comm]
    refine sum_le_sum fun I _ => ?_
    rw [sum_ite_eq]
    by_cases mem : f I ∈ B
    · obtain ⟨I', -, hS, e⟩ := (hB _).1 mem
      rw [ite_eq_left mem, ite_eq_left (show S (f I) from e ▸ hS)]
    · rw [ite_eq_right mem]; split_ifs <;> positivity
  replace weight := mul_le_mul_of_nonneg_left weight hη
  rw [mul_sum] at weight
  constructor
  · refine (add_le_add (outcomeProb_le_cover B (fun J => extensions f' (ι J)) fun x ne hx => ?_)
      (outcomeProb_le_cover B (fun J => (extensions f J).filter (¬S ·)) fun I hI ne => ?_)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left weight (by norm_num)))
    · obtain ⟨J, hJ, e⟩ := support x hx
      exact ⟨J, hJ, e ▸ mem_extensions_self ne⟩
    · exact ⟨f I, by_contra fun mem => ne (by simp [quiet hI.1 mem]),
        mem_filter.2 ⟨mem_extensions_self fun e => hI.2 (e ▸ hI.1), hI.2⟩⟩
    · rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun J hJ => by linarith [(each J hJ).1, (each J hJ).2.2]
  · refine (outcomeProb_le_cover B (fun J => {ι J}) fun x fixed hx => ?_).trans (le_trans (sum_le_sum fun J hJ => ?_) weight)
    · obtain ⟨J, hJ, e⟩ := support x hx
      exact ⟨J, hJ, mem_singleton.2 (fixed.symm.trans e)⟩
    · rw [sum_singleton]
      linarith [(each J hJ).2.1, mul_nonneg hη (sq_nonneg ‖h J‖)]

end RespectsFibres

end QuantumSponge
