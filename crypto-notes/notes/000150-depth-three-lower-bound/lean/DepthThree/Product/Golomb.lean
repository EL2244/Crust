import Shared.LinearAlgebra.Binomial
import Shared.Probability.Concentration.Binomial

/-!
# The free positions have few repeated differences (Section 12.2)
-/

noncomputable section

namespace DepthThree

open Finset Real

variable {b β w : ℕ} {I : Finset (Fin b)} {p : ℝ}

/-- **Definition 12.4.** No positive difference occurs more than `β` times in `I`. -/
def IsGolomb (β : ℕ) (I : Finset (Fin b)) : Prop := ∀ z, 0 < z → #{i ∈ I | ∃ i' ∈ I, i'.val = i.val + z} ≤ β

theorem IsGolomb.subset {J : Finset (Fin b)} (h : IsGolomb β I) (sub : J ⊆ I) : IsGolomb β J := fun z hz =>
  (card_le_card fun _ hi => mem_filter.2 ((mem_filter.1 hi).imp (sub ·) (·.imp fun _ => And.imp_left (sub ·)))).trans
    (h z hz)

/-! ## Translates of a ruler are almost disjoint -/

/-- The index `i + l` of a coefficient. -/
def plus (i l : Fin b) : Fin (2 * b - 1) := ⟨i.val + l.val, by omega⟩

theorem IsGolomb.card_inter_le (h : IsGolomb β I) {l l' : Fin b} (ne : l ≠ l') :
    #(I.image (plus · l) ∩ I.image (plus · l')) ≤ β := by
  wlog lt : l' < l generalizing l l'
  · exact inter_comm (I.image (plus · l')) _ ▸ this ne.symm (by omega)
  refine (card_le_card fun t ht => ?_).trans ((card_image_le (f := (plus · l))).trans (h (l - l') (by omega)))
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_inter.1 ht).1
  obtain ⟨i', hi', eq⟩ := mem_image.1 (mem_inter.1 ht).2
  have : i'.val + l'.val = i.val + l.val := congrArg Fin.val eq
  exact mem_image.2 ⟨i, mem_filter.2 ⟨hi, i', hi', by omega⟩, rfl⟩

/-- **Inequality (12.2).** -/
theorem IsGolomb.card_translates (h : IsGolomb β I) (L : Finset (Fin b)) :
    #L * #I ≤ #(L.biUnion fun l => I.image (plus · l)) + #L ^ 2 * β := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert l L new ih =>
    have overlap : #(I.image (plus · l) ∩ L.biUnion fun l => I.image (plus · l)) ≤ #L * β := by
      rw [inter_biUnion]
      exact card_biUnion_le_card_mul _ _ _ fun l' hl' => h.card_inter_le fun eq => new (eq ▸ hl')
    have union := card_union_add_card_inter (I.image (plus · l)) (L.biUnion fun l => I.image (plus · l))
    rw [card_image_of_injective I fun i i' (eq : plus i l = plus i' l) =>
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))] at union
    rw [card_insert_of_notMem new, biUnion_insert]
    linarith [Nat.zero_le (#L * β)]

/-! ## A random set is close to a ruler -/

/-- The deletion method: a set either contains `N` disjoint members of `𝒰`, or loses them all when at most `N` are taken
out. -/
theorem exists_disjoint_unions {ι : Type} [DecidableEq ι] {𝒰 : Finset (Finset ι)} {t : ℕ}
    (h𝒰 : ∀ U ∈ 𝒰, #U = t) (N : ℕ) :
    ∃ unions : Finset (Finset ι), #unions ≤ #𝒰 ^ N ∧ (∀ V ∈ unions, #V = t * N) ∧
      ∀ P, (∃ V ∈ unions, V ⊆ P) ∨ ∃ I ⊆ P, #P ≤ #I + t * N ∧ ∀ U ∈ 𝒰, ¬U ⊆ I := by
  induction N with
  | zero => exact ⟨{∅}, by simp, by simp, fun P => .inl (by simp)⟩
  | succ N ih =>
    obtain ⟨unions, few, sizes, alternative⟩ := ih
    refine ⟨image (fun t => t.1 ∪ t.2) {t ∈ unions ×ˢ 𝒰 | Disjoint t.1 t.2}, ?_, fun W hW => ?_, fun P => ?_⟩
    · grw [card_image_le, card_filter_le, card_product, few, pow_succ]
    · obtain ⟨⟨V, U⟩, h, rfl⟩ := mem_image.1 hW
      rw [mem_filter, mem_product] at h
      rw [card_union_of_disjoint h.2, sizes V h.1.1, h𝒰 U h.1.2, Nat.mul_succ]
    · rw [Nat.mul_succ]
      obtain ⟨V, hV, sub⟩ | ⟨I, sub, large, free⟩ := alternative P
      · by_cases more : ∃ U ∈ 𝒰, U ⊆ P \ V
        · obtain ⟨U, hU, inside⟩ := more
          rw [subset_sdiff] at inside
          exact .inl ⟨V ∪ U, mem_image.2 ⟨(V, U), mem_filter.2 ⟨mem_product.2 ⟨hV, hU⟩, inside.2.symm⟩, rfl⟩,
            union_subset sub inside.1⟩
        · have := card_sdiff_add_card_eq_card sub
          exact .inr ⟨P \ V, sdiff_subset, by have := sizes V hV; omega, fun U hU inside => more ⟨U, hU, inside⟩⟩
      · exact .inr ⟨I, sub, by omega, free⟩

/-- The set `A + z`. -/
def shift (z : ℕ) (A : Finset (Fin b)) : Finset (Fin b) := {i' | ∃ i ∈ A, i'.val = i.val + z}

/-- The unions of `w` disjoint pairs with a common difference. -/
def matchings (b w : ℕ) : Finset (Finset (Fin b)) :=
  {U ∈ (range b ×ˢ powersetCard w univ).image fun t => t.2 ∪ shift t.1 t.2 | #U = 2 * w}

/-- Of the pairs with a given difference, at least half are disjoint. -/
theorem isGolomb_of_no_matching (free : ∀ U ∈ matchings b w, ¬U ⊆ I) : IsGolomb (2 * w) I := by
  refine fun z pos => not_lt.1 fun many => ?_
  let starts := {i ∈ I | ∃ i' ∈ I, i'.val = i.val + z}
  replace many : 2 * w < #starts := many
  have hz : z < b := by
    obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt many)
    obtain ⟨-, i', -, eq⟩ := mem_filter.1 hi
    omega
  obtain ⟨c, -, half⟩ : ∃ c ∈ range 2, w < #{i ∈ starts | i.val / z % 2 = c} :=
    exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun _ _ => mem_range.2 (Nat.mod_lt _ two_pos)) many
  obtain ⟨A, sub, card⟩ := exists_subset_card_eq half.le
  have hA (i) (hi : i ∈ A) := (mem_filter.1 (sub hi)).imp_left mem_filter.1
  have disjoint : Disjoint A (shift z A) := disjoint_left.2 fun i' hi' h => by
    obtain ⟨-, i, hi, eq⟩ := mem_filter.1 h
    have := (hA i hi).2.trans (hA i' hi').2.symm
    rw [eq, Nat.add_div_right _ pos] at this
    omega
  have shifted : #A = #(shift z A) :=
    card_bij (fun i hi => ⟨i + z, by obtain ⟨i', -, eq⟩ := (hA i hi).1.2; omega⟩)
      (fun i hi => mem_filter.2 ⟨mem_univ _, i, hi, rfl⟩)
      (fun i _ i' _ eq => Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq)))
      fun i' h => let ⟨_, i, hi, eq⟩ := mem_filter.1 h; ⟨i, hi, Fin.ext eq.symm⟩
  refine free (A ∪ shift z A) (mem_filter.2 ⟨mem_image.2 ⟨(z, A), by simp [mem_powersetCard, hz, card], rfl⟩, ?_⟩)
    (union_subset (fun i hi => (hA i hi).1.1) fun i' h => ?_)
  · rw [card_union_of_disjoint disjoint]
    omega
  · obtain ⟨-, i, hi, eq⟩ := mem_filter.1 h
    obtain ⟨i'', mem, eq'⟩ := (hA i hi).1.2
    exact Fin.ext (eq'.trans eq.symm) ▸ mem

/-- The heart of **Lemma 12.5**: a sparse random set becomes a Golomb ruler when a few elements are taken out. -/
theorem pr_far_from_golomb (h0 : 0 ≤ p) (h1 : p ≤ 1) (b w N : ℕ) :
    ((randomSubset (Fin b) p).pr fun P => ¬∃ I ⊆ P, #P ≤ #I + 2 * w * N ∧ IsGolomb (2 * w) I) ≤
      (b * (exp 1 * b / w * p ^ 2) ^ w) ^ N := by
  obtain ⟨unions, few, sizes, alternative⟩ :=
    exists_disjoint_unions (𝒰 := matchings b w) (fun U hU => (mem_filter.1 hU).2) N
  have count : #(matchings b w) ≤ b * (exp 1 * b / w) ^ w := by
    have : #(matchings b w) ≤ b * b.choose w := (card_filter_le _ _).trans (card_image_le.trans (by simp))
    grw [this, Nat.cast_mul, Nat.choose_le_exp_mul_div_pow b w]
  calc _ ≤ (randomSubset (Fin b) p).pr fun P => ∃ V ∈ unions, V ⊆ P :=
        Law.pr_mono _ fun P far => (alternative P).resolve_right fun ⟨I, sub, large, free⟩ =>
          far ⟨I, sub, large, isGolomb_of_no_matching free⟩
    _ ≤ #unions * p ^ (2 * w * N) :=
        Law.pr_exists_mem_le_card_mul _ _ fun V hV => by rw [pr_randomSubset_superset h0 h1, sizes V hV]
    _ ≤ (b * (exp 1 * b / w) ^ w) ^ N * p ^ (2 * w * N) := by grw [few, Nat.cast_pow, count]
    _ = _ := by simp only [mul_pow, pow_mul, mul_assoc]

end DepthThree
