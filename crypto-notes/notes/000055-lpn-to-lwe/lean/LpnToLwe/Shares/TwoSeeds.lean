import LpnToLwe.Circuits.Monomial
import LpnToLwe.Circuits.Programming
import LpnToLwe.Shares.Parties
import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.Part

/-!
# Few parties that see all monomials of a given degree

Each of two seeds is encoded in `17 r` blocks, so that removing any `r` blocks erases the seed. A party misses `r`
blocks of one encoding. A monomial of degree less than `16 r` avoids `r` blocks of each encoding, so it is seen by a
party that misses either seed. Yet there are only `2 ^ (6 r + 1)` parties, fewer than the checks of a product gate of
half that degree.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {r m space : ℕ}

theorem card_sets_of_blocks (r : ℕ) : #((univ : Finset (Fin (17 * r))).powersetCard r) ≤ 2 ^ (6 * r) :=
  calc _ = (17 * r).choose r := by simp
    _ ≤ monomialCount (17 * r) r := single_le_sum (fun _ _ => Nat.zero_le _) (self_mem_range_succ r)
    _ ≤ (3 * 17) ^ r := monomialCount_le (by omega) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) r

/-- A linear map on `17 r` blocks of `m` bits whose restriction to any `r` blocks is onto. -/
def Resilient (E : Matrix (Fin space) (Fin (17 * r) × Fin m) F2) : Prop :=
  ∀ (blocks : (univ : Finset (Fin (17 * r))).powersetCard r) (s : Str space),
    ∃ w, (∀ p, p.1 ∉ blocks.1 → w p = 0) ∧ E *ᵥ w = s

/-- **Lemma 15.4.** A uniform linear map is resilient with positive probability. -/
theorem exists_resilient (long : space + 6 * r + 2 ≤ r * m) :
    ∃ E : Matrix (Fin space) (Fin (17 * r) × Fin m) F2, Resilient E := by
  let bits (blocks : (univ : Finset (Fin (17 * r))).powersetCard r) := blocks.1 ×ˢ (univ : Finset (Fin m))
  let Deficient (blocks) (columns : Fin (17 * r) × Fin m → Str space) : Prop :=
    Submodule.span F2 (Set.range fun p : bits blocks => columns p) ≠ ⊤
  have rare (blocks) : (unif _).pr (Deficient blocks) ≤ 2 ^ space / 2 ^ (space + 6 * r + 2) := by
    have card : Fintype.card (bits blocks) = r * m := by
      rw [Fintype.card_coe, card_product, (mem_powersetCard.1 blocks.2).2, card_fin]
    have bound := pr_span_ne_top_le (K := F2) (V := Str space) (ι := bits blocks)
    rw [← law_restrict Subtype.val_injective, card, Module.finrank_fin_fun, ZMod.card, Nat.cast_ofNat] at bound
    exact bound.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two long))
  obtain ⟨columns, good⟩ := (unif _).exists_forall_not (E := Deficient) <|
    calc _ ≤ _ := sum_le_card_nsmul _ _ _ fun blocks _ => rare blocks
      _ ≤ 2 ^ (6 * r) • (2 ^ space / 2 ^ (space + 6 * r + 2) : ℝ) :=
        nsmul_le_nsmul_left (by positivity) ((Fintype.card_coe _).trans_le (card_sets_of_blocks r))
      _ = 1 / 4 := by rw [nsmul_eq_mul]; push_cast; field_simp; ring
      _ < 1 := by norm_num
  refine ⟨(of columns)ᵀ, fun blocks s => ?_⟩
  have spanned : s ∈ Submodule.span F2 (columns '' bits blocks) :=
    Set.image_eq_range columns _ ▸ Submodule.eq_top_iff'.1 (not_not.1 (good blocks)) s
  obtain ⟨w, supported, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination F2).1 spanned
  refine ⟨w, fun p hp => (Finsupp.mem_supported' F2 w).1 supported p (by simp [bits, hp]), ?_⟩
  rw [mulVec_transpose, vecMul_eq_sum, Finsupp.linearCombination_apply]
  exact (w.sum_fintype (fun p c => c • columns p) fun _ => zero_smul _ _).symm

theorem computes_monomial {D : Type} [Fintype D] (s : Finset D) :
    Computes (Set.range fun r (y : D → F2) => y r) 16 (9 * (Fintype.card D + 1)) {fun y => 𝟙[monomial s y]} := by
  refine ((Computes.longProduct (S := 0) (τ := 0) s fun r => .of_mem (Set.mem_range_self r)).congr fun y => ?_).le
    (by omega) (by have := card_le_univ s; omega)
  by_cases h : monomial s y
  · simpa [h] using prod_eq_one h
  · obtain ⟨r, hr, ne⟩ := not_forall₂.1 h
    simpa only [h, ind_false] using prod_eq_zero hr ((F2.eq_zero_or_one (y r)).resolve_right ne)

/-- The parties of Proposition 15.5, for the arity `t = 16 r`. -/
@[reducible] def twoSeeds {E : Matrix (Fin space) (Fin (17 * r) × Fin m) F2} (resilient : Resilient E) (pos : 0 < r) :
    Parties (Bool × Fin (17 * r) × Fin m) space where
  Copy := Bool
  Party := Bool × (univ : Finset (Fin (17 * r))).powersetCard r
  Wire := {s : Finset (Bool × Fin (17 * r) × Fin m) // #s < 16 * r}
  decode a k p := if p.1 = a then E k p.2 else 0
  wire s := monomial s.1
  constant := ⟨⟨∅, by simpa⟩, by simp [monomial]⟩
  computes s := computes_monomial s.1
  hidden i := {p | p.1 = i.1 ∧ p.2.1 ∈ i.2.1}
  missing := Prod.fst
  missing_onto a :=
    let ⟨blocks, h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (17 * r)))) (n := r) (by rw [card_fin]; omega)
    ⟨(a, ⟨blocks, mem_powersetCard.2 h⟩), rfl⟩
  independent i s := by
    obtain ⟨w, inside, rfl⟩ := resilient i.2 s
    refine ⟨fun p => if p.1 = i.1 then w p.2 else 0, funext fun p => ?_, funext fun k => ?_⟩
    · exact Set.indicator_apply_eq_zero.2 fun seen => ite_eq_right_iff.2 fun h => inside _ fun mem => seen ⟨h, mem⟩
    · refine (Fintype.sum_prod_type _).trans ((sum_eq_single i.1 (fun a _ ne => ?_) (by simp)).trans ?_)
      · simp [ne]
      · exact sum_congr rfl fun p _ => congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  sees_seed i a ne y := funext fun k => sum_congr rfl fun p _ => by
    by_cases h : p.1 = a
    · rw [blank_of_notMem fun hp => ne (hp.1.symm.trans h)]
    · simp [h]
  covering s a := by
    have avoided : r ≤ #(s.1.image (·.2.1))ᶜ := by
      have := (card_image_le (s := s.1) (f := (·.2.1))).trans_lt s.2
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨blocks, sub, card⟩ := exists_subset_card_eq avoided
    refine ⟨(!a, ⟨blocks, mem_powersetCard.2 ⟨subset_univ _, card⟩⟩), by simp, fun y => forall₂_congr fun p hp => ?_⟩
    rw [blank_of_notMem fun h => mem_compl.1 (sub h.2) (mem_image_of_mem (·.2.1) hp)]

/-- There are no more parties than a product gate of arity `t / 2` has checks. -/
theorem card_twoSeeds_le {E : Matrix (Fin space) (Fin (17 * r) × Fin m) F2} (resilient : Resilient E) (pos : 0 < r) :
    Fintype.card (twoSeeds resilient pos).Party ≤ 2 ^ (8 * r - 1) :=
  calc _ = 2 * #((univ : Finset (Fin (17 * r))).powersetCard r) :=
        (Fintype.card_prod _ _).trans (congrArg (2 * ·) (Fintype.card_coe _))
    _ ≤ 2 ^ (6 * r + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (card_sets_of_blocks r)
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

end LpnToLwe
