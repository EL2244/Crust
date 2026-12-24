import OrDegree.Background.ProbabilisticDegree
import Shared.LinearAlgebra.Binomial

/-!
# Functions of low probabilistic degree shatter few points

A space of dimension `N` contains at most `2ᴺ` Boolean vectors, so it cannot come close to every Boolean vector of length
much more than `N`.
-/

namespace OrDegree

open Finset Module

variable {α : Type} [Fintype α] [DecidableEq α] {F : Type*} [Field F]

omit [DecidableEq α] in
/-- The values on `X` of a vector of `V` are determined by at most `dim V` of them: take a basis among the coordinates,
regarded as linear forms on `V`. -/
theorem exists_determining_set (V : Submodule F (α → F)) (X : Finset α) :
    ∃ Y ⊆ X, #Y ≤ finrank F V ∧ ∀ v ∈ V, (∀ a ∈ Y, v a = 0) → ∀ a ∈ X, v a = 0 := by
  let coord (a : α) : Dual F V := LinearMap.proj a ∘ₗ V.subtype
  obtain ⟨Y, sub, -, spans, independent⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F coord) (Set.empty_subset (X : Set α))
  lift Y to Finset α using Y.toFinite
  refine ⟨Y, sub, by simpa using independent.linearIndependent.fintype_card_le_finrank, fun v hv zero a ha => ?_⟩
  have vanish : Submodule.span F (coord '' Y) ≤ LinearMap.ker (Dual.eval F V ⟨v, hv⟩) := by
    rw [Submodule.span_le, Set.image_subset_iff]
    exact zero
  exact vanish (spans ⟨a, ha, rfl⟩)

open Classical in
/-- Few Boolean vectors agree with a vector of `V` outside a given set `E`. -/
theorem card_near_le (V : Submodule F (α → F)) (E : Finset α) :
    #{z : α → Bool | ∃ v ∈ V, ∀ a ∉ E, v a = bit (z a)} ≤ 2 ^ finrank F V * 2 ^ #E := by
  obtain ⟨Y, sub, size, determines⟩ := exists_determining_set V Eᶜ
  calc _ ≤ #(univ : Finset (↥(Y ∪ E) → Bool)) := card_le_card_of_injOn (fun z a => z a) (fun _ _ => by simp) ?_
    _ = 2 ^ #(Y ∪ E) := by rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos ((card_union_le Y E).trans (by omega))
  intro z hz z' hz' same
  obtain ⟨v, hv, near⟩ := (mem_filter.1 hz).2
  obtain ⟨v', hv', near'⟩ := (mem_filter.1 hz').2
  have agree (a) (ha : a ∈ Eᶜ) : (v - v') a = 0 ↔ z a = z' a := by
    rw [Pi.sub_apply, sub_eq_zero, near a (mem_compl.1 ha), near' a (mem_compl.1 ha), bit_injective.eq_iff]
  have outside := determines _ (V.sub_mem hv hv') fun a ha => (agree a (sub ha)).2 (congrFun same ⟨a, mem_union_left E ha⟩)
  funext a
  by_cases ha : a ∈ E
  · exact congrFun same ⟨a, mem_union_right Y ha⟩
  · exact (agree a (mem_compl.2 ha)).1 (outside a (mem_compl.2 ha))

/-- If every Boolean vector agrees with a vector of `V` in all but a sixteenth of the places, then `V` is large. -/
theorem card_le_finrank_of_near (V : Submodule F (α → F))
    (h : ∀ z : α → Bool, ∃ E : Finset α, 16 * #E ≤ Fintype.card α ∧ ∃ v ∈ V, ∀ a ∉ E, v a = bit (z a)) :
    Fintype.card α ≤ 3 * finrank F V := by
  classical
  set n := Fintype.card α
  have count : 2 ^ n ≤ 2 ^ finrank F V * ∑ E : Finset α with 16 * #E ≤ n, 2 ^ #E := by
    rw [mul_sum]
    refine le_trans ?_ (card_biUnion_le.trans (sum_le_sum fun E _ => card_near_le V E))
    refine (card_le_card (s := univ) fun z _ => ?_).trans_eq' (by simp [n])
    simpa using h z
  have ball : ∑ E : Finset α with 16 * #E ≤ n, (2 : ℝ) ^ #E ≤ (3 / 2) ^ n :=
    calc _ ≤ ∑ E : Finset α, (1 / 4 : ℝ) ^ #E * 1 ^ (n - #E) * (6 / 5) ^ n := by
          refine (sum_le_sum fun E hE => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ => by generalize #E = e; positivity)
          rw [show (2 : ℝ) = 1 / 4 * 8 by norm_num, mul_pow, one_pow, mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (mem_filter.1 hE).2)
          rw [pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := by
          rw [← sum_mul, Fintype.sum_pow_mul_eq_add_pow, ← mul_pow]
          norm_num [n]
  rw [← pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4 / 3), pow_mul]
  calc (4 / 3 : ℝ) ^ n = 2 ^ n / (3 / 2) ^ n := by rw [← div_pow]; norm_num
    _ ≤ 2 ^ finrank F V :=
        (div_le_iff₀ (by positivity)).2 (le_trans (mod_cast count) (mul_le_mul_of_nonneg_left ball (by positivity)))
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- If functions of `r` variables and probabilistic degree `d` take every pattern of values on some points, then there are
at most `3 (r + 1)ᵈ` points. -/
theorem card_le_of_shattered {r d : ℕ} (point : α → Fin r → Bool)
    (h : ∀ z : α → Bool, ∃ g, pdeg F (1 / 2 ^ 4) g ≤ d ∧ ∀ a, g (point a) = z a) :
    Fintype.card α ≤ 3 * (r + 1) ^ d := by
  classical
  refine (card_le_finrank_of_near ((lowDegreeIn cubePoint d).map (LinearMap.funLeft F F point)) fun z => ?_).trans ?_
  · obtain ⟨g, easy, pattern⟩ := h z
    obtain ⟨p, low, error⟩ := exists_optimal F (ε := 1 / 2 ^ 4) (by norm_num) g
    let wrong (P : (Fin r → Bool) → F) : Finset α := {a | P (point a) ≠ bit (g (point a))}
    obtain ⟨P, hP, few⟩ := p.exists_mem_le_ex fun P => #(wrong P)
    refine ⟨wrong P, ?_, _, ⟨P, (low P hP).mono easy, rfl⟩, by simp [wrong, pattern]⟩
    replace few := (few.trans_eq (Law.ex_card_filter _ _ _)).trans (sum_le_sum fun a _ => error (point a))
    rw [sum_const, card_univ, nsmul_eq_mul] at few
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · refine Nat.mul_le_mul_left 3 ((Submodule.finrank_map_le _ _).trans ?_)
    rw [finrank_lowDegreeIn_cubePoint, Fintype.card_fin]
    exact Nat.sum_choose_le_add_one_pow r d

end OrDegree
