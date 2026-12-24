import BlockCiphers.SumsOfProducts.NormalForm.RefereeLemmaAtScale
import LearningDnf.Identity.Masks

/-! # Referees without coefficients

If the exposing maps are as long as the pointer itself, then the referee's terms need no monomials as coefficients. The
price is an overhead that grows slowly with the length of the pointer. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Filter Finset Function Pke.NormalForm Pke.LookupMatrices Masks
open Pke.Halving (Ref)

private theorem degree_zero {I J K L L' : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    {B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)} {B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)}
    (h : IsReferee B B') : IsFRef 0 B B' := fun Φ => by
  classical
  obtain ⟨Φ₀, Φ₁, split⟩ := h Φ
  refine ⟨fun E u z z' => if E = ∅ then Φ₀ u z z' else 0, fun k E t w w' u => if E = ∅ then Φ₁ k t w w' u else 0,
    fun E large => ?_, fun k E large => ?_, fun t u w w' => by simpa [monom] using split t u w w'⟩
  all_goals
    have : E ≠ ∅ := fun e => by simp [e] at large
    simp only [ite_eq_right this]
    rfl

private theorem one_monomial {n : ℕ} : #(univ.filter fun E : Finset (Fin n) => #E ≤ 0) ≤ 2 ^ 0 :=
  (card_le_card fun _ h => mem_singleton.2 (card_eq_zero.1 (Nat.le_zero.1 (mem_filter.1 h).2))).trans_eq (card_singleton ∅)

/-- **Lemma 10.2.** There are referees without coefficients for all pointers of at most 2^l bits that are R times as
long as a block. The number k of blocks and the overhead U are quasi-polynomial in l, and R is 2^o(l). -/
theorem exact_referees : ∃ c, ∀ᶠ l : ℕ in atTop, ∃ k U R, 0 < k ∧ 0 < U ∧ 0 < R ∧ k * U ≤ 2 ^ (c * l.log2 ^ 5) ∧
    R ≤ 2 ^ (c * (l / l.log2)) ∧ ∀ f lam, 0 < f → R * f ≤ lam → lam ≤ 2 ^ l → Ref k lam f U (2 ^ 0) := by
  refine ⟨3400, ?_⟩
  filter_upwards [eventually_mul_log_pow_le 1 0 6, tendsto_log2.eventually_ge_atTop 300] with l six big
  rw [one_mul, add_zero, ← Nat.log2_eq_log_two] at six
  have hi : l < 2 ^ (l.log2 + 1) := Nat.lt_log2_self
  generalize l.log2 = s at *
  have lo : s * s * s ≤ l := le_trans (le_of_eq (by ring)) ((Nat.pow_le_pow_right (by omega) (show 3 ≤ 6 by omega)).trans six)
  have y1 : s ≤ s ^ 5 := Nat.le_self_pow (by omega) s
  have y2 : s ^ 5 ≤ l / s := (Nat.le_div_iff_mul_le (by omega)).2 six
  have y3 : s ^ 5 * 2 ≤ l := (Nat.mul_le_mul_left _ (by omega)).trans six
  have side := @side s l
  generalize s ^ 5 = y at *
  refine ⟨2 ^ (3300 * y), 2 ^ (y + (y + 1)), 2 ^ (12 * (l / s)) * 2 ^ (3300 * y), Nat.two_pow_pos _, Nat.two_pow_pos _,
    by positivity, (pow_add ..).ge.trans (two_pow_le (by omega)), (pow_add ..).ge.trans (two_pow_le (by omega)),
    fun f lam hf low up => ?_⟩
  have players : 8 * (32 * 2 ^ (1064 * y)) ^ 3 + 8 * (32 * 2 ^ (1064 * y) * (2 * l)) ^ 2 ≤ 2 ^ (3300 * y) := by
    have a : 32 * 2 ^ (1064 * y) ≤ 2 ^ (1065 * y) := (pow_add 2 5 _).ge.trans (two_pow_le (by omega))
    have b : 2 * l ≤ 2 ^ (2 * y) := le_trans (by rw [pow_succ]; omega) (two_pow_le (show s + 1 + 1 ≤ _ by omega))
    have c := (pow_le_pow_mul a 3).trans (two_pow_le (show _ ≤ 3299 * y by omega))
    have d := (pow_le_pow_mul ((Nat.mul_le_mul a b).trans (pow_add ..).ge) 2).trans (two_pow_le (show _ ≤ 3299 * y by omega))
    have e := two_pow_le (show 3299 * y + 4 ≤ 3300 * y by omega)
    rw [pow_add] at e
    omega
  have kp := Nat.two_pow_pos (3300 * y)
  have γp := Nat.two_pow_pos (1064 * y)
  generalize 2 ^ (3300 * y) = k at *
  generalize 2 ^ (1064 * y) = γ at *
  rw [mul_assoc] at low
  have kf : k * f ≤ lam := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans low
  have pos : 1 ≤ lam := (Nat.mul_pos kp hf).trans_le kf
  have up' := up.trans (two_pow_le (show l ≤ 2 * l by omega))
  have more : lam + 2 ^ y * lam ≤ 2 ^ (y + 1) * lam := by
    have : lam ≤ 2 ^ y * lam := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ, mul_right_comm]; omega
  have top : lam + 2 ^ y * lam ≤ 2 ^ (2 * l) :=
    more.trans ((Nat.mul_le_mul_left _ up).trans ((pow_add ..).ge.trans (two_pow_le (by omega))))
  obtain ⟨B, hB⟩ := (side big lo hi pos up' low (I := Fin lam) (J := Fin k × Fin f) (L := Fin (2 ^ y * lam))
    (by simp) (by simp) (by simp)).1
  obtain ⟨B', hB'⟩ := (side (X := lam + 2 ^ y * lam) big lo hi (by omega) top (low.trans (Nat.le_add_right ..))
    (I := Fin lam ⊕ Fin (2 ^ y * lam)) (J := Fin f) (L := Fin (lam * 2 ^ (y + (y + 1)))) (by simp)
    ((Fintype.card_fin f).le.trans (Nat.le_mul_of_pos_left _ kp))
    ((Nat.mul_le_mul_left _ more).trans (le_of_eq (by rw [Fintype.card_fin, pow_add 2 y (y + 1)]; ring)))).2
  refine ⟨_, (mul_comm ..).le.trans (Nat.mul_le_mul_left _ (two_pow_le (by omega))), B, B', 0,
    degree_zero (isReferee_of_isMonomialMask (n := 2 * l) (by omega) (by omega) (hB.isMonomialMask γp)
      (hB'.isMonomialMask γp) ?_ ?_ ?_), one_monomial, one_monomial⟩
  · simpa using kf.trans up'
  · simpa using top
  · rwa [Fintype.card_fin]

end LearningDnf.Identity
