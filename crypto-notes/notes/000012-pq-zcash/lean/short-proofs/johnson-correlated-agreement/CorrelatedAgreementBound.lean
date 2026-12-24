import EliminationStep
import InterpolationStep
import GenericPointValues
/-! Remaining steps of the mutual correlated agreement proof. Inseparable factors are handled through Q(X,z,P^s) = 0, s a power of the characteristic. -/
open Polynomial Finset
open scoped Classical
namespace CorrAgreeCount
variable {F ι : Type} [Field F] [Fintype ι] {w f g : ι → F} {D A : ℕ} {P : F → F[X]}

def Bad (w f g : ι → F) (D A : ℕ) (z : F) (p : F[X]) : Prop :=
  p.natDegree ≤ D ∧ A ≤ #{i | p.eval (w i) = f i + z * g i} ∧
  ¬ ∃ p0 p1 : F[X], p0.natDegree ≤ D ∧ p1.natDegree ≤ D ∧
      ∀ i, p.eval (w i) = f i + z * g i → p0.eval (w i) = f i ∧ p1.eval (w i) = g i

theorem line_case (hw : Function.Injective w) {Z : Finset F} (bad : ∀ z ∈ Z, Bad w f g D A z (P z))
    {I : Finset ι} (hI : D < #I) (hin : ∀ z ∈ Z, ∀ i ∈ I, (P z).eval (w i) = f i + z * g i) :
    #Z ≤ Fintype.card ι - D := by
  obtain ⟨J, hJ, cJ⟩ := exists_subset_card_eq (show D + 1 ≤ #I from hI)
  have inj : Set.InjOn w J := hw.injOn
  have dg : ∀ r : ι → F, (Lagrange.interpolate J w r).natDegree ≤ D := fun r => by
    have := Lagrange.degree_interpolate_le r inj
    rw [cJ] at this; exact natDegree_le_iff_degree_le.2 (by simpa using this)
  set p0 := Lagrange.interpolate J w f
  set p1 := Lagrange.interpolate J w g
  have e0 : ∀ i ∈ J, p0.eval (w i) = f i := fun i hi => Lagrange.eval_interpolate_at_node f inj hi
  have e1 : ∀ i ∈ J, p1.eval (w i) = g i := fun i hi => Lagrange.eval_interpolate_at_node g inj hi
  have : Z ⊆ (univ \ J).image fun i => (f i - p0.eval (w i)) / (p1.eval (w i) - g i) := by
    intro z hz
    obtain ⟨d, -, nb⟩ := bad z hz
    have eq : P z = p0 + C z * p1 := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (J.image w)
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        simp [hin z hz i (hJ hi), e0 i hi, e1 i hi]
      · rw [card_image_of_injective _ hw, cJ]
        have := natDegree_add_le p0 (C z * p1)
        have := natDegree_C_mul_le z p1
        have := dg f; have := dg g
        simp only [p0, p1] at *
        omega
    by_contra hn
    refine nb ⟨p0, p1, dg f, dg g, fun i hi => ?_⟩
    by_cases hj : i ∈ J
    · exact ⟨e0 i hj, e1 i hj⟩
    rw [eq] at hi
    simp only [eval_add, eval_mul, eval_C] at hi
    by_cases h1 : p1.eval (w i) = g i
    · exact ⟨by rw [h1] at hi; exact add_right_cancel hi, h1⟩
    · refine absurd (mem_image.2 ⟨i, by simp [hj], ?_⟩) hn
      rw [div_eq_iff (sub_ne_zero.2 h1)]; linear_combination -hi
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_univ_diff, cJ]; omega

theorem count_case (hDA : D ≤ Fintype.card ι) {Z : Finset F} (bad : ∀ z ∈ Z, Bad w f g D A z (P z))
    {I : Finset ι} (hI : #I ≤ D) {J : ℕ} (hout : ∀ i ∉ I, #{z ∈ Z | (P z).eval (w i) = f i + z * g i} ≤ J) :
    #Z * (A - D) ≤ (Fintype.card ι - D) * J := by
  obtain ⟨I', h1, -, c⟩ := exists_subsuperset_card_eq (subset_univ I) hI (by simpa using hDA)
  rw [← c, ← card_univ_diff]
  refine card_mul_le_card_mul (fun z i => (P z).eval (w i) = f i + z * g i) ?_ ?_
  · intro z hz
    have := (bad z hz).2.1
    refine le_trans ?_ (card_le_card (show ({i | (P z).eval (w i) = f i + z * g i} : Finset ι) \ I' ⊆ _ from ?_))
    · exact le_trans (by omega) (le_card_sdiff _ _)
    · intro i; simp [bipartiteAbove]; tauto
  · intro i hi
    exact hout i fun h => (mem_sdiff.1 hi).2 (h1 h)

def c1 (n D A B : ℕ) := (A - D) * (2 * B) + (n - D) * (1 + 4 * D * B)
def c2 (n D A : ℕ) := (A - D) * (n - D) + (n - D)

theorem elimC {G N : F[X][X][X]} (hG : Prime G) (hb : 1 ≤ G.natDegree) (hN : ¬ G ∣ N) {a β : ℕ} (na : dW N ≤ a)
    (nb : N.natDegree ≤ β) (Z : Finset F) (hZ : ∀ z ∈ Z, ∃ u, evalEval (C z) u G = 0 ∧ evalEval (C z) u N = 0) :
    #Z ≤ dW G * β + G.natDegree * a := by
  rw [← card_image_of_injective Z (C_injective (R := F))]
  exact elim hG hb hN le_rfl na nb _ fun x hx => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; exact hZ z hz

theorem sep_case (hw : Function.Injective w) (hDA : D ≤ Fintype.card ι) (p : ℕ) [Fact p.Prime] [CharP F p] (ν B : ℕ)
    {G : F[X][X][X]} (hG : Prime G) (hd : derivative G ≠ 0) (hB : p ^ ν * G.natDegree ≤ B)
    {Z : Finset F} (bad : ∀ z ∈ Z, Bad w f g D A z (P z)) (root : ∀ z ∈ Z, evalEval (C z) (P z ^ p ^ ν) G = 0) :
    #Z * (A - D) ≤ dW G * c1 (Fintype.card ι) D A B + p ^ ν * G.natDegree * c2 (Fintype.card ι) D A := by
  have b0 : G.natDegree ≠ 0 := fun h => hd (by rw [eq_C_of_natDegree_eq_zero h]; simp)
  obtain ⟨β, hβ⟩ := Nat.exists_eq_succ_of_ne_zero b0
  have s0 : 0 < p ^ ν := pow_pos (Fact.out : p.Prime).pos _
  have frob : ∀ x y z u : F, x ^ p ^ ν = y ^ p ^ ν + z ^ p ^ ν * u ^ p ^ ν ↔ x = y + z * u := fun x y z u => by
    rw [← mul_pow, ← add_pow_char_pow, ← sub_eq_zero, ← sub_pow_char_pow, pow_eq_zero_iff s0.ne', sub_eq_zero]
  generalize p ^ ν = s at *
  let σ := fun z => evalEval (C z) (P z ^ s) (derivative G)
  have dd := natDegree_derivative_lt b0
  have k0 : #{z ∈ Z | σ z = 0} ≤ dW G * β + G.natDegree * dW G :=
    elimC hG (by omega) (fun h => absurd (natDegree_le_of_dvd h hd) (by omega))
      (dW_le_iff.2 fun k => by
        rw [coeff_derivative]
        refine natDegree_mul_le.trans ?_
        have : ((k : F[X][X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
        rw [this]; exact dW_le_iff.1 le_rfl _)
      (by omega) _ fun z hz => ⟨_, root z (mem_filter.1 hz).1, (mem_filter.1 hz).2⟩
  set Z1 := {z ∈ Z | ¬ σ z = 0} with hZ1
  have bad1 : ∀ z ∈ Z1, Bad w f g D A z (P z) := fun z hz => bad z (mem_filter.1 hz).1
  have hN : ∀ i, ∃ N : F[X][X][X], dW N ≤ 2 * (s * D) * dW G + s ∧ N.natDegree ≤ 2 * (s * D) * β + 1 ∧
      ∀ z ∈ Z1, (evalEval (C z) (P z ^ s) N = 0 ↔ (P z).eval (w i) = f i + z * g i) := by
    intro i
    obtain ⟨r1, r2⟩ := value_rep (Pt := Z1) (fun z => z.1) (fun z => P z ^ s) G (K := s * D) (β := β) hβ.le le_rfl
      (fun z => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (bad1 z z.2).1)) (fun z => root z (mem_filter.1 z.2).1) (w i)
    have r3 := ((r1.pow (2 * (s * D))).mul (Rep.poly (C (C (f i ^ s)) + C (C (g i ^ s)) * X ^ s) (a := s)
      (by compute_degree!))).cmul (-1)
    obtain ⟨N, n1, n2, n3⟩ := (Rep.of r2 (Nat.le_add_right _ s) le_rfl fun _ => rfl).add
      (r3.of le_rfl (by omega) fun _ => rfl)
    refine ⟨N, n1, n2, fun z hz => ?_⟩
    have := n3 ⟨z, hz⟩
    have e : evalEval (C z) (P z ^ s) N = σ z ^ (2 * (s * D)) * C ((P z).eval (w i) ^ s - (f i ^ s + z ^ s * g i ^ s)) := by
      refine this.trans ?_
      simp only [σ, eval_add, eval_mul, eval_C, eval_pow, eval_X, map_sub, map_add, map_mul, map_pow]; ring
    rw [e, mul_eq_zero, C_eq_zero, sub_eq_zero, frob]
    exact or_iff_right (pow_ne_zero _ (mem_filter.1 hz).2)
  choose N n1 n2 n3 using hN
  have split : #Z = #{z ∈ Z | σ z = 0} + #Z1 := (card_filter_add_card_filter_not _).symm
  have k1 : #Z1 * (A - D) ≤ (Fintype.card ι - D) * (A - D) + (Fintype.card ι - D) *
      (dW G * (2 * (s * D) * β + 1) + G.natDegree * (2 * (s * D) * dW G + s)) := by
    rcases lt_or_ge D #{i | G ∣ N i} with hI | hI
    · refine le_add_right (Nat.mul_le_mul_right _ (line_case hw bad1 hI fun z hz i hi => (n3 i z hz).1 ?_))
      obtain ⟨c, hc⟩ := (mem_filter.1 hi).2
      rw [hc, evalEval_mul, root z (mem_filter.1 hz).1, zero_mul]
    · refine le_add_left (count_case hDA bad1 hI fun i hi => elimC hG (by omega) (by simpa using hi) (n1 i) (n2 i) _
        fun z hz => ⟨_, root z (mem_filter.1 (mem_filter.1 hz).1).1, (n3 i z (mem_filter.1 hz).1).2 (mem_filter.1 hz).2⟩)
  rw [split, add_mul]
  refine (add_le_add (Nat.mul_le_mul_right _ k0) k1).trans ?_
  unfold c1 c2
  rw [hβ] at hB ⊢
  generalize dW G = h, A - D = a, Fintype.card ι - D = n at *
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hB
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0.ne'
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem transfer (hw : Function.Injective w) (hDA : D ≤ Fintype.card ι) (hA : A ≤ Fintype.card ι)
    (p : ℕ) [Fact p.Prime] [CharP F p] (B : ℕ) :
    ∀ (b : ℕ) (G : F[X][X][X]), G ≠ 0 → G.natDegree ≤ b → ∀ ν, p ^ ν * G.natDegree ≤ B → ∀ Z : Finset F,
      (∀ z ∈ Z, Bad w f g D A z (P z)) → (∀ z ∈ Z, evalEval (C z) (P z ^ p ^ ν) G = 0) →
      #Z * (A - D) ≤ dW G * c1 (Fintype.card ι) D A B + p ^ ν * G.natDegree * c2 (Fintype.card ι) D A := by
  have hp : p.Prime := Fact.out
  have zero : ∀ G : F[X][X][X], G ≠ 0 → G.natDegree = 0 → ∀ (u : F → F[X]) (Z : Finset F), (∀ z ∈ Z, evalEval (C z) (u z) G = 0) →
      #Z * (A - D) ≤ dW G * c1 (Fintype.card ι) D A B := by
    intro G G0 h u Z root
    refine Nat.mul_le_mul ?_ (by unfold c1; rw [mul_add, mul_one]; omega)
    have e := eq_C_of_natDegree_eq_zero h
    rw [← card_image_of_injective Z (C_injective (R := F))]
    refine le_trans (card_le_degree_of_subset_roots (p := G.coeff 0) fun x hx => ?_) (dW_le_iff.1 le_rfl 0)
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    have := root z hz
    rw [e, evalEval_C] at this
    exact (mem_roots fun h0 => G0 (by rw [e, h0, map_zero])).2 this
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro G
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ G hu => intro G0 _ ν _ Z _ root; exact le_add_right (zero G G0 (natDegree_eq_zero_of_isUnit hu) _ Z root)
  | h₃ Q G Q0 hG ihQ =>
    intro _ hb ν hB Z bad root
    rw [natDegree_mul hG.ne_zero Q0] at hb hB ⊢
    rw [mul_add] at hB
    have a2 := ihQ Q0 (by omega) ν (by omega) {z ∈ Z | ¬ evalEval (C z) (P z ^ p ^ ν) G = 0}
      (fun z hz => bad z (mem_filter.1 hz).1) fun z hz => by
        have := root z (mem_filter.1 hz).1
        rw [evalEval_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (mem_filter.1 hz).2
    have a1 : #{z ∈ Z | evalEval (C z) (P z ^ p ^ ν) G = 0} * (A - D) ≤
        dW G * c1 (Fintype.card ι) D A B + p ^ ν * G.natDegree * c2 (Fintype.card ι) D A := by
      by_cases hd : derivative G = 0
      · by_cases b0 : G.natDegree = 0
        · exact le_add_right (zero G hG.ne_zero b0 _ _ fun z hz => (mem_filter.1 hz).2)
        have e := expand_contract p hd hp.ne_zero
        have dg : G.natDegree = (contract p G).natDegree * p := by rw [← natDegree_expand, e]
        have eq : p ^ (ν + 1) * (contract p G).natDegree = p ^ ν * G.natDegree := by rw [dg]; ring
        have := ih (contract p G).natDegree (by have := hp.two_le; have := Nat.pos_of_ne_zero b0; nlinarith) (contract p G)
          (fun h => hG.ne_zero (by rw [← e, h, map_zero])) le_rfl (ν + 1) (by omega)
          {z ∈ Z | evalEval (C z) (P z ^ p ^ ν) G = 0} (fun z hz => bad z (mem_filter.1 hz).1) fun z hz => by
            have := (mem_filter.1 hz).2
            rw [← e, evalEval, expand_eval] at this
            rw [evalEval, pow_succ, pow_mul, map_pow]; exact this
        rw [eq] at this
        refine this.trans (add_le_add (Nat.mul_le_mul_right _ (dW_le_iff.2 fun k => ?_)) le_rfl)
        rw [coeff_contract hp.ne_zero]; exact dW_le_iff.1 le_rfl _
      · exact sep_case hw hDA p ν B hG hd (by omega) (fun z hz => bad z (mem_filter.1 hz).1) fun z hz => (mem_filter.1 hz).2
    rw [← card_filter_add_card_filter_not (s := Z) fun z => evalEval (C z) (P z ^ p ^ ν) G = 0, dW_mul hG.ne_zero Q0]
    simp only [add_mul, mul_add]
    omega

/-- Johnson-regime MCA for lines, any field of positive characteristic: every finite set of bad challenges is small. -/
theorem bad_count (hw : Function.Injective w) (hDA : D < A) (hA : A ≤ Fintype.card ι) (p : ℕ) [Fact p.Prime] [CharP F p]
    (m B H c : ℕ) (hc : c ≤ m * A)
    (hcount : Fintype.card ι * ∑ b ∈ range m, (m - b) * (H + 1 - b) < ∑ j ∈ range (B + 1), (c - D * j) * (H + 1 - j))
    (Z : Finset F) (bad : ∀ z ∈ Z, ∃ q, Bad w f g D A z q) :
    #Z ≤ (H * c1 (Fintype.card ι) D A B + B * c2 (Fintype.card ι) D A) / (A - D) := by
  obtain ⟨Q, Q0, qb, qh, hQ⟩ := interp w hw f g m B H c D A hc hcount
  choose! P hP using bad
  rw [Nat.le_div_iff_mul_le (by omega)]
  refine (transfer hw (by omega) hA p B _ Q Q0 le_rfl 0 (by simpa using qb) Z hP fun z hz => by
    simpa using hQ z _ (hP z hz).1 (hP z hz).2.1).trans ?_
  exact add_le_add (Nat.mul_le_mul_right _ qh) (Nat.mul_le_mul_right _ (by simpa using qb))
#print axioms bad_count
end CorrAgreeCount
