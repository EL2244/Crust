import FoldTower.McaElimination
import FoldTower.McaInterpolation
import FoldTower.GenericPointExpansion
/-! `johnson_count` for one pair of words. A line is named by a set of more than D points. -/
open Polynomial Finset
open scoped Classical
namespace CorrAgreeCount
variable {F ι : Type} [Field F] [Fintype F] [Fintype ι] {w f g : ι → F} {D A : ℕ}

def Near (w f g : ι → F) (D A : ℕ) (z : F) (p : F[X]) : Prop :=
  p.natDegree ≤ D ∧ A ≤ #{i | p.eval (w i) = f i + z * g i}

def Res (w f g : ι → F) (D A : ℕ) (R : F → F[X] → Prop) (lam N : ℕ) : Prop :=
  ∃ (L : Finset (Finset ι)) (E : Finset F), #L ≤ lam ∧ (∀ I ∈ L, D < #I) ∧ #E * (A - D) ≤ N ∧
    ∀ z ∉ E, ∀ p, Near w f g D A z p → R z p → ∃ I ∈ L, ∀ i ∈ I, p.eval (w i) = f i + z * g i

theorem Res.mono {R R' lam lam' N N'} (h : Res w f g D A R lam N) (hR : ∀ z p, Near w f g D A z p → R' z p → R z p)
    (h1 : lam ≤ lam') (h2 : N ≤ N') : Res w f g D A R' lam' N' := by
  obtain ⟨L, E, a, b, c, d⟩ := h
  exact ⟨L, E, a.trans h1, b, c.trans h2, fun z hz p hp r => d z hz p hp (hR z p hp r)⟩

theorem Res.or {R R' lam lam' N N'} (h : Res w f g D A R lam N) (h' : Res w f g D A R' lam' N') :
    Res w f g D A (fun z p => R z p ∨ R' z p) (lam + lam') (N + N') := by
  obtain ⟨L, E, a, b, c, d⟩ := h
  obtain ⟨L', E', a', b', c', d'⟩ := h'
  refine ⟨L ∪ L', E ∪ E', (card_union_le _ _).trans (add_le_add a a'),
    fun I hI => (mem_union.1 hI).elim (b I) (b' I),
    (Nat.mul_le_mul_right _ (card_union_le _ _)).trans (by rw [add_mul]; omega), fun z hz p hp r => ?_⟩
  rw [mem_union, not_or] at hz
  rcases r with r | r
  · obtain ⟨I, h1, h2⟩ := d z hz.1 p hp r; exact ⟨I, mem_union_left _ h1, h2⟩
  · obtain ⟨I, h1, h2⟩ := d' z hz.2 p hp r; exact ⟨I, mem_union_right _ h1, h2⟩

theorem Res.coins {R N} (h : #{z | ∃ p, Near w f g D A z p ∧ R z p} * (A - D) ≤ N) : Res w f g D A R 0 N :=
  ⟨∅, _, le_rfl, by simp, h, fun z hz p hp r => absurd (mem_filter.2 ⟨mem_univ _, p, hp, r⟩) hz⟩

theorem count_case (hDA : D ≤ Fintype.card ι) {P : F → F[X]} {Z : Finset F} (bad : ∀ z ∈ Z, Near w f g D A z (P z))
    {I : Finset ι} (hI : #I ≤ D) {J : ℕ} (hout : ∀ i ∉ I, #{z ∈ Z | (P z).eval (w i) = f i + z * g i} ≤ J) :
    #Z * (A - D) ≤ (Fintype.card ι - D) * J := by
  obtain ⟨I', h1, -, c⟩ := exists_subsuperset_card_eq (subset_univ I) hI (by simpa using hDA)
  rw [← c, ← card_univ_sdiff]
  refine card_mul_le_card_mul (fun z i => (P z).eval (w i) = f i + z * g i) ?_ ?_
  · intro z hz
    have := (bad z hz).2
    refine le_trans ?_ (card_le_card (show ({i | (P z).eval (w i) = f i + z * g i} : Finset ι) \ I' ⊆ _ from ?_))
    · exact le_trans (by omega) (le_card_sdiff _ _)
    · intro i; simp [bipartiteAbove]; tauto
  · intro i hi
    exact hout i fun h => (mem_sdiff.1 hi).2 (h1 h)

def c1 (n D A B : ℕ) := (A - D) * (2 * B) + (n - D) * (4 * D * B)

theorem elimC {G N : F[X][X][X]} (hG : Prime G) (hb : 1 ≤ G.natDegree) (hN : ¬ G ∣ N) {a β : ℕ} (na : dW N ≤ a)
    (nb : N.natDegree ≤ β) (Z : Finset F) (hZ : ∀ z ∈ Z, ∃ u, evalEval (C z) u G = 0 ∧ evalEval (C z) u N = 0) :
    #Z ≤ dW G * β + G.natDegree * a := by
  rw [← card_image_of_injective Z (C_injective (R := F))]
  exact elim hG hb hN le_rfl na nb _ fun x hx => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; exact hZ z hz

theorem arith {h β s D B a n : ℕ} (hs : 0 < s) (hD : 0 < D) (hB : s * (β + 1) ≤ B) :
    (h * β + (β + 1) * h) * a + n * (h * (2 * (s * D) * β + 1) + (β + 1) * (2 * (s * D) * h + s)) ≤
      h * (a * (2 * B) + n * (4 * D * B)) + s * (β + 1) * n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hB
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem sep_case (D0 : 0 < D) (hDA : D ≤ Fintype.card ι) (p : ℕ) [Fact p.Prime] [CharP F p] (ν B : ℕ)
    {G : F[X][X][X]} (hG : Prime G) (hd : derivative G ≠ 0) (hB : p ^ ν * G.natDegree ≤ B) :
    Res w f g D A (fun z P => evalEval (C z) (P ^ p ^ ν) G = 0) (p ^ ν * G.natDegree)
      (dW G * c1 (Fintype.card ι) D A B + p ^ ν * G.natDegree * (Fintype.card ι - D)) := by
  have b0 : G.natDegree ≠ 0 := fun h => hd (by rw [eq_C_of_natDegree_eq_zero h]; simp)
  obtain ⟨β, hβ⟩ := Nat.exists_eq_succ_of_ne_zero b0
  have s0 : 0 < p ^ ν := pow_pos (Fact.out : p.Prime).pos _
  have frob : ∀ x y z u : F, x ^ p ^ ν = y ^ p ^ ν + z ^ p ^ ν * u ^ p ^ ν ↔ x = y + z * u := fun x y z u => by
    rw [← mul_pow, ← add_pow_char_pow, ← sub_eq_zero, ← sub_pow_char_pow, pow_eq_zero_iff s0.ne', sub_eq_zero]
  generalize p ^ ν = s at *
  let σ := fun (z : F) (P : F[X]) => evalEval (C z) (P ^ s) (derivative G)
  have dd := natDegree_derivative_lt b0
  have k0 : Res w f g D A (fun z P => evalEval (C z) (P ^ s) G = 0 ∧ σ z P = 0) 0
      ((dW G * β + G.natDegree * dW G) * (A - D)) := Res.coins (Nat.mul_le_mul_right _ (
    elimC hG (by omega) (fun h => absurd (natDegree_le_of_dvd h hd) (by omega))
      (dW_le_iff.2 fun k => by
        rw [coeff_derivative]
        refine natDegree_mul_le.trans ?_
        have : ((k : F[X][X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
        rw [this]; exact dW_le_iff.1 le_rfl _)
      (by omega) _ fun z hz => by
        obtain ⟨P, -, h⟩ := (mem_filter.1 hz).2
        exact ⟨_, h⟩))
  have hN : ∀ i, ∃ N : F[X][X][X], dW N ≤ 2 * (s * D) * dW G + s ∧ N.natDegree ≤ 2 * (s * D) * β + 1 ∧
      ∀ z P, Near w f g D A z P → evalEval (C z) (P ^ s) G = 0 ∧ σ z P ≠ 0 →
        (evalEval (C z) (P ^ s) N = 0 ↔ P.eval (w i) = f i + z * g i) := by
    intro i
    obtain ⟨r1, r2⟩ := value_rep (Pt := {q : F × F[X] // q.2.natDegree ≤ D ∧ evalEval (C q.1) (q.2 ^ s) G = 0})
      (fun q => q.1.1) (fun q => q.1.2 ^ s) G (K := s * D) (β := β) hβ.le le_rfl
      (fun q => natDegree_pow_le.trans (Nat.mul_le_mul_left _ q.2.1)) (fun q => q.2.2) (w i)
    have r3 := ((r1.pow (2 * (s * D))).mul (Rep.poly (C (C (f i ^ s)) + C (C (g i ^ s)) * X ^ s) (a := s)
      (by compute_degree!))).cmul (-1)
    obtain ⟨N, n1, n2, n3⟩ := (Rep.of r2 (Nat.le_add_right _ s) le_rfl fun _ => rfl).add
      (r3.of le_rfl (by omega) fun _ => rfl)
    refine ⟨N, n1, n2, fun z P hP hz => ?_⟩
    have := n3 ⟨(z, P), hP.1, hz.1⟩
    have e : evalEval (C z) (P ^ s) N = σ z P ^ (2 * (s * D)) * C (P.eval (w i) ^ s - (f i ^ s + z ^ s * g i ^ s)) := by
      refine this.trans ?_
      simp only [σ, eval_add, eval_mul, eval_C, eval_pow, eval_X, map_sub, map_add, map_mul, map_pow]; ring
    rw [e, mul_eq_zero, C_eq_zero, sub_eq_zero, frob]
    exact or_iff_right (pow_ne_zero _ hz.2)
  choose N n1 n2 n3 using hN
  have k1 : Res w f g D A (fun z P => evalEval (C z) (P ^ s) G = 0 ∧ σ z P ≠ 0) 1 ((Fintype.card ι - D) *
      (dW G * (2 * (s * D) * β + 1) + G.natDegree * (2 * (s * D) * dW G + s))) := by
    rcases lt_or_ge D #{i | G ∣ N i} with hI | hI
    · refine ⟨{({i | G ∣ N i} : Finset ι)}, ∅, by simp, by simpa using hI, by simp, fun z _ P hP r =>
        ⟨_, mem_singleton_self _, fun i hi => (n3 i z P hP r).1 ?_⟩⟩
      obtain ⟨c, hc⟩ := (mem_filter.1 hi).2
      rw [hc, evalEval_mul, r.1, zero_mul]
    · refine (Res.coins ?_).mono (fun _ _ _ h => h) (Nat.zero_le _) le_rfl
      generalize hZ : ({z | ∃ P, Near w f g D A z P ∧ evalEval (C z) (P ^ s) G = 0 ∧ σ z P ≠ 0} : Finset F) = Z
      have : ∀ z ∈ Z, ∃ P, Near w f g D A z P ∧ evalEval (C z) (P ^ s) G = 0 ∧ σ z P ≠ 0 := fun z hz => by
        rw [← hZ] at hz; exact (mem_filter.1 hz).2
      choose! P hP using this
      exact count_case hDA (fun z hz => (hP z hz).1) hI fun i hi =>
        elimC hG (by omega) (by simpa using hi) (n1 i) (n2 i) _ fun z hz =>
          have h := hP z (mem_filter.1 hz).1
          ⟨_, h.2.1, (n3 i z _ h.1 h.2).2 (mem_filter.1 hz).2⟩
  refine (k0.or k1).mono (fun z P _ r => by by_cases h : σ z P = 0 <;> simp [h, r]) ?_ ?_
  · exact Nat.mul_pos s0 (by omega)
  · rw [hβ] at hB ⊢; exact arith s0 D0 hB

theorem transfer (D0 : 0 < D) (hDA : D ≤ Fintype.card ι) (p : ℕ) [Fact p.Prime] [CharP F p] (B : ℕ) (B0 : 0 < B) :
    ∀ (b : ℕ) (G : F[X][X][X]), G ≠ 0 → G.natDegree ≤ b → ∀ ν, p ^ ν * G.natDegree ≤ B →
      Res w f g D A (fun z P => evalEval (C z) (P ^ p ^ ν) G = 0) (p ^ ν * G.natDegree)
        (dW G * c1 (Fintype.card ι) D A B + p ^ ν * G.natDegree * (Fintype.card ι - D)) := by
  have hp : p.Prime := Fact.out
  have zero : ∀ G : F[X][X][X], G ≠ 0 → G.natDegree = 0 → ∀ s l N : ℕ,
      Res w f g D A (fun z P => evalEval (C z) (P ^ s) G = 0) l (dW G * c1 (Fintype.card ι) D A B + N) := by
    intro G G0 h s l N
    refine (Res.coins (le_add_right ?_)).mono (fun _ _ _ h => h) (Nat.zero_le _) le_rfl
    refine Nat.mul_le_mul ?_ (le_add_right (Nat.le_mul_of_pos_right _ (by omega)))
    have e := eq_C_of_natDegree_eq_zero h
    rw [← card_image_of_injective _ (C_injective (R := F))]
    refine le_trans (card_le_degree_of_subset_roots (p := G.coeff 0) fun x hx => ?_) (dW_le_iff.1 le_rfl 0)
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    obtain ⟨P, -, this⟩ := (mem_filter.1 hz).2
    rw [e, evalEval_C] at this
    exact (mem_roots fun h0 => G0 (by rw [e, h0, map_zero])).2 this
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro G
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ G hu => intro G0 _ ν _; exact zero G G0 (natDegree_eq_zero_of_isUnit hu) _ _ _
  | h₃ Q G Q0 hG ihQ =>
    intro _ hb ν hB
    rw [natDegree_mul hG.ne_zero Q0] at hb hB ⊢
    rw [mul_add] at hB
    have a2 := ihQ Q0 (by omega) ν (by omega)
    have a1 : Res w f g D A (fun z P => evalEval (C z) (P ^ p ^ ν) G = 0) (p ^ ν * G.natDegree)
        (dW G * c1 (Fintype.card ι) D A B + p ^ ν * G.natDegree * (Fintype.card ι - D)) := by
      by_cases hd : derivative G = 0
      · by_cases b0 : G.natDegree = 0
        · exact zero G hG.ne_zero b0 _ _ _
        have e := expand_contract p hd hp.ne_zero
        have dg : G.natDegree = (contract p G).natDegree * p := by rw [← natDegree_expand, e]
        have eq : p ^ (ν + 1) * (contract p G).natDegree = p ^ ν * G.natDegree := by rw [dg]; ring
        have := ih (contract p G).natDegree (by have := hp.two_le; have := Nat.pos_of_ne_zero b0; nlinarith) (contract p G)
          (fun h => hG.ne_zero (by rw [← e, h, map_zero])) le_rfl (ν + 1) (by omega)
        rw [eq] at this
        refine this.mono (fun z P _ this => ?_) le_rfl
          (add_le_add (Nat.mul_le_mul_right _ (dW_le_iff.2 fun k => ?_)) le_rfl)
        · rw [← e, evalEval, expand_eval] at this
          rw [evalEval, pow_succ, pow_mul, map_pow]; exact this
        · rw [coeff_contract hp.ne_zero]; exact dW_le_iff.1 le_rfl _
      · exact sep_case D0 hDA p ν B hG hd (by omega)
    refine (a1.or a2).mono (fun z P _ r => by rwa [evalEval_mul, mul_eq_zero] at r) (by rw [mul_add]) ?_
    rw [dW_mul hG.ne_zero Q0]
    simp only [add_mul, mul_add]
    omega

theorem lined_pair (hw : Function.Injective w) (D0 : 0 < D) (hDA : D ≤ Fintype.card ι) (p : ℕ) [Fact p.Prime]
    [CharP F p] (m B H : ℕ) (B0 : 0 < B)
    (hcount : Fintype.card ι * ∑ b ∈ range m, (m - b) * (H + 1 - b) <
      ∑ j ∈ range (B + 1), (m * A - D * j) * (H + 1 - j)) :
    Res w f g D A (fun _ _ => True) B (H * c1 (Fintype.card ι) D A B + B * (Fintype.card ι - D)) := by
  obtain ⟨Q, Q0, qb, qh, hQ⟩ := interp w hw f g m B H (m * A) D A le_rfl hcount
  exact (transfer D0 hDA p B B0 _ Q Q0 le_rfl 0 (by simpa using qb)).mono
    (fun z P hP _ => by simpa using hQ z _ hP.1 hP.2) (by simpa using qb)
    (add_le_add (Nat.mul_le_mul_right _ qh) (Nat.mul_le_mul_right _ (by simpa using qb)))
end CorrAgreeCount
