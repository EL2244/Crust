import CountingBasics
/-! The counting degree test with Hankel coins, and the final query count. -/
open Finset Polynomial
namespace AesProofSig
variable {S : Type} [Field S]

/-- Row i of the Hankel matrix Gamma(i, j) = g(i + j) applied to v. -/
def hank {η n : ℕ} (g : Fin (η + n - 1) → S) (v : Fin n → S) (i : Fin η) : S :=
  ∑ j : Fin n, g ⟨i + j, by omega⟩ * v j

lemma hank_nat {n : ℕ} (v : Fin n → S) (hv : v ≠ 0) (y : ℕ → S) (η : ℕ) :
    ∃ g : ℕ → S, ∀ i < η, ∑ j : Fin n, g (i + j) * v j = y i := by
  classical
  obtain ⟨j0, hj0, hmax⟩ := exists_max_image (univ.filter fun j => v j ≠ 0) id (by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv; exact ⟨j, by simpa using hj⟩)
  have h0 : v j0 ≠ 0 := by simpa using hj0
  have hz : ∀ j, j0 < j → v j = 0 := fun j hj => by
    by_contra h; exact absurd (hmax j (by simpa using h)) (not_le.2 hj)
  induction η with
  | zero => exact ⟨0, by simp⟩
  | succ η ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨fun p => g p + if p = η + j0 then (y η - ∑ j : Fin n, g (η + j) * v j) / v j0 else 0, fun i hi => ?_⟩
    simp only [add_mul, sum_add_distrib]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [hg i h, sum_eq_zero, add_zero]
      intro j _
      split_ifs with e
      · rw [hz j (by rw [Fin.lt_def]; omega), mul_zero]
      · simp
    · rw [sum_eq_single j0 (f := fun j : Fin n => (if i + j = i + j0 then _ else 0) * v j)
        (fun j _ hj => by rw [if_neg (fun e => hj (Fin.ext (by omega))), zero_mul]) (by simp), if_pos rfl]
      field_simp; ring

/-- For v nonzero, Gamma v is uniform over the eta + n - 1 Hankel coins. -/
theorem hank_uniform [Fintype S] {η n : ℕ} (v : Fin n → S) (hv : v ≠ 0) (y : Fin η → S) :
    pr (fun g : Fin (η + n - 1) → S => hank g v = y) = 1 / (Fintype.card S : ℚ) ^ η := by
  let f : (Fin (η + n - 1) → S) →+ (Fin η → S) := AddMonoidHom.mk' (fun g => hank g v) fun a b => by
    funext i; simp [hank, add_mul, sum_add_distrib]
  have hf : Function.Surjective f := fun y => by
    obtain ⟨g, hg⟩ := hank_nat v hv (fun i => if h : i < η then y ⟨i, h⟩ else 0) η
    refine ⟨fun p => g p, funext fun i => ?_⟩
    simpa [f, hank] using hg i i.2
  simpa [f] using pr_surj f hf y

section test
variable {P : Type} [Fintype P] [DecidableEq P] (x : P → S) {η n : ℕ}
  (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)

open Classical in
/-- The passing columns: not erased (in D), and R agrees with mask + Gamma column. -/
noncomputable def pass (g : Fin (η + n - 1) → S) (R : Fin η → S[X]) : Finset P :=
  D.filter fun p => ∀ i, (R i).eval (x p) = mask p i + hank g (col p) i

/-- The extractor: interpolate each row through all passing columns. -/
noncomputable def extr (g : Fin (η + n - 1) → S) (R : Fin η → S[X]) (j : Fin n) : S[X] :=
  Lagrange.interpolate (pass x D col mask g R) x fun p => col p j

lemma extr_eval (hx : Function.Injective x) (g R j) {p} (hp : p ∈ pass x D col mask g R) :
    (extr x D col mask g R j).eval (x p) = col p j :=
  Lagrange.eval_interpolate_at_node _ hx.injOn hp

lemma glue (hx : Function.Injective x) (d : ℕ) (A : Finset P) (f : P → S)
    (h : ∀ T ⊆ A, T.card = d + 2 → (Lagrange.interpolate T x f).coeff (d + 1) = 0) :
    (Lagrange.interpolate A x f).degree < (d + 1 : ℕ) := by
  by_cases hA : A.card ≤ d + 1
  · exact (Lagrange.degree_interpolate_lt _ hx.injOn).trans_le (by exact_mod_cast hA)
  obtain ⟨A0, h0, c0⟩ := exists_subset_card_eq (s := A) (n := d + 1) (by omega)
  have d0 : (Lagrange.interpolate A0 x f).degree < (d + 1 : ℕ) := by
    rw [← c0]; exact Lagrange.degree_interpolate_lt _ hx.injOn
  have : Lagrange.interpolate A0 x f = Lagrange.interpolate A x f := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hx.injOn (d0.trans_le (by exact_mod_cast (by omega))) fun p hp => ?_
    by_cases hp0 : p ∈ A0
    · exact Lagrange.eval_interpolate_at_node _ hx.injOn hp0
    have cT : (insert p A0).card = d + 2 := by rw [card_insert_of_notMem hp0, c0]
    have h1 := h (insert p A0) (insert_subset hp h0) cT
    have h2 : (Lagrange.interpolate (insert p A0) x f).degree < (d + 2 : ℕ) := by
      rw [← cT]; exact Lagrange.degree_interpolate_lt _ hx.injOn
    have h3 : (Lagrange.interpolate (insert p A0) x f).degree < (A0.card : ℕ) := by
      rw [c0, degree_lt_iff_coeff_zero]
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hm'
      · exact h1
      · exact (degree_lt_iff_coeff_zero _ _).1 h2 m hm'
    rw [← Lagrange.eq_interpolate_of_eval_eq f hx.injOn h3 fun q hq =>
      Lagrange.eval_interpolate_at_node _ hx.injOn (mem_insert_of_mem hq)]
    exact Lagrange.eval_interpolate_at_node _ hx.injOn (mem_insert_self _ _)
  rw [← this]; exact d0

/-- The counting test (after 2025/1085) for Hankel coins: except on C(N, d+2)/|S|^eta of the coins,
for EVERY answer R of degree at most d the passing columns lie on rows of degree at most d. -/
theorem test_count [Fintype S] (hx : Function.Injective x) (d : ℕ) :
    pr (fun g : Fin (η + n - 1) → S => ∃ R : Fin η → S[X], (∀ i, (R i).natDegree ≤ d) ∧
      ∃ j, ¬ (extr x D col mask g R j).natDegree ≤ d)
      ≤ (Fintype.card P).choose (d + 2) / (Fintype.card S : ℚ) ^ η := by
  classical
  let lam (T : Finset P) (f : P → S) : S := (Lagrange.interpolate T x f).coeff (d + 1)
  have hu := pr_union (e := 1 / (Fintype.card S : ℚ) ^ η) (powersetCard (d + 2) (univ : Finset P))
    (fun T (g : Fin (η + n - 1) → S) => (fun j => lam T fun p => col p j) ≠ 0 ∧
      hank g (fun j => lam T fun p => col p j) = fun i => - lam T fun p => mask p i) fun T _ => by
      by_cases h : (fun j => lam T fun p => col p j) = 0
      · rw [pr_false fun g hg => hg.1 h]; positivity
      · exact (pr_mono fun g hg => hg.2).trans (hank_uniform _ h _).le
  rw [card_powersetCard, card_univ, mul_one_div] at hu
  refine (pr_mono ?_).trans hu
  rintro g ⟨R, hR, j, hj⟩
  have : ∃ T ⊆ pass x D col mask g R, T.card = d + 2 ∧ lam T (fun p => col p j) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hj
    have := glue x hx d _ _ hh
    by_cases z : extr x D col mask g R j = 0
    · simp [z]
    · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt z).2 this)
  obtain ⟨T, hT, cT, hl⟩ := this
  refine ⟨T, mem_powersetCard.2 ⟨subset_univ _, cT⟩, fun h => hl (congrFun h j), funext fun i => ?_⟩
  have e1 : R i = Lagrange.interpolate T x
      ((fun p => mask p i) + ∑ j : Fin n, g ⟨i + j, by omega⟩ • fun p => col p j) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hx.injOn ?_ fun p hp => ?_
    · rw [cT]; exact (degree_le_of_natDegree_le (hR i)).trans_lt (by exact_mod_cast (by omega))
    · have := (mem_filter.1 (hT hp)).2 i
      simpa [hank] using this
  have e2 : (R i).coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by have := hR i; omega)
  rw [map_add, map_sum] at e1
  rw [e1, coeff_add, finsetSum_coeff] at e2
  simp only [map_smul, coeff_smul, smul_eq_mul] at e2
  simp only [hank, lam]
  linear_combination e2

/-- The coin of the last round: a set of l positions. -/
abbrev Qry (P : Type) [Fintype P] (l : ℕ) := {J : Finset P // J.card = l}

/-- Final query count: J lies inside a set of at most d positions on C(d,l)/C(N,l) of the coins. -/
theorem pr_query (l d : ℕ) (A : Finset P) (hA : A.card ≤ d) :
    pr (fun J : Qry P l => J.1 ⊆ A) ≤ (d.choose l : ℚ) / (Fintype.card P).choose l := by
  have := pr_le_of_card (P := fun J : Qry P l => J.1 ⊆ A) (n := d.choose l) fun T hT => by
    refine le_trans ?_ (Nat.choose_le_choose l hA)
    rw [← card_powersetCard]
    exact card_le_card_of_injOn (fun J => J.1) (fun J hJ => by
      simpa using mem_powersetCard.2 ⟨hT J hJ, J.2⟩) (Subtype.val_injective.injOn)
  rwa [Fintype.card_finset_len] at this

/-- The byte format's form: l indices below M, good if distinct; all in a set of at most d values on
d!/(d-l)! of the M^l coins. -/
theorem pr_tuple {I : Type} [Fintype I] [DecidableEq I] (l d : ℕ) (A : Finset I) (hA : A.card ≤ d) :
    pr (fun J : Fin l → I => Function.Injective J ∧ ∀ i, J i ∈ A)
      ≤ (d.descFactorial l : ℚ) / (Fintype.card I : ℚ) ^ l := by
  have := pr_le_of_card (P := fun J : Fin l → I => Function.Injective J ∧ ∀ i, J i ∈ A)
    (n := d.descFactorial l) fun T hT => by
    refine le_trans ?_ (Nat.descFactorial_le l hA)
    have h1 : T ⊆ univ.image fun e : Fin l ↪ A => fun i => (e i).1 := fun J hJ =>
      mem_image.2 ⟨⟨fun i => ⟨J i, (hT J hJ).2 i⟩, fun a b h => (hT J hJ).1 (congrArg Subtype.val h)⟩, mem_univ _, rfl⟩
    refine (card_le_card h1).trans (card_image_le.trans ?_)
    simp
  simpa using this
end test
end AesProofSig
#print axioms AesProofSig.hank_uniform
#print axioms AesProofSig.test_count
#print axioms AesProofSig.pr_query
#print axioms AesProofSig.pr_tuple
