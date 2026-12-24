import DepthThree.RandomForm
import DepthThree.UnionBound
import DepthThree.WidthReduction
import Shared.LinearAlgebra.Numerical

/-!
# The correlation bound (Section 10.1)

Nearly every form defeats all narrow CNFs on all subcubes of dimension `r/4` (`most_forms_defeat_narrow`). Apply such a
form to the parities of `r` groups. A random restriction almost certainly leaves a free variable in a quarter of the
groups, so a narrow CNF then faces the form directly. Width reduction turns this into a bound for wide CNFs
(`defeatsWide_of_defeatsNarrow`).

The groups are any disjoint sets that are large enough, and a constant may be added to each parity. In this form the
bound survives a restriction, which Theorem 1.2 needs.
-/

noncomputable section

namespace DepthThree

open Filter Finset Real

variable {ι : Type} {r : ℕ} {Γ : Fin r → Finset ι}

/-- The parities of `x` on the groups `Γ i`, shifted by the constants `c i`. -/
def parities (Γ : Fin r → Finset ι) (c : Fin r → 𝔽₂) (x : ι → Bool) (i : Fin r) : 𝔽₂ :=
  c i + ∑ v ∈ Γ i, cubePoint x v

/-- On every subcube of dimension `d = r/4`, the function `q` is nearly uncorrelated with the CNFs of width
`0.07 log d`. This is inequality (10.3). -/
def DefeatsNarrow (q : (Fin r → 𝔽₂) → 𝔽₂) : Prop :=
  ∀ (I : Finset (Fin r)) (c : Fin r → 𝔽₂), #I = r / 4 →
    (cnfCorrelation ⌊0.07 * logb 2 (r / 4 : ℕ)⌋₊ fun z => bitSign (q (subcubePoint I c z))) ≤
      2 * (2 : ℝ) ^ (-0.01 * (r / 4 : ℕ) : ℝ)

/-- Applied to the parities of any disjoint groups of about `ℓ` variables or more, the function `q` is nearly
uncorrelated with the CNFs of width `ℓ (log r) / 50`. -/
def DefeatsWide (q : (Fin r → 𝔽₂) → 𝔽₂) : Prop :=
  ∀ (ι : Type) [Fintype ι] (Γ : Fin r → Finset ι) (c : Fin r → 𝔽₂) (ℓ : ℝ) (k : ℕ),
    (Pairwise fun i l => Disjoint (Γ i) (Γ l)) → 25 ≤ ℓ → (∀ i, ℓ - 1 ≤ #(Γ i)) → k ≤ ℓ * logb 2 r / 50 →
    (cnfCorrelation k fun x => bitSign (q (parities Γ c x))) ≤ (2 : ℝ) ^ (-(r : ℝ) / 500)

/-! ## Nearly every form defeats the narrow CNFs -/

theorem most_forms_defeat_narrow : ∀ᶠ r : ℕ in atTop,
    ((unif (Pair r → 𝔽₂)).pr fun a => ¬DefeatsNarrow (form a)) ≤ (2 : ℝ) ^ (-(r : ℝ) ^ (1.9 : ℝ) / 20000) := by
  have union := (by growth : Tendsto (fun r : ℕ => r / 4) atTop atTop).eventually
    (union_bound (η := 0.01) (κ := 0.07) (γ := 0.71) (θ := 0.25) (by norm_num) (by norm_num) (by norm_num)
      (by numerical) (by numerical))
  let T (r : ℕ) := 2 * ⌊(r : ℝ) ^ (0.9 : ℝ) / 1000⌋₊
  have large : ∀ᶠ r : ℕ in atTop, (0 : ℝ) < r ∧ 200 ≤ T r ∧ 100 * (⌈(r : ℝ) ^ (0.1 : ℝ)⌉₊ * T r) ≤ r / 4 ∧
      r + r + (((r / 4 : ℕ) : ℝ) ^ (1 + 0.71 : ℝ) + -0.24 * (r / 4 : ℕ) * T r) ≤ -(r : ℝ) ^ (1.9 : ℝ) / 20000 := by
    clear union
    growth
  filter_upwards [union, large] with r union ⟨r0, long, short, exponent⟩
  have blocks : r ≤ ⌈(r : ℝ) ^ (0.1 : ℝ)⌉₊ * blockSize r := by
    rify [blockSize]
    grw [← Nat.le_ceil, ← Nat.le_ceil, ← rpow_add r0]
    norm_num
  have one (Q : {I : Finset (Fin r) // #I = r / 4} × (Fin r → 𝔽₂)) :=
    union Q.1.1 _ (unif (Pair r → 𝔽₂)) (fun a z => bitSign (form a (subcubePoint Q.1.1 Q.2 z))) _
      ((Fintype.card_coe _).trans Q.1.2) (fun _ _ => (abs_bitSign _).le)
      (pr_form_correlated_le (T := T r) blocks (even_two_mul _) long short Q.1.2 Q.2)
  have subcubes : Fintype.card ({I : Finset (Fin r) // #I = r / 4} × (Fin r → 𝔽₂)) ≤ 2 ^ r * 2 ^ r :=
    (Fintype.card_prod _ _).trans_le (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans (by simp)) (by simp))
  refine le_trans (Law.pr_mono _ fun a fails => by_contra fun no => fails fun I c hI => not_lt.1 fun h =>
    no ⟨(⟨I, hI⟩, c), h⟩) ((Law.pr_exists_le_card_mul_const _ one).trans ?_)
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le one_le_two exponent)
  simp only [rpow_add two_pos, rpow_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast subcubes) (by positivity)

/-! ## Parities under a restriction -/

/-- A parity of fewer variables is still a parity. -/
theorem parities_piecewise [DecidableEq ι] (Γ : Fin r → Finset ι) (c : Fin r → 𝔽₂) (P : Finset ι) (x y : ι → Bool) :
    parities Γ c (P.piecewise y x) = parities (Γ · ∩ P) (parities (Γ · \ P) c x) y := by
  funext i
  simp only [parities, add_assoc]
  conv_lhs => rw [← sdiff_union_inter (Γ i) P, sum_union (disjoint_sdiff_inter _ _)]
  exact congrArg _ (congrArg₂ _ (sum_congr rfl fun v hv => by simp [cubePoint, piecewise, (mem_sdiff.1 hv).2])
    (sum_congr rfl fun v hv => by simp [cubePoint, piecewise, (mem_inter.1 hv).2]))

/-- If one variable `v i` is kept in each of the groups `i ∈ I`, then the parities range over a subcube. -/
theorem parities_extend (disjoint : Pairwise fun i l => Disjoint (Γ i) (Γ l)) {I : Finset (Fin r)} {v : I → ι}
    (inj : Function.Injective v) (hv : ∀ i : I, v i ∈ Γ i) (c : Fin r → 𝔽₂) (x : ι → Bool) (z : I → Bool) :
    parities Γ c (Function.extend v z x) = subcubePoint I (parities Γ c (Function.extend v (fun _ => false) x)) z := by
  classical
  funext l
  have owner (i : I) (h : v i ∈ Γ l) : i.1 = l := by_contra fun ne => disjoint_left.1 (disjoint ne) (hv i) h
  have unchanged (w : ι) (h : ¬∃ i, v i = w) :
      (cubePoint (Function.extend v z x) w : 𝔽₂) = cubePoint (Function.extend v (fun _ => false) x) w := by
    simp only [cubePoint, Function.extend_apply' _ _ _ h]
  simp only [subcubePoint, parities, add_assoc, add_right_inj]
  split_ifs with hl
  · rw [← sum_erase_add _ _ (hv ⟨l, hl⟩), ← sum_erase_add _ _ (hv ⟨l, hl⟩), add_assoc]
    refine congrArg₂ _ (sum_congr rfl fun w hw => unchanged w ?_) (by simp [cubePoint, inj.extend_apply])
    rintro ⟨i, rfl⟩
    exact ne_of_mem_erase hw (congrArg v (Subtype.ext (owner i (mem_of_mem_erase hw))))
  · rw [add_zero]
    exact sum_congr rfl fun w hw => unchanged w fun ⟨i, eq⟩ => hl (owner i (eq ▸ hw) ▸ i.2)

/-- **Step 2 of Proposition 10.2.** If a quarter of the groups are not empty, a narrow CNF faces `q` directly. -/
theorem DefeatsNarrow.parities [Fintype ι] {q : (Fin r → 𝔽₂) → 𝔽₂} (h : DefeatsNarrow q)
    (disjoint : Pairwise fun i l => Disjoint (Γ i) (Γ l)) {I : Finset (Fin r)} (hI : #I = r / 4)
    (alive : ∀ i ∈ I, (Γ i).Nonempty) (c : Fin r → 𝔽₂) :
    (cnfCorrelation ⌊0.07 * logb 2 (r / 4 : ℕ)⌋₊ fun x => bitSign (q (parities Γ c x))) ≤
      2 * (2 : ℝ) ^ (-0.01 * (r / 4 : ℕ) : ℝ) := by
  choose v hv using fun i : I => alive i i.2
  have inj : Function.Injective v := fun i l eq =>
    Subtype.ext (by_contra fun ne => disjoint_left.1 (disjoint ne) (hv i) (eq ▸ hv l))
  refine (cnfCorrelation_le_ex_extend inj _).trans (Law.ex_le_const _ fun x => ?_)
  refine le_of_eq_of_le (congrArg _ (funext fun z => ?_))
    (h I (DepthThree.parities Γ c (Function.extend v (fun _ => false) x)) hI)
  rw [parities_extend disjoint inj hv]

/-- **Step 3 of Proposition 10.2.** If a random set misses each group with probability at most `0.62`, it is almost
certain to meet a quarter of them. -/
theorem pr_few_groups_alive [Fintype ι] [DecidableEq ι] (disjoint : Pairwise fun i l => Disjoint (Γ i) (Γ l)) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (miss : ∀ i, (1 - p) ^ #(Γ i) ≤ 0.62) :
    ((randomSubset ι p).pr fun P => #{i | ¬Disjoint (Γ i) P} < r / 4) ≤ (2 : ℝ) ^ (-0.05 * r : ℝ) := by
  -- Markov's inequality, for the number of sets of groups that are all missed.
  have mean : ((randomSubset ι p).ex fun P => (2 : ℝ) ^ #{i | Disjoint (Γ i) P}) ≤ (2 : ℝ) ^ (0.7 * r : ℝ) := by
    calc _ = ∑ A : Finset (Fin r), (randomSubset ι p).pr (Disjoint (A.biUnion Γ) ·) := by
          rw [← Law.ex_card_filter]
          refine Law.ex_congr _ fun P => ?_
          rw [show ({A | Disjoint (A.biUnion Γ) P} : Finset (Finset (Fin r))) = powerset {i | Disjoint (Γ i) P} by
            ext A; simp [disjoint_biUnion_left, subset_iff], card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      _ = ∏ i, (1 + (1 - p) ^ #(Γ i)) := by
          rw [prod_one_add, powerset_univ]
          exact sum_congr rfl fun A _ => by
            rw [pr_randomSubset_disjoint h0 h1, card_biUnion fun i _ l _ ne => disjoint ne, prod_pow_eq_pow_sum]
      _ ≤ ∏ _i : Fin r, (2 : ℝ) ^ (0.7 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (pow_nonneg (sub_nonneg.2 h1) _)) fun i _ =>
            (add_le_add le_rfl (miss i)).trans (by numerical)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, rpow_mul zero_le_two, rpow_natCast]
  have pos : (0 : ℝ) < 2 ^ (0.75 * r : ℝ) := by positivity
  calc _ ≤ (randomSubset ι p).pr fun P => (2 : ℝ) ^ (0.75 * r : ℝ) ≤ (2 : ℝ) ^ #{i | Disjoint (Γ i) P} :=
        Law.pr_mono _ fun P few => by
          have total := card_filter_add_card_filter_not (s := univ) fun i => Disjoint (Γ i) P
          rw [card_univ, Fintype.card_fin] at total
          have : (3 * r : ℝ) ≤ 4 * #{i | Disjoint (Γ i) P} := by norm_cast; omega
          rw [← rpow_natCast]
          exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ ≤ (2 : ℝ) ^ (0.7 * r : ℝ) / (2 : ℝ) ^ (0.75 * r : ℝ) :=
        (Law.pr_ge_le _ (fun _ => pow_nonneg zero_le_two _) pos).trans (div_le_div_of_nonneg_right mean pos.le)
    _ ≤ _ := (rpow_sub two_pos _ _).ge.trans (rpow_le_rpow_of_exponent_le one_le_two (by linarith))

/-- **Proposition 10.2.** A function that defeats the narrow CNFs, when applied to parities, defeats the wide ones. -/
theorem defeatsWide_of_defeatsNarrow : ∀ᶠ r : ℕ in atTop, ∀ q : (Fin r → 𝔽₂) → 𝔽₂, DefeatsNarrow q → DefeatsWide q := by
  have large : ∀ᶠ r : ℕ in atTop, 0.06 * logb 2 r ≤ ⌊0.07 * logb 2 (r / 4 : ℕ)⌋₊ + 1 ∧
      2 * (2 * (2 : ℝ) ^ (-0.01 * (r / 4 : ℕ) : ℝ) + (2 : ℝ) ^ (-0.05 * r : ℝ)) ≤ (2 : ℝ) ^ (-(r : ℝ) / 500) := by
    growth
  filter_upwards [large] with r ⟨width, total⟩ q narrow ι _ Γ c ℓ k disjoint hℓ big hk
  classical
  obtain ⟨p, h0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ ℓ * p = 1 / 2 := ⟨1 / 2 / ℓ, by positivity, mul_div_cancel₀ _ (by linarith)⟩
  have h1 : p ≤ 0.02 := by linarith [mul_le_mul_of_nonneg_right hℓ h0]
  have miss (i) : (1 - p) ^ #(Γ i) ≤ 0.62 :=
    (one_sub_pow_le_exp_neg_mul (by linarith) _).trans <| le_trans
      (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right (big i) h0])) (by numerical : exp (-0.48) ≤ 0.62)
  have hj : 2 * exp 1 * k * (p / (1 - p)) ≤ 0.06 * logb 2 r := by
    have log0 := logb_two_natCast_nonneg r
    have kp : k * p ≤ logb 2 r / 100 :=
      (mul_le_mul_of_nonneg_right hk h0).trans_eq (by linear_combination logb 2 r / 50 * hp)
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul exp_one_lt_d9.le kp (by positivity) (by norm_num), mul_le_mul_of_nonneg_left h1 log0]
  refine (cnfCorrelation_le_of_narrow h0 (by linarith) (hj.trans width) (Law.pure ())
    (g := fun _ x => bitSign (q (parities Γ c x))) (fun _ _ => (abs_bitSign _).le)
    (bad := fun P => #{i | ¬Disjoint (Γ i) P} < r / 4) (ε := 2 * (2 : ℝ) ^ (-0.01 * (r / 4 : ℕ) : ℝ)) (by positivity)
    fun P many x => ?_).trans (by linarith [pr_few_groups_alive disjoint h0 (by linarith) miss])
  obtain ⟨I, alive, hI⟩ := exists_subset_card_eq (not_lt.1 many)
  simp only [Law.ex_pure, parities_piecewise]
  exact narrow.parities (fun i l ne => (disjoint ne).mono inter_subset_left inter_subset_left) hI
    (fun i hi => not_disjoint_iff_nonempty_inter.1 (mem_filter.1 (alive hi)).2) _

/-- Andreev's trick needs just one good form. -/
theorem exists_form_defeatsWide : ∀ᶠ r : ℕ in atTop, ∃ a : Pair r → 𝔽₂, DefeatsWide (form a) := by
  have large : ∀ᶠ r : ℕ in atTop, (2 : ℝ) ^ (-(r : ℝ) ^ (1.9 : ℝ) / 20000) < 1 := by growth
  filter_upwards [most_forms_defeat_narrow, defeatsWide_of_defeatsNarrow, large] with r most wide lt
  obtain ⟨a, -, ha⟩ := Law.exists_not_of_pr_lt_one _ (most.trans_lt lt)
  exact ⟨a, wide _ (not_not.1 ha)⟩

/-! ## The groups of Definition 6.1 -/

theorem mem_group {m : ℕ} {i : Fin r} {v : Fin m} : v ∈ group m r i ↔ v.val ∈ Ico (i * m / r) ((i + 1) * m / r) := by
  rw [group, mem_filter, mem_Ico, ← Nat.div_lt_iff_lt_mul i.pos, ← Nat.le_div_iff_mul_le i.pos]
  simp only [mem_univ, true_and]
  omega

theorem group_disjoint (m r : ℕ) : Pairwise fun i l => Disjoint (group m r i) (group m r l) := by
  refine fun i l ne => disjoint_left.2 fun v hi hl => ne (Fin.ext ?_)
  have := Nat.lt_of_mul_lt_mul_right ((mem_filter.1 hi).2.1.trans_le (mem_filter.1 hl).2.2)
  have := Nat.lt_of_mul_lt_mul_right ((mem_filter.1 hl).2.1.trans_le (mem_filter.1 hi).2.2)
  omega

theorem card_group (m : ℕ) (i : Fin r) : (m / r - 1 : ℝ) ≤ #(group m r i) ∧ #(group m r i) ≤ (m / r + 1 : ℝ) := by
  have last : (i + 1) * m / r ≤ m := Nat.div_le_of_le_mul (Nat.mul_le_mul_right m i.2)
  have interval : (group m r i).image Fin.val = Ico (i * m / r) ((i + 1) * m / r) := Finset.ext fun v =>
    ⟨fun h => by obtain ⟨w, hw, rfl⟩ := mem_image.1 h; exact mem_group.1 hw,
      fun h => mem_image.2 ⟨⟨v, (mem_Ico.1 h).2.trans_le last⟩, mem_group.2 h, rfl⟩⟩
  have round (n : ℕ) : ((n * m / r : ℕ) : ℝ) ≤ n * (m / r) ∧ n * (m / r) < ((n * m / r : ℕ) : ℝ) + 1 := by
    rw [← mul_div_assoc, ← Nat.cast_mul, ← Nat.floor_div_eq_div (K := ℝ)]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rw [← card_image_of_injective _ Fin.val_injective, interval, Nat.card_Ico,
    Nat.cast_sub (Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.le_add_right _ 1)))]
  have next := round (i + 1)
  rw [Nat.cast_succ] at next
  constructor <;> linarith [(round i).1, (round i).2, next.1, next.2]

theorem sign_formOfParities (m : ℕ) (a : Pair r → 𝔽₂) :
    (sign fun x => formOfParities m r (Sum.elim a x)) = fun x => bitSign (form a (parities (group m r) 0 x)) :=
  funext fun _ => congrArg (fun y => bitSign (form a y)) (funext fun _ => (zero_add _).symm)

/-- What a good form achieves with the groups of Definition 6.1. -/
theorem DefeatsWide.formOfParities {a : Pair r → 𝔽₂} (h : DefeatsWide (form a)) {m k : ℕ} (pos : 0 < r)
    (hm : 25 * r ≤ m) (hk : k * r ≤ m * logb 2 r / 50) :
    cnfCorrelation k (sign fun x => formOfParities m r (Sum.elim a x)) ≤ (2 : ℝ) ^ (-(r : ℝ) / 500) := by
  have r0 : (0 : ℝ) < r := Nat.cast_pos.2 pos
  rw [sign_formOfParities]
  exact h _ _ _ (m / r) k (group_disjoint m r) ((le_div_iff₀ r0).2 (by exact_mod_cast hm)) (fun i => (card_group m i).1)
    (((le_div_iff₀ r0).2 hk).trans_eq (by ring))

/-- **Theorem 6.2.** -/
theorem correlation_bound : CorrelationBound := by
  have large : ∀ᶠ r : ℕ in atTop, 0 < r ∧ (25 * r : ℝ) ^ (0.52 : ℝ) < r := by growth
  filter_upwards [most_forms_defeat_narrow, defeatsWide_of_defeatsNarrow, large] with r most wide ⟨pos, lt⟩ m hr
  have hm : 25 * r ≤ m := le_of_not_ge fun h =>
    lt.not_ge (hr.trans (rpow_le_rpow m.cast_nonneg (by exact_mod_cast h) (by norm_num)))
  rw [Law.pr_not, sub_le_comm] at most
  exact most.trans <| Law.pr_mono _ fun a narrow k F width hk =>
    ((narrow_iff_cnf.2 ⟨F, width, rfl⟩).correlation_le _).trans ((wide _ narrow).formOfParities pos hm hk)

end DepthThree
