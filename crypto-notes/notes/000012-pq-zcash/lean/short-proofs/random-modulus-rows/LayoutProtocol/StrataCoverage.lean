import LayoutProtocol.UniformProbability
/-! Coverage by strata, by Maclaurin's inequality. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {ι : Type} (a : ι → ℝ)
noncomputable def es (S : Finset ι) (t : ℕ) : ℝ := ∑ T ∈ powersetCard t S, ∏ i ∈ T, a i

lemma es_nn (h : ∀ i, 0 ≤ a i) (S : Finset ι) (t : ℕ) : 0 ≤ es a S t :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => h i

lemma es_succ {S : Finset ι} {i : ι} (hi : i ∈ S) (t : ℕ) :
    es a S (t + 1) = es a (S.erase i) (t + 1) + a i * es a (S.erase i) t := by
  have n : ∀ u, ∀ T ∈ powersetCard u (S.erase i), i ∉ T := fun u T hT h =>
    notMem_erase i S ((mem_powersetCard.1 hT).1 h)
  conv_lhs => rw [← insert_erase hi]
  rw [es, powersetCard_succ_insert (notMem_erase i S), sum_union, sum_image, es, es, mul_sum]
  · congr 1
    exact sum_congr rfl fun T hT => prod_insert (n _ T hT)
  · intro T hT T' hT' e
    rw [← erase_insert (n _ T hT), e, erase_insert (n _ T' hT')]
  · refine disjoint_left.2 fun T h h' => ?_
    obtain ⟨T', -, rfl⟩ := mem_image.1 h'
    exact n _ _ h (mem_insert_self _ _)

lemma es_sum (S : Finset ι) (t : ℕ) : ∑ i ∈ S, es a (S.erase i) t = (#S - t : ℕ) * es a S t := by
  have : ∀ i, es a (S.erase i) t = ∑ T ∈ powersetCard t S, if i ∉ T then ∏ j ∈ T, a j else 0 := fun i => by
    rw [← sum_filter, es]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_erase]
    tauto
  simp only [this]
  rw [sum_comm, es, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← sdiff_eq_filter, card_sdiff_of_subset h1, h2]

theorem maclaurin (h : ∀ i, 0 ≤ a i) (S : Finset ι) :
    ∀ t, (#S : ℝ) ^ t * es a S t ≤ (#S).choose t * (∑ i ∈ S, a i) ^ t
  | 0 => by simp [es]
  | t + 1 => by
    have s0 : 0 ≤ ∑ i ∈ S, a i := sum_nonneg fun i _ => h i
    rcases lt_or_ge #S (t + 1) with hn | hn
    · rw [es, powersetCard_eq_empty.2 hn, sum_empty, mul_zero]; positivity
    have ih := maclaurin h S t
    have e1 : ∑ i ∈ S, es a S (t + 1) = _ := sum_congr rfl fun i hi => es_succ a hi t
    rw [sum_add_distrib, es_sum, sum_const, nsmul_eq_mul, Nat.cast_sub hn] at e1
    have anti : AntivaryOn (fun i => es a (S.erase i) t) a S := fun i hi j hj hij => by
      have ne : i ≠ j := fun e => (e ▸ hij).false
      rcases t with _ | u
      · simp [es]
      · simp only
        rw [es_succ a (mem_erase.2 ⟨ne, hi⟩), es_succ a (mem_erase.2 ⟨ne.symm, hj⟩), erase_right_comm]
        have := es_nn a h ((S.erase i).erase j) u
        gcongr
    have c := anti.card_mul_sum_le_sum_mul_sum
    rw [es_sum] at c
    have e2 : ∑ i ∈ S, es a (S.erase i) t * a i = (t + 1) * es a S (t + 1) := by
      simp only [mul_comm (es a _ t)]
      push_cast at e1
      linarith
    have e3 : ((#S).choose (t + 1) : ℝ) * (t + 1) = (#S).choose t * (#S - t : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq #S t
    rw [e2] at c
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t + 1 by positivity)
    calc _ = (#S : ℝ) ^ t * (#S * ((t + 1) * es a S (t + 1))) := by ring
      _ ≤ (#S : ℝ) ^ t * ((#S - t : ℕ) * es a S t * ∑ i ∈ S, a i) := by gcongr
      _ = (#S : ℝ) ^ t * es a S t * ((#S - t : ℕ) * ∑ i ∈ S, a i) := by ring
      _ ≤ (#S).choose t * (∑ i ∈ S, a i) ^ t * ((#S - t : ℕ) * ∑ i ∈ S, a i) := by gcongr
      _ = _ := by linear_combination - (∑ i ∈ S, a i) ^ (t + 1) * e3
end

lemma near_le {Ω α : Type} [Fintype Ω] [Fintype α] {draw : Ω → α} {fac : ℝ} (h : Near draw fac)
    (E : α → Prop) : Pr (fun ω => E (draw ω)) ≤ fac * Pr E := by
  refine (union_le {c | E c} (fun c ω => draw ω = c) (fun c _ => h c) fun ω e => ⟨_, by simpa, rfl⟩).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Pr]; ring

theorem strata_cover {B St Pt Ω : Type} [Fintype St] [Fintype Pt] [Fintype Ω] {t : ℕ} (pt : St × Pt ↪ B)
    (draw : Ω → Coin7 St Pt t) {fac : ℝ} (h0 : 0 ≤ fac) (h : Near draw fac) (G : B → Prop) :
    Pr (fun ω => Opens pt (draw ω) G) ≤
      fac * (#{a ∈ univ.map pt | G a} / Fintype.card (St × Pt) : ℝ) ^ t := by
  refine (near_le h fun c => Opens pt c G).trans (mul_le_mul_of_nonneg_left ?_ h0)
  let a : St → ℝ := fun i => Pr fun q => G (pt (i, q))
  have a0 : ∀ i, 0 ≤ a i := fun i => Pr_nonneg _
  have e : (#{a ∈ univ.map pt | G a} / Fintype.card (St × Pt) : ℝ) = (∑ i, a i) / Fintype.card St := by
    rw [← Pr_prod fun z => G (pt z), filter_map, card_map, Pr]
    congr
  have m := maclaurin a a0 univ t
  have s0 : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => a0 i
  rw [card_univ] at m
  rw [e, Pr_prod, Fintype.card_finset_len]
  have b : ∑ T : {T : Finset St // #T = t}, (Pr fun p : St → Pt => Opens pt (T, p) G) ≤ es a univ t := by
    rw [es, sum_subtype (powersetCard t univ) (p := fun T => #T = t) (by simp)]
    refine sum_le_sum fun T _ => ?_
    refine (Pr_pi fun i (q : Pt) => i ∈ T.1 → G (pt (i, q))).trans_le ?_
    rw [← univ_inter T.1, ← prod_ite_mem, univ_inter]
    refine prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun i _ => ?_
    split_ifs with hi
    · exact Pr_mono fun q hq => hq hi
    · exact Pr_le_one _
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (b.trans ?_)
  rcases lt_or_ge (Fintype.card St) t with hn | hn
  · rw [es, powersetCard_eq_empty.2 hn, sum_empty]; positivity
  have : (0 : ℝ) < (Fintype.card St : ℝ) ^ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · exact pow_pos (by exact_mod_cast by omega) _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ this]
  linarith
end ClaimLayer.LayerProofs
