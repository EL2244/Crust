-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.InvariantBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma ind_sum_le_ind {ι : Type} (s : Finset ι) (P : ι → Prop) (Q : Prop)
    (hu : ∀ p ∈ s, ∀ q ∈ s, P p → P q → p = q) (hQ : ∀ p ∈ s, P p → Q) :
    ∑ p ∈ s, ind (P p) ≤ ind Q := by
  by_cases h : ∃ p ∈ s, P p
  · obtain ⟨p, hp, hP⟩ := h
    rw [sum_eq_single_of_mem p hp fun q hq hne => ind_neg fun hq' => hne (hu q hq p hp hq' hP)]
    exact ind_mono (hQ p hp)
  · rw [sum_eq_zero fun p hp => ind_neg fun hP => h ⟨p, hp, hP⟩]; exact ind_nonneg _

lemma ind_le_sum_ind {ι : Type} (s : Finset ι) (p : ι → Prop) {Q : Prop} (h : Q → ∃ i ∈ s, p i) :
    ind Q ≤ ∑ i ∈ s, ind (p i) := by
  by_cases hq : Q
  · rw [ind_pos hq]; obtain ⟨i, hi, hp⟩ := h hq
    rw [← ind_pos hp]; exact single_le_sum (f := fun i => ind (p i)) (fun _ _ => ind_nonneg _) hi
  · rw [ind_neg hq]; exact sum_nonneg fun _ _ => ind_nonneg _

namespace Scheme
variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} {st : State X (Om X Y M R0 R pa)} {s : Fin pa.S}

abbrev pool_idx (s : Fin pa.S) (j : pa.PJ) : pa.Idx := .inr (s, .inl j)

lemma pool_closure_split (j : pa.PJ) (ω : (Om X Y M R0 R pa)) :
    sc.Cl st s ω = sc.leak st ω (ω.pool s j) ∪ sc.ClA st s (· ≠ j) ω := by
  ext U
  simp only [Cl, ClA, mem_biUnion, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    by_cases e : i = j
    · exact Or.inl (e ▸ hi)
    · exact Or.inr ⟨i, e, hi⟩
  · rintro (h | ⟨i, -, hi⟩)
    · exact ⟨j, h⟩
    · exact ⟨i, hi⟩

lemma pool_leak_zero {ω : (Om X Y M R0 R pa)} {c : Cell X M R pa.k} (h : c.2.1 = 0) : sc.leak st ω c = ∅ := by
  simp [leak, h, Fin.ext_iff]
lemma pool_leak_two {ω : (Om X Y M R0 R pa)} {c : Cell X M R pa.k} (h : c.2.1 = 2) (hg : sc.good ω c.1) :
    sc.leak st ω c = scat (sc.W ω c.1) c.2.2 := by simp [leak, h, hg, Fin.ext_iff]

lemma pool_unused_count (ω : (Om X Y M R0 R pa)) : (ω.un s : ℝ) = ∑ j, ind ((ω.cell (pool_idx s j)).2.1 = 0) := by
  simp only [Om.un, ind, card_filter]; push_cast
  exact sum_congr rfl fun j _ => by rw [Om.pool_eq]

structure TTokSet (sc : Scheme X Y M R0 R SK PK S) (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S) (j : pa.PJ)
    (ω ω' : (Om X Y M R0 R pa)) (c : Cell X M R pa.k) : Prop where
  CC : sc.CC st s ω' = sc.CC st s ω
  leak : sc.leak st ω' = sc.leak st ω
  O : st.O ω' = st.O ω
  view : ∀ τ, sc.view st s τ ω' = sc.view st s τ ω
  pi : st.pi ω' = st.pi ω
  W : sc.W ω' = sc.W ω
  good : sc.good ω' = sc.good ω
  Vr : sc.Vr ω' = sc.Vr ω
  tab : ω'.tab = ω.tab
  scp : sc.scp ω' = sc.scp ω
  pool : ω'.pool s j = c
  ClA : (ω.cell (pool_idx s j)).2.1 = 0 → sc.ClA st s (· ≠ j) ω' = sc.Cl st s ω
  un : (ω.cell (pool_idx s j)).2.1 = 0 → c.2.1 ≠ 0 → ω'.un s + 1 = ω.un s

lemma pool_cell_set (hi : sc.Inv st s) (j : pa.PJ) (ω : (Om X Y M R0 R pa)) (c : Cell X M R pa.k) :
    TTokSet sc st s j ω (ω.set (pool_idx s j) c) c := by
  have he : ∀ a, pa.early s a → (ω.set (pool_idx s j) c).cell a = ω.cell a := fun a ha =>
    ω.set_cell_ne (by rintro rfl; simp [Par.early] at ha) c
  obtain ⟨a1, a2, a3, a4, -, -⟩ := hi.loc' (ω := ω) (ω' := ω.set (pool_idx s j) c) rfl rfl he
  obtain ⟨-, -, b3, b4, -, b6, -⟩ := sc.h0_congr (ω := ω) (ω' := ω.set (pool_idx s j) c) rfl rfl
    fun i => he _ trivial
  have hp : ∀ i, i ≠ j → (ω.set (pool_idx s j) c).pool s i = ω.pool s i := fun i hij =>
    ω.set_cell_ne (by simpa using hij) c
  have hj : (ω.set (pool_idx s j) c).pool s j = c := ω.set_cell _ c
  refine ⟨a1, a2, a3, a4, (hi.loc ω (ω.set (pool_idx s j) c) rfl rfl he).2.2, b3, b4, rfl, rfl, b6, hj, fun h0 => ?_,
    fun h0 hc => ?_⟩
  · rw [pool_closure_split j ω, pool_leak_zero (c := ω.pool s j) h0, empty_union]
    exact biUnion_congr rfl fun i hi => by rw [a2, hp i (by simpa using hi)]
  · have : (univ.filter fun i => (ω.pool s i).2.1 = 0) =
        insert j (univ.filter fun i => ((ω.set (pool_idx s j) c).pool s i).2.1 = 0) := by
      ext i
      by_cases e : i = j
      · subst e; exact iff_of_true (mem_filter.2 ⟨mem_univ _, h0⟩) (mem_insert_self _ _)
      · simp [e, hp i e]
    rw [Om.un, Om.un, this, card_insert_of_notMem (by simpa [hj] using hc)]

variable (sc) in
def pool_weight (ω : (Om X Y M R0 R pa)) (A : Finset X) : ℝ :=
  if A = ∅ then 1 else pa.m * sc.rho.E fun ρ => ind (sc.good ω ρ ∧ A ⊆ sc.W ω ρ)
lemma pool_weight_nonneg (ω : (Om X Y M R0 R pa)) (A : Finset X) : 0 ≤ sc.pool_weight ω A := by
  unfold pool_weight; split_ifs
  · exact zero_le_one
  · exact mul_nonneg (by positivity) (Law.E_nonneg _ fun _ => ind_nonneg _)
lemma pool_weight_set (hi : sc.Inv st s) (ω : (Om X Y M R0 R pa)) (j c) : sc.pool_weight (ω.set (pool_idx s j) c) = sc.pool_weight ω := by
  have F := pool_cell_set hi j ω c
  funext A; simp only [pool_weight, F.good, F.W]

lemma pool_leak_single (hi : sc.Inv st s) (Z : (Om X Y M R0 R pa) → ℝ) (Z0 : ∀ ω, 0 ≤ Z ω)
    (hZ : ∀ ω j c, Z (ω.set (pool_idx s j) c) = Z ω) (τ1 C1 : Fam X) (Ys : Finset X) (u : ℕ)
    (hu : pa.m ≤ 16 * u) :
    ((sc.PO pa).E fun ω => Z ω * (pa.m * sc.rho.E fun ρ => (labs X pa.k pa.v).E fun l =>
        ind ((sc.good ω ρ ∧ Ys ⊆ sc.Vr ω ρ) ∧ scat (sc.W ω ρ) l = τ1))
        * ind (sc.Cl st s ω = C1 ∧ u + 1 ≤ ω.un s))
      ≤ 16 * (sc.PO pa).E fun ω => Z ω * ∑ j, ind (sc.leak st ω (ω.pool s j) = τ1 ∧
        sc.ClA st s (· ≠ j) ω = C1 ∧ u ≤ ω.un s ∧ (ω.pool s j).2.1 ≠ 0 ∧ sc.good ω (ω.pool s j).1 ∧
        Ys ⊆ sc.Vr ω (ω.pool s j).1) := by
  calc _ ≤ (sc.PO pa).E fun ω => 16 * ∑ j, ind ((ω.cell (pool_idx s j)).2.1 = 0) *
          (Z ω * (sc.rho.E fun ρ => (labs X pa.k pa.v).E fun l =>
        ind ((sc.good ω ρ ∧ Ys ⊆ sc.Vr ω ρ) ∧ scat (sc.W ω ρ) l = τ1))
          * ind (sc.Cl st s ω = C1 ∧ u + 1 ≤ ω.un s)) := by
        refine Law.E_mono _ fun ω => ?_
        rw [← sum_mul, ← pool_unused_count]
        by_cases h : sc.Cl st s ω = C1 ∧ u + 1 ≤ ω.un s
        · have : (pa.m : ℝ) ≤ 16 * ω.un s := by have := h.2; exact_mod_cast (by omega)
          have hs : 0 ≤ sc.rho.E fun ρ => (labs X pa.k pa.v).E fun l =>
              ind ((sc.good ω ρ ∧ Ys ⊆ sc.Vr ω ρ) ∧ scat (sc.W ω ρ) l = τ1) :=
            Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
          rw [ind_pos h]
          nlinarith [mul_nonneg (Z0 ω) hs]
        · rw [ind_neg h]; simp
    _ ≤ _ := by
        simp only [Law.E_mul, mul_sum, Law.E_sum]
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine le_trans (le_trans ?_ (sc.PO_palm (pool_idx s j) 2 _).ge) (Law.E_mono _ fun ω =>
          mul_le_of_le_one_left (mul_nonneg (Z0 ω) (ind_nonneg _)) (ind_le_one _))
        refine Law.E_mono _ fun ω => ?_
        by_cases h0 : (ω.cell (pool_idx s j)).2.1 = 0
        swap
        · simp [ind_neg h0]
        refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
        simp only [hZ, Law.E_mul, mul_assoc, ← Law.E_mul']
        refine mul_le_mul_of_nonneg_left (Law.E_mono _ fun ρ => Law.E_mono _ fun l => ?_) (Z0 ω)
        rw [← ind_and']
        refine ind_mono fun ⟨⟨⟨g1, g0⟩, g2⟩, g3, g4⟩ => ?_
        have F := pool_cell_set hi j ω (ρ, 2, l)
        have := F.un h0 (by simp [Fin.ext_iff])
        rw [F.leak, F.pool, F.ClA h0, pool_leak_two rfl g1, F.good, F.Vr]
        exact ⟨g2, g3, by omega, by simp [Fin.ext_iff], g1, g0⟩

lemma pool_leak_fill (h : sc.Hyp pa) (hi : sc.Inv st s) (pt : Fin pa.k → Fam X) (bl : Fin pa.k → Finset X)
    (hp : ∀ i, IsPart (bl i) (pt i)) (hc : ∀ i, (bl i).card ≤ pa.k)
    (hd : ∀ i i', i ≠ i' → Disjoint (pt i) (pt i')) (C0 : Fam X) (h0 : ∀ i, Disjoint (pt i) C0)
    (I : Finset (Fin pa.k)) : ∀ (Z : (Om X Y M R0 R pa) → ℝ) (u : ℕ), (∀ ω, 0 ≤ Z ω) →
    (∀ ω j c, Z (ω.set (pool_idx s j) c) = Z ω) → pa.m ≤ 16 * u →
    ((sc.PO pa).E fun ω => Z ω * (∏ i ∈ I, sc.pool_weight ω (bl i)) * ind (sc.Cl st s ω = C0 ∧ u + I.card ≤ ω.un s))
      ≤ (∏ i ∈ I, 16 * pa.c3 ^ (bl i).card) *
        (sc.PO pa).E fun ω => Z ω * ind (sc.Cl st s ω = C0 ∪ I.biUnion pt ∧ u ≤ ω.un s) := by
  have c1 := c3_one pa
  induction I using Finset.induction_on with
  | empty => intro Z u _ _ _; simp
  | insert i I hI ih =>
    intro Z u Z0 hZ hu
    have A := ih (fun ω => Z ω * sc.pool_weight ω (bl i)) (u + 1) (fun ω => mul_nonneg (Z0 ω) (pool_weight_nonneg _ _))
      (fun ω j c => by rw [hZ, pool_weight_set hi]) (by omega)
    simp only [prod_insert hI, card_insert_of_notMem hI, biUnion_insert]
    refine le_trans (le_of_eq ?_) (A.trans ?_)
    · congr 1; funext ω; rw [show u + (I.card + 1) = u + 1 + I.card by omega]; ring
    rw [mul_comm (16 * _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => by positivity)
    have E0 : 0 ≤ (sc.PO pa).E fun ω => Z ω * ind (sc.Cl st s ω = C0 ∪ (pt i ∪ I.biUnion pt) ∧ u ≤ ω.un s) :=
      Law.E_nonneg _ fun ω => mul_nonneg (Z0 ω) (ind_nonneg _)
    by_cases he : pt i = ∅
    · have hb : bl i = ∅ := by rw [← (hp i).union, he]; rfl
      refine le_trans (Law.E_mono _ fun ω => ?_) (le_mul_of_one_le_left E0 (by rw [hb]; simp))
      rw [hb, pool_weight, if_pos rfl, mul_one, he, empty_union]
      exact mul_le_mul_of_nonneg_left (ind_mono fun H => ⟨H.1, by have := H.2; omega⟩) (Z0 ω)
    · obtain ⟨U, hU⟩ := nonempty_iff_ne_empty.2 he
      have hb : bl i ≠ ∅ := fun e => (hp i).ne (by
        have := (hp i).sub hU; rw [e, subset_empty] at this; exact this ▸ hU)
      have hU2 : U ∉ C0 ∪ I.biUnion pt := fun hm => by
        rcases mem_union.1 hm with hm | hm
        · exact disjoint_left.1 (h0 i) hU hm
        · obtain ⟨i', a, b⟩ := mem_biUnion.1 hm
          exact disjoint_left.1 (hd i i' fun e => hI (e ▸ a)) hU b
      have B := pool_leak_single hi Z Z0 hZ (pt i) (C0 ∪ I.biUnion pt) ∅ u hu
      rw [mul_comm (16 : ℝ), mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.trans (mul_le_mul_of_nonneg_left
        (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (ind_sum_le_ind _ _ _ ?_ ?_) (Z0 ω))
        (by norm_num))) (by positivity))
      · rw [← Law.E_mul]
        refine Law.E_mono _ fun ω => ?_
        have f := sc.family_cover_bound h ω (hp i) he (hc i)
        simp only [empty_subset, and_true, pool_weight, if_neg hb]
        refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left f (by positivity)) (Z0 ω)) (ind_nonneg _)) (le_of_eq ?_)
        unfold scp; ring
      · intro j _ j' _ a b
        by_contra hne
        refine hU2 (b.2.1 ▸ mem_biUnion.2 ⟨j, by simpa using hne, by rw [a.1]; exact hU⟩)
      · intro j _ a
        refine ⟨?_, a.2.2.1⟩
        rw [pool_closure_split j, a.1, a.2.1, union_left_comm]

def tTokblk {k : ℕ} (lab : X → Option (Fin k)) (i : Fin k) : Finset X := univ.filter fun x => lab x = some i
def TTokCov {k : ℕ} (τ : Fam X) (lab : X → Option (Fin k)) : Prop :=
  (∀ x, lab x ≠ none ↔ x ∈ τ.biUnion id) ∧ ∀ U ∈ τ, ∃ i, ∀ x ∈ U, lab x = some i
variable (sc) in
def pool_weight_prod (ω : (Om X Y M R0 R pa)) (lab : X → Option (Fin pa.k)) : ℝ := ∏ i, sc.pool_weight ω (tTokblk lab i)
lemma pool_weight_prod_nonneg (ω : (Om X Y M R0 R pa)) (lab) : 0 ≤ sc.pool_weight_prod ω lab := prod_nonneg fun _ _ => pool_weight_nonneg _ _

lemma pool_weight_prod_update (ω : (Om X Y M R0 R pa)) {lab : X → Option (Fin pa.k)} {y : X} (hy : lab y = none) (i) :
    sc.pool_weight_prod ω (Function.update lab y (some i))
      = sc.pool_weight ω (insert y (tTokblk lab i)) * ∏ i' ∈ univ.erase i, sc.pool_weight ω (tTokblk lab i') := by
  rw [pool_weight_prod, ← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · congr 1; ext x
    by_cases e : x = y <;> simp [tTokblk, e]
  · refine prod_congr rfl fun i' hi' => ?_
    congr 1; ext x
    by_cases e : x = y
    · simp [tTokblk, e, hy, (ne_of_mem_erase hi').symm]
    · simp [tTokblk, e]

/-- a family lies in the pool's leak with chance at most a sum of products -/
lemma pool_leak_cover (hi : sc.Inv st s) (Mx : (Om X Y M R0 R pa) → ℝ) (M0 : ∀ ω, 0 ≤ Mx ω) : ∀ n ≤ pa.k, ∀ (τ : Fam X) (Z : (Om X Y M R0 R pa) → ℝ),
    IsPart (τ.biUnion id) τ → τ.card ≤ n → (∀ ω, 0 ≤ Z ω) → (∀ ω j c, Z (ω.set (pool_idx s j) c) = Z ω) →
    (∀ ω lab, TTokCov τ lab → (∀ x i, lab x = some i → (i : ℕ) < n) → Z ω * sc.pool_weight_prod ω lab ≤ Mx ω) →
    ((sc.PO pa).E fun ω => Z ω * ind (τ ⊆ sc.Cl st s ω)) ≤ (n : ℝ) ^ τ.card * (sc.PO pa).E Mx := by
  have base : ∀ (n : ℕ) (Z : (Om X Y M R0 R pa) → ℝ), (∀ ω lab, TTokCov ∅ lab → (∀ x i, lab x = some i → (i : ℕ) < n) →
      Z ω * sc.pool_weight_prod ω lab ≤ Mx ω) → ((sc.PO pa).E fun ω => Z ω * ind (∅ ⊆ sc.Cl st s ω))
        ≤ (n : ℝ) ^ (∅ : Fam X).card * (sc.PO pa).E Mx := fun n Z H => by
    rw [card_empty, pow_zero, one_mul]
    refine Law.E_mono _ fun ω => ?_
    have := H ω (fun _ => none) ⟨by simp, by simp⟩ (by simp)
    simpa [pool_weight_prod, tTokblk, pool_weight, ind] using this
  intro n
  induction n with
  | zero =>
    intro _ τ Z _ hc _ _ H
    obtain rfl : τ = ∅ := card_eq_zero.1 (by omega)
    exact base 0 Z H
  | succ n ih =>
    intro hn τ Z hp hc Z0 hZ H
    by_cases hne : τ = ∅
    · subst hne; exact base _ Z H
    have step : ∀ τ2 ∈ τ.ssubsets, ∑ j : pa.PJ,
        ((sc.PO pa).E fun ω => Z ω * (ind (sc.good ω (ω.pool s j).1 ∧
          (τ \ τ2).biUnion id ⊆ sc.W ω (ω.pool s j).1) * ind (τ2 ⊆ sc.ClA st s (· ≠ j) ω)))
        ≤ (n : ℝ) ^ τ2.card * (sc.PO pa).E Mx := by
      intro τ2 h2
      have ss := mem_ssubsets.1 h2
      have hlt := card_lt_card ss
      set B := (τ \ τ2).biUnion id with hB
      have hB0 : B ≠ ∅ := by
        obtain ⟨U, a, b⟩ := exists_of_ssubset ss
        intro e
        have : U ⊆ B := subset_biUnion_of_mem id (mem_sdiff.2 ⟨a, b⟩)
        rw [e, subset_empty] at this; exact hp.ne (this ▸ a)
      have hdis : ∀ x ∈ B, x ∉ τ2.biUnion id := fun x hx hx2 => by
        obtain ⟨U, a, b⟩ := mem_biUnion.1 hx
        obtain ⟨U', a', b'⟩ := mem_biUnion.1 hx2
        exact disjoint_left.1 (hp.disj U (mem_sdiff.1 a).1 U' (ss.1 a')
          fun e => (mem_sdiff.1 a).2 (e ▸ a')) b b'
      have I := ih (by omega) τ2 (fun ω => Z ω * sc.pool_weight ω B)
        ⟨rfl, fun e => hp.ne (ss.1 e), fun U a U' b => hp.disj U (ss.1 a) U' (ss.1 b)⟩ (by omega)
        (fun ω => mul_nonneg (Z0 ω) (pool_weight_nonneg _ _)) (fun ω j c => by rw [hZ, pool_weight_set hi])
        fun ω lab hcov hlt => by
          have hnone : ∀ x ∈ B, lab x = none := fun x hx => by
            by_contra e; exact hdis x hx ((hcov.1 x).1 e)
          refine le_trans (le_of_eq ?_) (H ω (fun x => if x ∈ B then some ⟨n, hn⟩ else lab x)
            ⟨fun x => ?_, fun U hU => ?_⟩ fun x i e => ?_)
          · rw [mul_assoc, pool_weight_prod, pool_weight_prod, ← mul_prod_erase _ _ (mem_univ (⟨n, hn⟩ : Fin pa.k)),
              ← mul_prod_erase _ _ (mem_univ (⟨n, hn⟩ : Fin pa.k))]
            have n1 : ∀ x, lab x ≠ some ⟨n, hn⟩ := fun x e => lt_irrefl _ (hlt x _ e)
            have e1 : tTokblk lab ⟨n, hn⟩ = ∅ := by ext x; simp [tTokblk, n1]
            have e2 : tTokblk (fun x => if x ∈ B then some ⟨n, hn⟩ else lab x) ⟨n, hn⟩ = B := by
              ext x; by_cases e : x ∈ B <;> simp [tTokblk, e, n1]
            rw [e1, e2, show sc.pool_weight ω ∅ = 1 from if_pos rfl, one_mul]
            congr 2
            refine prod_congr rfl fun i hi' => ?_
            congr 1; ext x
            by_cases e : x ∈ B
            · simp [tTokblk, e, hnone x e, (ne_of_mem_erase hi').symm]
            · simp [tTokblk, e]
          · have : τ.biUnion id = B ∪ τ2.biUnion id := by
              rw [hB, ← union_biUnion, sdiff_union_of_subset ss.1]
            rw [this, mem_union, ← hcov.1 x]
            by_cases e : x ∈ B <;> simp [e]
          · by_cases e : U ∈ τ2
            · obtain ⟨i, hi'⟩ := hcov.2 U e
              exact ⟨i, fun x hx => by
                simp only [if_neg fun hb => hdis x hb (mem_biUnion.2 ⟨U, e, hx⟩)]; exact hi' x hx⟩
            · exact ⟨⟨n, hn⟩, fun x hx => if_pos (mem_biUnion.2 ⟨U, mem_sdiff.2 ⟨hU, e⟩, hx⟩)⟩
          · split_ifs at e
            · rw [← Option.some_inj.1 e]; exact Nat.lt_succ_self _
            · have := hlt x i e; omega
      refine le_trans ?_ I
      refine (sum_le_card_nsmul _ _ ((sc.PO pa).E fun ω => Z ω * ind (τ2 ⊆ sc.Cl st s ω) *
        sc.rho.E fun ρ => ind (sc.good ω ρ ∧ B ⊆ sc.W ω ρ)) fun j _ => ?_).trans (le_of_eq ?_)
      · rw [sc.PO_run (pool_idx s j)]
        refine Law.E_mono _ fun ω => ?_
        rw [← Law.E_mul]
        refine Law.E_mono _ fun ρ => ?_
        have F := pool_cell_set hi j ω (ρ, (ω.cell (pool_idx s j)).2)
        rw [hZ, F.good, F.W, F.pool, mul_assoc, mul_comm (ind _)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ind_mono fun H U hU => ?_)
          (ind_nonneg _)) (Z0 ω)
        obtain ⟨j', a, b⟩ := mem_biUnion.1 (H hU)
        have hj : j' ≠ j := by simpa using a
        rw [F.leak, Om.pool_eq, Om.set_cell_ne _ (by simpa using hj)] at b
        exact mem_biUnion.2 ⟨j', by simp, b⟩
      · rw [card_univ, card_PJ, nsmul_eq_mul, ← Law.E_mul]
        congr 1; funext ω; rw [pool_weight, if_neg hB0]; ring
    refine le_trans ?_ ((sum_le_sum step).trans ?_)
    · simp only [← Law.E_sum, ← mul_sum]
      refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (Z0 ω)
      rw [← sum_product']
      simp only [← ind_and']
      refine ind_le_sum_ind _ _ fun H => ?_
      obtain ⟨U, hU⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 (H hU)
      refine ⟨(τ \ sc.leak st ω (ω.pool s j), j), mem_product.2 ⟨mem_ssubsets.2 ⟨sdiff_subset,
        fun hs => (mem_sdiff.1 (hs hU)).2 hj⟩, mem_univ _⟩, ⟨(hi.leak_mem hj).1, fun x hx => ?_⟩, fun U' hU' => ?_⟩
      · obtain ⟨U', a, b⟩ := mem_biUnion.1 hx
        have : U' ∈ sc.leak st ω (ω.pool s j) := by
          simp only [mem_sdiff] at a; tauto
        exact (hi.leak_mem this).2.2.1 b
      · have := H (mem_sdiff.1 hU').1
        rw [pool_closure_split j, mem_union] at this
        exact this.resolve_left (mem_sdiff.1 hU').2
    · rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Law.E_nonneg _ M0)
      have := sum_pow_mul_eq_add_pow (n : ℝ) 1 τ
      simp only [one_pow, mul_one] at this
      push_cast
      rw [← this]
      exact sum_le_sum_of_subset_of_nonneg (fun a ha => mem_powerset.2 (mem_ssubsets.1 ha).1)
        fun _ _ _ => by positivity
end Scheme
end PlainSigFloors
