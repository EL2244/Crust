-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.InvariantBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma leak_sum_ind_le {ι : Type} (s : Finset ι) (P : ι → Prop) (Q : Prop)
    (hu : ∀ p ∈ s, ∀ q ∈ s, P p → P q → p = q) (hQ : ∀ p ∈ s, P p → Q) :
    ∑ p ∈ s, ind (P p) ≤ ind Q := by
  by_cases h : ∃ p ∈ s, P p
  · obtain ⟨p, hp, hP⟩ := h
    rw [sum_eq_single_of_mem p hp fun q hq hne => ind_neg fun hq' => hne (hu q hq p hp hq' hP)]
    exact ind_mono (hQ p hp)
  · rw [sum_eq_zero fun p hp => ind_neg fun hP => h ⟨p, hp, hP⟩]; exact ind_nonneg _

lemma leak_exists_le {ι : Type} (s : Finset ι) (p : ι → Prop) {Q : Prop} (h : Q → ∃ i ∈ s, p i) :
    ind Q ≤ ∑ i ∈ s, ind (p i) := by
  by_cases hq : Q
  · rw [ind_pos hq]; obtain ⟨i, hi, hp⟩ := h hq
    rw [← ind_pos hp]; exact single_le_sum (f := fun i => ind (p i)) (fun _ _ => ind_nonneg _) hi
  · rw [ind_neg hq]; exact sum_nonneg fun _ _ => ind_nonneg _

namespace Scheme
variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} {st : State X (Om X Y M R0 R pa)} {s : Fin pa.S}

abbrev closure_slot (s : Fin pa.S) (j : pa.PJ) : pa.Idx := .inr (s, .inl j)

lemma leak_cl_split (j : pa.PJ) (ω : (Om X Y M R0 R pa)) :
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

lemma leak_empty {ω : (Om X Y M R0 R pa)} {c : Cell X M R pa.k} (h : c.2.1 = 0) : sc.leak st ω c = ∅ := by
  simp [leak, h, Fin.ext_iff]
lemma leak_of_one {ω : (Om X Y M R0 R pa)} {c : Cell X M R pa.k} (h : c.2.1 = 1) (hg : sc.good ω c.1) :
    sc.leak st ω c = st.pi ω (sc.W ω c.1) := by simp [leak, h, hg]
lemma leak_scatter {ω : (Om X Y M R0 R pa)} {c : Cell X M R pa.k} (h : c.2.1 = 2) (hg : sc.good ω c.1) :
    sc.leak st ω c = scat (sc.W ω c.1) c.2.2 := by simp [leak, h, hg, Fin.ext_iff]

lemma leak_unfilled_count (ω : (Om X Y M R0 R pa)) : (ω.un s : ℝ) = ∑ j, ind ((ω.cell (closure_slot s j)).2.1 = 0) := by
  simp only [Om.un, ind, card_filter]; push_cast
  exact sum_congr rfl fun j _ => by rw [Om.pool_eq]

structure L2Set (sc : Scheme X Y M R0 R SK PK S) (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S) (j : pa.PJ)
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
  ClA : (ω.cell (closure_slot s j)).2.1 = 0 → sc.ClA st s (· ≠ j) ω' = sc.Cl st s ω
  un : (ω.cell (closure_slot s j)).2.1 = 0 → c.2.1 ≠ 0 → ω'.un s + 1 = ω.un s

lemma leak_set (hi : sc.Inv st s) (j : pa.PJ) (ω : (Om X Y M R0 R pa)) (c : Cell X M R pa.k) :
    L2Set sc st s j ω (ω.set (closure_slot s j) c) c := by
  have he : ∀ a, pa.early s a → (ω.set (closure_slot s j) c).cell a = ω.cell a := fun a ha =>
    ω.set_cell_ne (by rintro rfl; simp [Par.early] at ha) c
  obtain ⟨a1, a2, a3, a4, -, -⟩ := hi.loc' (ω := ω) (ω' := ω.set (closure_slot s j) c) rfl rfl he
  obtain ⟨-, -, b3, b4, -, b6, -⟩ := sc.h0_congr (ω := ω) (ω' := ω.set (closure_slot s j) c) rfl rfl
    fun i => he _ trivial
  have hp : ∀ i, i ≠ j → (ω.set (closure_slot s j) c).pool s i = ω.pool s i := fun i hij =>
    ω.set_cell_ne (by simpa using hij) c
  have hj : (ω.set (closure_slot s j) c).pool s j = c := ω.set_cell _ c
  refine ⟨a1, a2, a3, a4, (hi.loc ω (ω.set (closure_slot s j) c) rfl rfl he).2.2, b3, b4, rfl, rfl, b6, hj, fun h0 => ?_,
    fun h0 hc => ?_⟩
  · rw [leak_cl_split j ω, leak_empty (c := ω.pool s j) h0, empty_union]
    exact biUnion_congr rfl fun i hi => by rw [a2, hp i (by simpa using hi)]
  · have : (univ.filter fun i => (ω.pool s i).2.1 = 0) =
        insert j (univ.filter fun i => ((ω.set (closure_slot s j) c).pool s i).2.1 = 0) := by
      ext i
      by_cases e : i = j
      · subst e; exact iff_of_true (mem_filter.2 ⟨mem_univ _, h0⟩) (mem_insert_self _ _)
      · simp [e, hp i e]
    rw [Om.un, Om.un, this, card_insert_of_notMem (by simpa [hj] using hc)]

lemma leak_single_slot (hi : sc.Inv st s) (Z : (Om X Y M R0 R pa) → ℝ) (Z0 : ∀ ω, 0 ≤ Z ω)
    (hZ : ∀ ω j c, Z (ω.set (closure_slot s j) c) = Z ω) (τ1 C1 : Fam X) (u : ℕ) (hu : pa.m ≤ 16 * u) :
    ((sc.PO pa).E fun ω => Z ω * (pa.m * sc.scp ω τ1) * ind (sc.Cl st s ω = C1 ∧ u + 1 ≤ ω.un s))
      ≤ 16 * (sc.PO pa).E fun ω => Z ω * ∑ j, ind (sc.leak st ω (ω.pool s j) = τ1 ∧
        sc.ClA st s (· ≠ j) ω = C1 ∧ u ≤ ω.un s) := by
  have hs : ∀ ω : (Om X Y M R0 R pa), 0 ≤ sc.scp ω τ1 := fun ω =>
    Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
  calc _ ≤ (sc.PO pa).E fun ω => 16 * ∑ j, ind ((ω.cell (closure_slot s j)).2.1 = 0) *
          (Z ω * sc.scp ω τ1 * ind (sc.Cl st s ω = C1 ∧ u + 1 ≤ ω.un s)) := by
        refine Law.E_mono _ fun ω => ?_
        rw [← sum_mul, ← leak_unfilled_count]
        by_cases h : sc.Cl st s ω = C1 ∧ u + 1 ≤ ω.un s
        · have : (pa.m : ℝ) ≤ 16 * ω.un s := by have := h.2; exact_mod_cast (by omega)
          rw [ind_pos h]
          nlinarith [mul_nonneg (Z0 ω) (hs ω)]
        · rw [ind_neg h]; simp
    _ ≤ _ := by
        simp only [Law.E_mul, mul_sum, Law.E_sum]
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine le_trans (le_trans ?_ (sc.PO_palm (closure_slot s j) 2 _).ge) (Law.E_mono _ fun ω =>
          mul_le_of_le_one_left (mul_nonneg (Z0 ω) (ind_nonneg _)) (ind_le_one _))
        refine Law.E_mono _ fun ω => ?_
        by_cases h0 : (ω.cell (closure_slot s j)).2.1 = 0
        swap
        · simp [ind_neg h0]
        refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
        simp only [hZ, Law.E_mul, scp, mul_assoc, ← Law.E_mul']
        refine mul_le_mul_of_nonneg_left (Law.E_mono _ fun ρ => Law.E_mono _ fun l => ?_) (Z0 ω)
        rw [← ind_and']
        refine ind_mono fun ⟨⟨g1, g2⟩, g3, g4⟩ => ?_
        have F := leak_set hi j ω (ρ, 2, l)
        have := F.un h0 (by simp [Fin.ext_iff])
        rw [F.leak, F.pool, F.ClA h0, leak_scatter rfl g1]
        exact ⟨g2, g3, by omega⟩

lemma leak_count (ω : (Om X Y M R0 R pa)) {τ C0 : Fam X} (hd : Disjoint τ C0) (u : ℕ) :
    ∑ τ2 ∈ τ.ssubsets, ∑ j, ind (sc.leak st ω (ω.pool s j) = τ \ τ2 ∧
        sc.ClA st s (· ≠ j) ω = C0 ∪ τ2 ∧ u ≤ ω.un s)
      ≤ τ.card * ind (sc.Cl st s ω = C0 ∪ τ ∧ u ≤ ω.un s) := by
  rw [← sum_product']
  calc _ ≤ ∑ p ∈ τ.ssubsets ×ˢ univ, ∑ U ∈ τ, ind ((sc.leak st ω (ω.pool s p.2) = τ \ p.1 ∧
        sc.ClA st s (· ≠ p.2) ω = C0 ∪ p.1 ∧ u ≤ ω.un s) ∧ U ∉ p.1) := by
        refine sum_le_sum fun p hp => leak_exists_le _ _ fun H => ?_
        obtain ⟨U, h1, h2⟩ := exists_of_ssubset (mem_ssubsets.1 (mem_product.1 hp).1)
        exact ⟨U, h1, H, h2⟩
    _ ≤ _ := by
        rw [sum_comm, ← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun U hU => leak_sum_ind_le _ _ _ ?_ ?_
        · rintro ⟨τ2, j⟩ hp ⟨τ3, j'⟩ hq ⟨⟨a1, a2, -⟩, a3⟩ ⟨⟨b1, b2, -⟩, b3⟩
          simp only at a1 a2 a3 b1 b2 b3
          have e : j = j' := by
            by_contra hne
            have : U ∈ sc.ClA st s (· ≠ j') ω := mem_biUnion.2 ⟨j, by simpa using hne, by
              rw [a1]; exact mem_sdiff.2 ⟨hU, a3⟩⟩
            rw [b2, mem_union] at this
            exact this.elim (disjoint_left.1 hd hU) b3
          subst e
          have s2 := (mem_ssubsets.1 (mem_product.1 hp).1).subset
          have s3 := (mem_ssubsets.1 (mem_product.1 hq).1).subset
          simp only at s2 s3
          rw [← Finset.sdiff_sdiff_eq_self s2, ← Finset.sdiff_sdiff_eq_self s3, ← a1, ← b1]
        · rintro ⟨τ2, j⟩ hp ⟨⟨a1, a2, a4⟩, -⟩
          have s2 := (mem_ssubsets.1 (mem_product.1 hp).1).subset
          simp only at a1 a2 s2
          refine ⟨?_, a4⟩
          rw [leak_cl_split j, a1, a2, union_left_comm, sdiff_union_of_subset s2]

lemma leak_step_bound (hi : sc.Inv st s) (hk : 1 ≤ pa.k) (C0 : Fam X) (τ : Fam X) :
    ∀ (Z : (Om X Y M R0 R pa) → ℝ) (u : ℕ), (∀ ω, 0 ≤ Z ω) → (∀ ω j c, Z (ω.set (closure_slot s j) c) = Z ω) →
    pa.m ≤ 16 * u → Disjoint τ C0 → τ.card ≤ pa.k →
    ((sc.PO pa).E fun ω => Z ω * sc.h2 τ ω * ind (sc.Cl st s ω = C0 ∧ u + τ.card ≤ ω.un s))
      ≤ (16 * pa.k) ^ τ.card *
        (sc.PO pa).E fun ω => Z ω * ind (sc.Cl st s ω = C0 ∪ τ ∧ u ≤ ω.un s) := by
  induction τ using Finset.strongInduction with
  | H τ ih =>
  intro Z u Z0 hZ hu hd hc
  by_cases he : τ = ∅
  · subst he; simp [h2, DD_empty]
  have hs : ∀ τ1 (ω : (Om X Y M R0 R pa)), 0 ≤ Z ω * (pa.m * sc.scp ω τ1) := fun τ1 ω => mul_nonneg (Z0 ω)
    (mul_nonneg (by positivity) (Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _))
  obtain ⟨n, hn⟩ : ∃ n, τ.card = n + 1 :=
    ⟨τ.card - 1, by have := card_pos.2 (nonempty_iff_ne_empty.2 he); omega⟩
  have hk' : (1 : ℝ) ≤ pa.k := by exact_mod_cast hk
  calc _ = ∑ τ2 ∈ τ.ssubsets, (sc.PO pa).E fun ω => Z ω * (pa.m * sc.scp ω (τ \ τ2)) * sc.h2 τ2 ω
          * ind (sc.Cl st s ω = C0 ∧ u + τ.card ≤ ω.un s) := by
        rw [← Law.E_sum]; congr 1; funext ω
        rw [h2, DD_ne _ he, mul_sum, sum_mul]
        exact sum_congr rfl fun τ2 _ => by rw [h2]; ring
    _ ≤ ∑ τ2 ∈ τ.ssubsets, (16 * pa.k) ^ n * (16 * (sc.PO pa).E fun ω => Z ω * ∑ j,
          ind (sc.leak st ω (ω.pool s j) = τ \ τ2 ∧
            sc.ClA st s (· ≠ j) ω = C0 ∪ τ2 ∧ u ≤ ω.un s)) := by
        refine sum_le_sum fun τ2 h2 => ?_
        have h2 := mem_ssubsets.1 h2
        have hlt := card_lt_card h2
        refine le_trans (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
          (ind_mono fun H => ⟨H.1, by have := H.2; omega⟩)
          (mul_nonneg (hs _ ω) (sc.h2_nonneg _ _)))
          ((ih τ2 h2 (fun ω => Z ω * (pa.m * sc.scp ω (τ \ τ2))) (u + 1) (hs _)
            (fun ω j c => by rw [hZ, (leak_set hi j ω c).scp]) (by omega)
            (hd.mono_left h2.subset) (by omega)).trans ?_)
        exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) (leak_single_slot hi Z Z0 hZ _ _ u hu)
          (Law.E_nonneg _ fun ω => mul_nonneg (hs _ ω) (ind_nonneg _)) (by positivity)
    _ ≤ _ := by
        rw [← mul_sum, ← mul_sum, ← Law.E_sum, hn, pow_succ, mul_assoc, mul_assoc, ← Law.E_mul _ pa.k]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Law.E_mono _ fun ω => ?_)
          (by norm_num)) (by positivity)
        rw [← mul_sum, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((leak_count ω hd u).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (ind_nonneg _))) (Z0 ω)

/-- Palm bound for sums over full slots. -/
lemma leak_palm_le (Φ : pa.PJ → (Om X Y M R0 R pa) → ℝ) (F : (Om X Y M R0 R pa) → M × R → ℝ) (F0 : ∀ ω ρ, 0 ≤ F ω ρ)
    (h1 : ∀ j ω, (ω.pool s j).2.1 ≠ 1 → Φ j ω = 0)
    (h : ∀ j (ω : (Om X Y M R0 R pa)) ρ l, (ω.cell (closure_slot s j)).2.1 = 0 → Φ j (ω.set (closure_slot s j) (ρ, 1, l)) ≤ F ω ρ) :
    ((sc.PO pa).E fun ω => ∑ j, Φ j ω) ≤ pa.m * sc.Ef pa F := by
  rw [Law.E_sum, ← card_PJ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun j _ => ?_
  have : Φ j = fun ω => ind ((ω.cell (closure_slot s j)).2.1 = 1) * Φ j ω := by
    funext ω
    by_cases e : (ω.cell (closure_slot s j)).2.1 = 1
    · rw [ind_pos e, one_mul]
    · rw [h1 j ω e, mul_zero]
  rw [this, PO_palm]
  refine Law.E_mono _ fun ω => ?_
  by_cases h0 : (ω.cell (closure_slot s j)).2.1 = 0
  · rw [ind_pos h0, one_mul]
    exact Law.E_mono _ fun ρ => Law.E_le _ fun l => h j ω ρ l h0
  · rw [ind_neg h0, zero_mul]; exact Law.E_nonneg _ (F0 ω)

/-- What ok at the filled slot says about the pool without it. -/
lemma leak_ok (hi : sc.Inv st s) {j : pa.PJ} {ω : (Om X Y M R0 R pa)} {ρ l} (h0 : (ω.cell (closure_slot s j)).2.1 = 0)
    (hok : sc.ok st s j (ω.set (closure_slot s j) (ρ, 1, l))) :
    sc.good ω ρ ∧ sc.sig st s (ω.set (closure_slot s j) (ρ, 1, l)) =
        sc.view st s (sc.Cl st s ω ∪ st.pi ω (sc.W ω ρ)) ω ∧
      ∀ b, b = sc.view st s (sc.Cl st s ω ∪ st.pi ω (sc.W ω ρ)) ω →
        sc.Gp st s (st.pi ω (sc.W ω ρ)) ω = ((b.1, b.2.1 \ st.pi ω (sc.W ω ρ), b.2.2), True) := by
  have F := leak_set hi j ω (ρ, 1, l)
  obtain ⟨⟨-, a2⟩, a3, a4⟩ := hok
  rw [F.good, F.pool] at a2
  rw [F.pi, F.W, F.pool, F.ClA h0] at a3
  rw [F.un h0 (by simp [Fin.ext_iff])] at a4
  refine ⟨a2, ?_, ?_⟩
  · rw [sig, F.view, leak_cl_split j, F.leak, F.pool, F.ClA h0, leak_of_one rfl a2, union_comm]
  · rintro b rfl
    simp only [Gp, view, a4]
    rw [union_sdiff_cancel_right a3.symm]

lemma leak_ok_subset {j : pa.PJ} {ω : (Om X Y M R0 R pa)} (hok : sc.ok st s j ω) :
    st.pi ω (sc.W ω (ω.pool s j).1) ⊆ sc.Cl st s ω := by
  rw [leak_cl_split j, leak_of_one hok.1.1 hok.1.2]; exact subset_union_left

lemma closure_palm_type (ty : Fin 3) (Φ : pa.PJ → (Om X Y M R0 R pa) → ℝ) (F : (Om X Y M R0 R pa) → M × R → (X → Option (Fin pa.k)) → ℝ)
    (F0 : ∀ ω ρ l, 0 ≤ F ω ρ l) (h1 : ∀ j ω, (ω.pool s j).2.1 ≠ ty → Φ j ω = 0)
    (h : ∀ j (ω : (Om X Y M R0 R pa)) ρ l, (ω.cell (closure_slot s j)).2.1 = 0 → Φ j (ω.set (closure_slot s j) (ρ, ty, l)) ≤ F ω ρ l) :
    ((sc.PO pa).E fun ω => ∑ j, Φ j ω)
      ≤ pa.m * sc.Ef pa fun ω ρ => (labs X pa.k pa.v).E (F ω ρ) := by
  rw [Law.E_sum, ← card_PJ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun j _ => ?_
  have : Φ j = fun ω => ind ((ω.cell (closure_slot s j)).2.1 = ty) * Φ j ω := by
    funext ω
    by_cases e : (ω.cell (closure_slot s j)).2.1 = ty
    · rw [ind_pos e, one_mul]
    · rw [h1 j ω e, mul_zero]
  rw [this, PO_palm]
  refine Law.E_mono _ fun ω => ?_
  by_cases h0 : (ω.cell (closure_slot s j)).2.1 = 0
  · rw [ind_pos h0, one_mul]
    exact Law.E_mono _ fun ρ => Law.E_mono _ fun l => h j ω ρ l h0
  · rw [ind_neg h0, zero_mul]; exact Law.E_nonneg _ fun ρ => Law.E_nonneg _ (F0 ω ρ)

lemma closure_ok2_fill (hi : sc.Inv st s) {j : pa.PJ} {ω : (Om X Y M R0 R pa)} {c} (h0 : (ω.cell (closure_slot s j)).2.1 = 0)
    (hok : sc.okTypical st s j (ω.set (closure_slot s j) c)) :
    sc.good ω c.1 ∧ sc.sig st s (ω.set (closure_slot s j) c) =
        sc.view st s (sc.Cl st s ω ∪ sc.leak st ω c) ω ∧
      ∀ b, b = sc.view st s (sc.Cl st s ω ∪ sc.leak st ω c) ω →
        sc.Gp st s (sc.leak st ω c) ω = ((b.1, b.2.1 \ sc.leak st ω c, b.2.2), True) := by
  have F := leak_set hi j ω c
  obtain ⟨a1, a2, a3, a4⟩ := hok
  rw [F.pool] at a1
  rw [F.good, F.pool] at a2
  rw [F.leak, F.pool, F.ClA h0] at a3
  rw [F.un h0 a1] at a4
  refine ⟨a2, ?_, ?_⟩
  · rw [sig, F.view, leak_cl_split j, F.leak, F.pool, F.ClA h0, union_comm]
  · rintro b rfl
    simp only [Gp, view, a4]
    rw [union_sdiff_cancel_right a3.symm]

lemma closure_leak_sub (j : pa.PJ) (ω : (Om X Y M R0 R pa)) : sc.leak st ω (ω.pool s j) ⊆ sc.Cl st s ω := by
  rw [leak_cl_split j]; exact subset_union_left

lemma closure_ok_to_ok2 {j : pa.PJ} {ω : (Om X Y M R0 R pa)} (hok : sc.ok st s j ω) : sc.okTypical st s j ω :=
  ⟨by rw [hok.1.1]; simp [Fin.ext_iff], hok.1.2, by rw [leak_of_one hok.1.1 hok.1.2]; exact hok.2.1, hok.2.2⟩

variable (sc)
theorem palm_bound (h : sc.Hyp pa) (tok : Finset ℕ) : sc.PalmLe pa tok := by
  intro s ty b τ y
  have hi := sc.inv h tok s s.2.le
  set st := sc.St pa tok s
  have hc2 : 0 ≤ pa.c2 := by unfold Par.c2; positivity
  have hR : 0 ≤ sc.Rp st s τ y ((b.1, b.2.1 \ τ, b.2.2), True) :=
    Law.rat_nonneg _ _ _ (sc.h1_nonneg τ y) (sc.h2_nonneg τ)
  by_cases hw : ∃ ω j, sc.sig st s ω = b ∧ sc.leak st ω (ω.pool s j) = τ
  swap
  · refine Law.rat_le _ _ _ (mul_nonneg hc2 hR) (fun _ => zero_le_one) fun ω hb => ?_
    rw [sum_eq_zero fun j _ => ind_neg fun H => hw ⟨ω, j, hb, H.2.2.1⟩, mul_one]
    exact mul_nonneg hc2 hR
  obtain ⟨ω0, j0, w1, w3⟩ := hw
  have hp : IsFam pa.k τ := w3 ▸ (hi.leak_fam _ _).1
  have hc : τ.card ≤ pa.k := hp.1.card_le.trans hp.2
  have hsub : τ ⊆ b.2.1 := by rw [← w1, ← w3]; exact closure_leak_sub _ _
  refine div_le_of_le_mul₀ (Law.E_nonneg _ fun ω => mul_nonneg zero_le_one (ind_nonneg _))
    (mul_nonneg hc2 hR) ?_
  set val : View X Y M R0 R pa × Prop := ((b.1, b.2.1 \ τ, b.2.2), True)
  calc _ ≤ pa.m * sc.Ef pa fun ω ρ => (labs X pa.k pa.v).E fun _ =>
          ind (sc.good ω ρ ∧ τ.biUnion id ⊆ sc.W ω ρ ∧ y ∈ sc.Vr ω ρ)
          * ind (sc.Gp st s τ ω = val) := by
        simp only [sum_mul, ← ind_and']
        refine closure_palm_type (s := s) ty _ _ (fun _ _ _ => ind_nonneg _)
          (fun j ω e => ind_neg fun H => e H.1.2.1) fun j ω ρ l h0 => ind_mono ?_
        rintro ⟨⟨a1, -, a2, a3⟩, a4⟩
        have F := leak_set hi j ω (ρ, ty, l)
        obtain ⟨b1, b2, b3⟩ := closure_ok2_fill hi h0 a1
        rw [F.leak, F.pool] at a2
        rw [F.Vr, F.pool] at a3
        have b4 := b3 b (a4.symm.trans b2)
        rw [a2] at b4
        exact ⟨⟨b1, a2 ▸ (hi.leak_fam ω (ρ, ty, l)).2, a3⟩, b4⟩
    _ = (sc.PO pa).E fun ω => sc.h1 τ y ω * ind (sc.Gp st s τ ω = val) := by
        simp only [Ef, Scheme.h1, Law.E_const, Law.E_mul', mul_assoc, Law.E_mul]
    _ = sc.Rp st s τ y val * (sc.PO pa).E fun ω => sc.h2 τ ω * ind (sc.Gp st s τ ω = val) :=
        (Law.rat_mul_eq _ _ _ (sc.h1_nonneg τ y) fun ω => sc.h1_le h ω hp y).symm
    _ ≤ _ := by
        rw [mul_comm pa.c2, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hR
        have hm := h.hm
        have hk' : (1 : ℝ) ≤ pa.k := by exact_mod_cast h.hk
        have P := leak_step_bound hi h.hk (b.2.1 \ τ) τ
          (fun ω => ind (sc.CC st s ω = b.1 ∧ ω.tab (st.O ω b.2.1) = b.2.2)) ((pa.m + 15) / 16)
          (fun _ => ind_nonneg _) (fun ω j c => by
            have F := leak_set hi j ω c
            rw [F.CC, F.tab, F.O]) (by omega) disjoint_sdiff hc
        rw [sdiff_union_of_subset hsub] at P
        refine le_trans (Law.E_mono _ fun ω => ?_) (P.trans (mul_le_mul
          (pow_le_pow_right₀ (by linarith) hc) (Law.E_mono _ fun ω => ?_)
          (Law.E_nonneg _ fun ω => mul_nonneg (ind_nonneg _) (ind_nonneg _)) hc2))
        · rw [mul_comm (ind _), mul_assoc, ← ind_and']
          refine mul_le_mul_of_nonneg_left (ind_mono fun H => ?_) (sc.h2_nonneg _ _)
          simp only [Gp, val, Prod.mk.injEq, eq_iff_iff, iff_true] at H
          obtain ⟨⟨H1, H2, H3⟩, H4⟩ := H
          rw [H2, sdiff_union_of_subset hsub] at H3
          exact ⟨⟨H1, H3⟩, H2, by omega⟩
        · rw [one_mul, ← ind_and']
          refine ind_mono fun ⟨⟨H1, H2⟩, H3, _⟩ => ?_
          rw [sig, view, H3, H1, H2]
end Scheme
end PlainSigFloors
