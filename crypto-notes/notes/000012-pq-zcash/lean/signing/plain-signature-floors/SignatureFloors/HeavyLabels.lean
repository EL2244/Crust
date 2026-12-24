-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LeakCover
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} {st : State X (Om X Y M R0 R pa)} {s : Fin pa.S}

lemma cover_count_nonneg (y : X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.nY st s y ω := sum_nonneg fun _ _ => ind_nonneg _

lemma cover_step_single (h : sc.Hyp pa) (hi : sc.Inv st s) {τ : Fam X} (hτ : IsFam pa.k τ)
    {lab : X → Option (Fin pa.k)} (hcov : TTokCov τ lab) {y : X} (hy : lab y = none) (i : Fin pa.k)
    (C0 : Fam X) (h0 : Disjoint τ C0) (Z : (Om X Y M R0 R pa) → ℝ) (Z0 : ∀ ω, 0 ≤ Z ω)
    (hZ : ∀ ω j c, Z (ω.set (pool_idx s j) c) = Z ω) :
    ((sc.PO pa).E fun ω => Z ω * sc.pool_weight_prod ω (Function.update lab y (some i))
        * ind (sc.Cl st s ω = C0 ∧ pa.m ≤ 4 * ω.un s))
      ≤ 16 ^ pa.k * pa.c3 ^ (2 * pa.k) *
        (sc.PO pa).E fun ω => Z ω * (ind (sc.Cl st s ω = C0 ∪ τ) * sc.nY st s y ω) := by
  have c1 := c3_one pa
  have hm := h.hm
  have hk := h.hk
  let pt : Fin pa.k → Fam X := fun i => τ.filter fun U => ∀ x ∈ U, lab x = some i
  have hsub : ∀ i, tTokblk lab i ⊆ τ.biUnion id := fun i x hx =>
    (hcov.1 x).1 (by rw [(mem_filter.1 hx).2]; simp)
  have hp : ∀ i, IsPart (tTokblk lab i) (pt i) := fun i => by
    refine ⟨?_, fun e => hτ.1.ne (mem_filter.1 e).1,
      fun U a U' b => hτ.1.disj U (mem_filter.1 a).1 U' (mem_filter.1 b).1⟩
    ext x
    constructor
    · intro hx
      obtain ⟨U, a, b⟩ := mem_biUnion.1 hx
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2 x b⟩
    · intro hx
      obtain ⟨U, a, b⟩ := mem_biUnion.1 (hsub i hx)
      obtain ⟨i', hi'⟩ := hcov.2 U a
      have : i' = i := Option.some_inj.1 ((hi' x b).symm.trans (mem_filter.1 hx).2)
      exact mem_biUnion.2 ⟨U, mem_filter.2 ⟨a, this ▸ hi'⟩, b⟩
  have hc : ∀ i, (tTokblk lab i).card ≤ pa.k := fun i => (card_le_card (hsub i)).trans hτ.2
  have hd : ∀ i i', i ≠ i' → Disjoint (pt i) (pt i') := fun i i' hne => disjoint_left.2 fun U a b => by
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (show U ≠ ∅ from fun e => (hp i).ne (e ▸ a))
    exact hne (Option.some_inj.1 (((mem_filter.1 a).2 x hx).symm.trans ((mem_filter.1 b).2 x hx)))
  have hd0 : ∀ i, Disjoint (pt i) C0 := fun i => h0.mono_left (filter_subset _ _)
  have hall : pt i ∪ (univ.erase i).biUnion pt = τ := by
    rw [← biUnion_insert, insert_erase (mem_univ i)]
    ext U
    constructor
    · intro hU; obtain ⟨i, -, a⟩ := mem_biUnion.1 hU; exact (mem_filter.1 a).1
    · intro hU; obtain ⟨i, a⟩ := hcov.2 U hU; exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hU, a⟩⟩
  have hce : (univ.erase i).card + 1 = pa.k := by rw [card_erase_add_one (mem_univ i)]; simp
  have A := pool_leak_fill h hi pt (tTokblk lab) hp hc hd C0 hd0 (univ.erase i)
    (fun ω => Z ω * sc.pool_weight ω (insert y (tTokblk lab i))) (pa.m / 8 + 1)
    (fun ω => mul_nonneg (Z0 ω) (pool_weight_nonneg _ _)) (fun ω j c => by rw [hZ, pool_weight_set hi]) (by omega)
  have B := pool_leak_single hi Z Z0 hZ (pt i) (C0 ∪ (univ.erase i).biUnion pt) {y} (pa.m / 8) (by omega)
  have hP : ∏ i ∈ univ.erase i, 16 * pa.c3 ^ (tTokblk lab i).card
      ≤ 16 ^ (univ.erase i).card * pa.c3 ^ pa.k := by
    rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c1 ?_) (by positivity)
    rw [← card_biUnion fun a _ b _ hne => disjoint_left.2 fun x p q =>
      hne (Option.some_inj.1 ((mem_filter.1 p).2.symm.trans (mem_filter.1 q).2))]
    exact (card_le_card (biUnion_subset.2 fun a _ => hsub a)).trans hτ.2
  refine le_trans (Law.E_mono _ fun ω => ?_) (A.trans ?_)
  · rw [pool_weight_prod_update ω hy, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ind_mono fun H => ⟨H.1, by have := H.2; omega⟩)
      (mul_nonneg (mul_nonneg (Z0 ω) (pool_weight_nonneg _ _)) (prod_nonneg fun _ _ => pool_weight_nonneg _ _))
  have e : (16 : ℝ) ^ pa.k * pa.c3 ^ (2 * pa.k)
      = 16 ^ (univ.erase i).card * pa.c3 ^ pa.k * (pa.c3 ^ pa.k * 16) := by
    have : (16 : ℝ) ^ pa.k = 16 ^ (univ.erase i).card * 16 := by rw [← pow_succ, hce]
    rw [this]; ring
  rw [e, mul_assoc _ (_ * 16), mul_assoc _ 16]
  refine mul_le_mul hP ?_ (Law.E_nonneg _ fun ω =>
    mul_nonneg (mul_nonneg (Z0 ω) (pool_weight_nonneg _ _)) (ind_nonneg _)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.trans (mul_le_mul_of_nonneg_left
    (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (Z0 ω)) (by norm_num))) (by positivity))
  · rw [← Law.E_mul]
    refine Law.E_mono _ fun ω => ?_
    have f := (sc.family_cover_bound' h ω (hp i) (hc i) fun ρ => sc.good ω ρ ∧ {y} ⊆ sc.Vr ω ρ).trans
      (mul_le_mul_of_nonneg_right (c3_bound pa hk (hc i))
        (Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _))
    have f2 : (sc.rho.E fun ρ => ind (sc.good ω ρ ∧ insert y (tTokblk lab i) ⊆ sc.W ω ρ)) ≤ _ :=
      le_trans (Law.E_mono _ fun ρ => ind_mono fun H => ⟨⟨H.1, singleton_subset_iff.2
        (mem_inter.1 (H.2 (mem_insert_self _ _))).1⟩, (subset_insert _ _).trans H.2⟩) f
    rw [pool_weight, if_neg (insert_ne_empty _ _)]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left f2 (by positivity)) (Z0 ω)) (ind_nonneg _)) (le_of_eq ?_)
    ring
  · rw [nY, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← ind_and']
    refine ind_mono fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨?_, ⟨a4, a5, ?_, by omega⟩, singleton_subset_iff.1 a6⟩
    · rw [pool_closure_split j, a1, a2, union_left_comm, hall]
    · rw [a1, a2]
      exact disjoint_union_right.2 ⟨hd0 i, (disjoint_biUnion_right _ _ _).2 fun b hb =>
        hd i b (ne_of_mem_erase hb).symm⟩

lemma cover_step_fresh (h : sc.Hyp pa) (hi : sc.Inv st s) {τ : Fam X} (hτ : IsFam pa.k τ)
    {lab : X → Option (Fin pa.k)} (hcov : TTokCov τ lab) {y : X} (hy : lab y = none) (i : Fin pa.k)
    (Z : (Om X Y M R0 R pa) → ℝ) (Z0 : ∀ ω, 0 ≤ Z ω)
    (hZ : ∀ ω ω', sc.view st s τ ω' = sc.view st s τ ω → Z ω' = Z ω) :
    ((sc.PO pa).E fun ω => Z ω * ind (sc.Sur st s τ y ω) * sc.pool_weight_prod ω (Function.update lab y (some i)))
      ≤ 16 ^ pa.k * pa.c3 ^ (2 * pa.k) * (pa.θ * (pa.k ^ pa.k *
        (sc.PO pa).E fun ω => Z ω * ∑ l, ind (TTokCov τ l) * sc.pool_weight_prod ω l)) := by
  have c1 := c3_one pa
  have hZ' : ∀ ω j c, Z (ω.set (pool_idx s j) c) = Z ω := fun ω j c => hZ _ _ ((pool_cell_set hi j ω c).view τ)
  let Zc : Fam X → (Om X Y M R0 R pa) → ℝ := fun C0 ω => Z ω * ind (sc.py st s (sc.view st s (C0 ∪ τ) ω) y < pa.θ)
  have Zc0 : ∀ C0 ω, 0 ≤ Zc C0 ω := fun C0 ω => mul_nonneg (Z0 ω) (ind_nonneg _)
  let ψ : (Om X Y M R0 R pa) → ℝ := fun ω => Z ω * ind (τ ⊆ sc.Cl st s ω ∧ sc.py st s (sc.sig st s ω) y < pa.θ)
  calc _ ≤ ∑ C0 ∈ univ.filter (Disjoint τ ·), (sc.PO pa).E fun ω => Zc C0 ω *
        sc.pool_weight_prod ω (Function.update lab y (some i)) * ind (sc.Cl st s ω = C0 ∧ pa.m ≤ 4 * ω.un s) := by
        rw [← Law.E_sum]
        refine Law.E_mono _ fun ω => ?_
        have nn : ∀ C0 ∈ univ.filter (Disjoint τ ·), 0 ≤ Zc C0 ω *
            sc.pool_weight_prod ω (Function.update lab y (some i)) * ind (sc.Cl st s ω = C0 ∧ pa.m ≤ 4 * ω.un s) :=
          fun C0 _ => mul_nonneg (mul_nonneg (Zc0 _ _) (pool_weight_prod_nonneg _ _)) (ind_nonneg _)
        by_cases H : sc.Sur st s τ y ω
        · refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_filter.2 ⟨mem_univ _, H.2.1⟩))
          simp only [Zc, ind_pos H, ind_pos H.1, true_and, ind_pos H.2.2, mul_one]
        · rw [ind_neg H, mul_zero, zero_mul]; exact sum_nonneg nn
    _ ≤ 16 ^ pa.k * pa.c3 ^ (2 * pa.k) * (sc.PO pa).E fun ω => ψ ω * sc.nY st s y ω := by
        refine (sum_le_sum fun C0 hC => cover_step_single h hi hτ hcov hy i C0 (mem_filter.1 hC).2 _ (Zc0 C0)
          fun ω j c => by simp only [Zc, hZ', (pool_cell_set hi j ω c).view]).trans ?_
        rw [← mul_sum, ← Law.E_sum]
        refine mul_le_mul_of_nonneg_left (Law.E_mono _ fun ω => ?_) (by positivity)
        simp only [Zc, ψ, mul_assoc, ← mul_sum]
        simp only [← mul_assoc, ← ind_and', ← sum_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ind_sum_le_ind _ _ _ ?_ ?_)
          (Z0 ω)) (cover_count_nonneg y ω)
        · intro p hp q hq a b
          rw [← union_sdiff_cancel_right (mem_filter.1 hp).2.symm, ← a.2, b.2,
            union_sdiff_cancel_right (mem_filter.1 hq).2.symm]
        · intro p _ a
          rw [sig, a.2]; exact ⟨subset_union_right, a.1⟩
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Law.E_post _ (sc.sig st s) ψ _ ?_ (cover_count_nonneg y)]
        · have kk : (1 : ℝ) ≤ pa.k := by exact_mod_cast h.hk
          have M0 : ∀ ω, 0 ≤ Z ω * ∑ l, ind (TTokCov τ l) * sc.pool_weight_prod ω l := fun ω =>
            mul_nonneg (Z0 ω) (sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (pool_weight_prod_nonneg _ _))
          have C := pool_leak_cover hi _ M0 pa.k le_rfl τ Z hτ.1 (hτ.1.card_le.trans hτ.2) Z0 hZ'
            fun ω l hl _ => mul_le_mul_of_nonneg_left (le_trans (by rw [ind_pos hl, one_mul])
              (single_le_sum (f := fun l => ind (TTokCov τ l) * sc.pool_weight_prod ω l)
                (fun _ _ => mul_nonneg (ind_nonneg _) (pool_weight_prod_nonneg _ _)) (mem_univ l))) (Z0 ω)
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (C.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ kk (hτ.1.card_le.trans hτ.2)) (Law.E_nonneg _ M0))) h.θ.le)
          rw [← Law.E_mul]
          refine Law.E_mono _ fun ω => ?_
          by_cases H : τ ⊆ sc.Cl st s ω ∧ sc.py st s (sc.sig st s ω) y < pa.θ
          · simp only [ψ, ind_pos H, ind_pos H.1, mul_one]
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right H.2.le (Z0 ω)
          · simp only [ψ, ind_neg H, mul_zero, zero_mul]
            exact mul_nonneg h.θ.le (mul_nonneg (Z0 ω) (ind_nonneg _))
        · intro ω ω' e
          have e1 : sc.CC st s ω' = sc.CC st s ω := congrArg (·.1) e
          have e2 : sc.Cl st s ω' = sc.Cl st s ω := congrArg (·.2.1) e
          have e3 := (Om.tab_eq.1 (congrArg (·.2.2) e)).2
          simp only [ψ, e, e2]
          by_cases H : τ ⊆ sc.Cl st s ω
          · rw [hZ _ _ (hi.view_eq τ e1 fun x hx => e3 x (O_mono st ω H hx))]
          · simp only [H, false_and, ind_neg not_false, mul_zero]

lemma cover_label_count {k : ℕ} {τ : Fam X} (hτ : (τ.biUnion id).card ≤ k) :
    ∑ l : X → Option (Fin k), ind (TTokCov τ l) ≤ ((k : ℝ) + 1) ^ k := by
  set A := τ.biUnion id
  calc _ ≤ ∑ l : X → Option (Fin k), ind (l ∈ Fintype.piFinset fun x => if x ∈ A then univ else {none}) := by
        refine sum_le_sum fun l _ => ind_mono fun H => Fintype.mem_piFinset.2 fun x => ?_
        split_ifs with hx
        · exact mem_univ _
        · by_contra e; exact hx ((H.1 x).1 (by simpa using e))
    _ ≤ _ := by
        rw [sum_ind_mem, Fintype.card_piFinset]
        simp only [apply_ite card, card_singleton, card_univ, Fintype.card_option, Fintype.card_fin,
          prod_ite_mem_eq, prod_const]
        push_cast
        exact pow_le_pow_right₀ (by have : (0 : ℝ) ≤ k := by positivity
                                    linarith) hτ

lemma cover_weight_sum (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) {B : Finset X} (hB : B ≠ ∅) :
    ∑ y, sc.pool_weight ω (insert y B) ≤ pa.v * sc.pool_weight ω B := by
  simp only [pool_weight, if_neg hB, if_neg (insert_ne_empty _ _)]
  rw [← mul_sum, mul_left_comm, ← Law.E_sum, ← Law.E_mul _ (pa.v : ℝ)]
  refine mul_le_mul_of_nonneg_left (Law.E_mono _ fun ρ => ?_) (by positivity)
  simp only [insert_subset_iff, and_left_comm (a := sc.good ω ρ), ind_and' (_ ∈ _)]
  rw [← sum_mul, sum_ind_mem]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sc.W_card h ω ρ) (ind_nonneg _)

lemma seen_card_bound {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (r f) : ∀ l : List (M × R),
    (sc.Seen r f l).card ≤ v * l.length
  | [] => by simp [Seen]
  | ρ :: l => by
      have a := seen_card_bound hb r f l
      have b := sc.V_card hb r f ρ f
      have c := card_union_le (sc.Seen r f l) (sc.V r f ρ f)
      simp only [Seen, List.length_cons, mul_add]; omega

lemma heavy_set_bound {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (t u k : ℕ) {e : ℝ} (he : 0 < e) (b) :
    ∑ xs : Finset X, ind (xs.card = k ∧ ¬ sc.Light t u e b xs) ≤ ((v : ℝ) * (t + u)) ^ k / e := by
  set D := sc.EW fun r f => sc.rho.iid t [] fun l => ind ((sc.pk r f, l.map (sc.TTw r f)) = b) with hD
  let N : Finset X → ℝ := fun xs => sc.EW fun r f => sc.rho.iid t [] fun l =>
    ind ((sc.pk r f, l.map (sc.TTw r f)) = b) * sc.rho.iid u l fun l' => ind (xs ⊆ sc.Seen r f l')
  have i0 : ∀ n acc (G : List (M × R) → ℝ), (∀ l, 0 ≤ G l) → 0 ≤ sc.rho.iid n acc G := fun n acc G hG => by
    simpa using sc.rho.iid_mono (G := fun _ => 0) n acc hG
  have D0 : 0 ≤ D := Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => i0 _ _ _ fun _ => ind_nonneg _
  have N0 : ∀ xs, 0 ≤ N xs := fun xs => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => i0 _ _ _ fun _ =>
    mul_nonneg (ind_nonneg _) (i0 _ _ _ fun _ => ind_nonneg _)
  have tot : ∑ xs ∈ univ.filter (fun xs : Finset X => xs.card = k), N xs ≤ ((v : ℝ) * (t + u)) ^ k * D := by
    simp only [N, hD, EW, ← Law.E_sum, ← Law.E_mul, ← Law.iid_sum]
    refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
    rw [← Law.iid_mul]
    refine Law.iid_mono' _ _ _ fun l hl => ?_
    rw [← mul_sum, mul_comm, ← Law.iid_sum, ← sc.rho.iid_const (((v : ℝ) * (t + u)) ^ k) u (l ++ [])]
    refine mul_le_mul_of_nonneg_right (Law.iid_mono' _ _ _ fun l' hl' => ?_) (ind_nonneg _)
    have a := seen_card_bound hb r f (l' ++ (l ++ []))
    set A := sc.Seen r f (l' ++ (l ++ []))
    calc _ ≤ ∑ xs : Finset X, ind (xs ∈ powersetCard k A) :=
          (sum_le_sum fun xs hx => ind_mono fun H => mem_powersetCard.2 ⟨H, (mem_filter.1 hx).2⟩).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ind_nonneg _)
      _ ≤ _ := by
          rw [sum_ind_mem, card_powersetCard]
          have : A.card.choose k ≤ (v * (t + u)) ^ k := (Nat.choose_le_pow _ _).trans
            (Nat.pow_le_pow_left (by simpa [hl, hl', add_comm] using a) _)
          exact_mod_cast this
  rcases D0.eq_or_lt with z | z
  · refine (sum_eq_zero fun xs _ => ind_neg fun H => H.2 ?_).trans_le (by positivity)
    · have := (single_le_sum (fun xs _ => N0 xs) (mem_filter.2 ⟨mem_univ xs, H.1⟩)).trans tot
      show N xs ≤ e * D
      rw [← z] at this ⊢; simpa using this
  · rw [le_div_iff₀ he]
    refine le_of_mul_le_mul_right (le_trans ?_ tot) z
    rw [mul_assoc, sum_mul, sum_filter]
    refine sum_le_sum fun xs _ => ?_
    by_cases H : xs.card = k ∧ ¬ sc.Light t u e b xs
    · rw [ind_pos H, if_pos H.1, one_mul]; exact (lt_of_not_ge H.2).le
    · rw [ind_neg H, zero_mul]; split_ifs; exacts [N0 xs, le_rfl]
end Scheme
end PlainSigFloors
