-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldPartitionWeights
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]

lemma r_mix {Ω β α : Type} [Fintype Ω] [Fintype α] (L : Law Ω) (F : ℕ → Ω → β) (N : ℕ)
    (hF : ∀ x ω ω', F (x + 1) ω' = F (x + 1) ω → F x ω' = F x ω) (B : ℕ → α → Ω → Prop)
    (hB : ∀ x a ω ω', F (x + 1) ω' = F (x + 1) ω → (B x a ω' ↔ B x a ω)) {d hh : ℝ}
    (hc : ∀ x a (ψ : Ω → ℝ), (∀ ω, 0 ≤ ψ ω) → (∀ ω ω', F x ω' = F x ω → ψ ω' = ψ ω) →
      (L.E fun ω => ψ ω * ind (B x a ω)) ≤ d * L.E ψ)
    (A : Ω → Finset α) (hA : ∀ ω ω', F 0 ω' = F 0 ω → A ω' = A ω)
    (cA : ∀ ω, ((A ω).card : ℝ) ≤ Real.exp hh) (a0 : Ω → α) (h0 : ∀ ω, a0 ω ∈ A ω) :
    ∑ x ∈ range N, (L.E fun ω => ind (B x (a0 ω) ω)) ≤ 2 * (d * N + hh) := by
  let Pn : ℕ → α → Ω → ℝ := fun n a ω =>
    ind (a ∈ A ω) * Real.exp ((∑ x ∈ range n, ind (B x a ω)) / 2)
  have P0 : ∀ n a ω, 0 ≤ Pn n a ω := fun n a ω => mul_nonneg (ind_nonneg _) (Real.exp_pos _).le
  have Ps : ∀ n a ω, Pn (n + 1) a ω = Pn n a ω * Real.exp (ind (B n a ω) / 2) := fun n a ω => by
    simp only [Pn, sum_range_succ, add_div, Real.exp_add, mul_assoc]
  have Pm : ∀ n a ω ω', F n ω' = F n ω → Pn n a ω' = Pn n a ω := by
    intro n a ω ω'
    induction n with
    | zero => intro e; simp [Pn, hA _ _ e]
    | succ n ih => intro e; rw [Ps, Ps, ih (hF _ _ _ e), hB _ _ _ _ e]
  have ex : ∀ p : Prop, Real.exp (ind p / 2) ≤ 1 + ind p := fun p => by
    by_cases hp : p
    · rw [ind_pos hp]
      have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have h2 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.exp_pos (1 / 2 : ℝ)
      nlinarith
    · simp [ind_neg hp]
  have PE : ∀ a n, L.E (Pn n a) ≤ Real.exp (d * n) * L.E fun ω => ind (a ∈ A ω) := by
    intro a n
    induction n with
    | zero => simp [Pn]
    | succ n ih =>
      have h1 : L.E (Pn (n + 1) a) ≤ L.E fun ω => Pn n a ω + Pn n a ω * ind (B n a ω) :=
        L.E_mono fun ω => by
          rw [Ps]; exact (mul_le_mul_of_nonneg_left (ex _) (P0 ..)).trans_eq (by ring)
      rw [Law.E_add] at h1
      have h2 := hc n a (Pn n a) (P0 n a) (Pm n a)
      have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp d) (L.E_nonneg (P0 n a))
      have h4 := mul_le_mul_of_nonneg_left ih (Real.exp_pos d).le
      push_cast
      rw [mul_add, mul_one, Real.exp_add]
      linarith
  have Y : (L.E fun ω => Real.exp ((∑ x ∈ range N, ind (B x (a0 ω) ω)) / 2))
      ≤ Real.exp (d * N + hh) := by
    calc _ ≤ L.E fun ω => ∑ a, Pn N a ω := L.E_mono fun ω => by
          have := single_le_sum (f := fun a => Pn N a ω) (fun a _ => P0 N a ω) (mem_univ (a0 ω))
          simpa only [Pn, ind_pos (h0 ω), one_mul] using this
      _ ≤ ∑ a, Real.exp (d * N) * L.E fun ω => ind (a ∈ A ω) := by
          rw [Law.E_sum]; exact sum_le_sum fun a _ => PE a N
      _ ≤ _ := by
          rw [← mul_sum, ← Law.E_sum, Real.exp_add]
          refine mul_le_mul_of_nonneg_left (L.E_le fun ω => le_trans (le_of_eq ?_) (cA ω))
            (Real.exp_pos _).le
          exact sum_ind_mem _
  have Z : (L.E fun ω => (∑ x ∈ range N, ind (B x (a0 ω) ω)) * (1 / 2) - (d * N + hh - 1))
      ≤ L.E fun ω => Real.exp ((∑ x ∈ range N, ind (B x (a0 ω) ω)) / 2) * Real.exp (-(d * N + hh)) :=
    L.E_mono fun ω => by
      rw [← Real.exp_add]; exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)
  rw [Law.E_sub, Law.E_mul', Law.E_mul', Law.E_const, Law.E_sum] at Z
  have W := mul_le_mul_of_nonneg_right Y (Real.exp_pos (-(d * N + hh))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at W
  linarith

namespace Scheme
variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} {st : State X (Om X Y M R0 R pa)} {s : Fin pa.S}

lemma r_Lis (hi : sc.Inv st s) {ω ω' : (Om X Y M R0 R pa)} {U : Finset X}
    (e : sc.GU st s 0 U ω' = sc.GU st s 0 U ω) (hA : sc.Adv (s + 1) ω' = sc.Adv (s + 1) ω) :
    sc.Lis st s ω' U = sc.Lis st s ω U := by
  simp only [GU, Prod.mk.injEq] at e
  obtain ⟨a1, a2, a3⟩ := r_Cl hi e.1 hA
  have a4 := (Om.tab_eq.1 e.2).2
  have : ∀ y, sc.Omg st s ω' U y = sc.Omg st s ω U y := fun y => by
    refine sum_congr rfl fun τ _ => ?_
    rw [a2]
    by_cases hτ : τ.erase U ⊆ sc.Cl st s ω
    · have := hi.view_eq τ a1 fun z hz => by
        obtain ⟨U', hU', hz⟩ := mem_biUnion.1 hz
        rcases mem_insert.1 hU' with rfl | hU'
        · exact a4 z (hi.mono ω _ _ (empty_subset _) hz)
        · by_cases e' : U' = U
          · exact a4 z (e' ▸ hz)
          · exact a3 U' (hτ (mem_erase.2 ⟨e', hU'⟩)) z hz
      simp only [Rs, this.1, this.2]
    · simp [hτ, ind]
  simp only [Lis, this]

variable (sc st s) in
def r_LisV (a : Fin pa.S → pa.PJ → Fam X) (U : Finset X) (g : Set (Om X Y M R0 R pa) × (X → Option Y)) : Finset X :=
  if h : ∃ ω, sc.GU st s 0 U ω = g ∧ sc.Adv (s + 1) ω = a then sc.Lis st s h.choose U else ∅

variable (sc st s) in
def r_cnd (x : ℕ) (a : Fin pa.S → pa.PJ → Fam X) (U : Finset X) (y : X) (ω : (Om X Y M R0 R pa)) : Prop :=
  ((sc.r_LisV st s a U (sc.GU st s 0 U ω)).card : ℝ) ≤ pa.LU U ∧
    y ∈ sc.r_LisV st s a U (sc.GU st s 0 U ω) ∧ y ∉ sc.hv st s x ω U

variable (sc st s) in
def r_bad (x : ℕ) (a : Fin pa.S → pa.PJ → Fam X) (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop :=
  ∃ U ∈ small pa.k (sc.Vr ω ρ), ∃ y ∈ sc.Vr ω ρ, sc.r_cnd st s x a U y ω

lemma r_bad_of (hi : sc.Inv st s) {x : ℕ} {ω : (Om X Y M R0 R pa)} {ρ : M × R} (h : sc.badHit st s x ω ρ) :
    sc.r_bad st s x (sc.Adv (s + 1) ω) ω ρ := by
  obtain ⟨U, hU, h1, y, hy, h2, h3⟩ := h
  have ex : ∃ ω', sc.GU st s 0 U ω' = sc.GU st s 0 U ω ∧ sc.Adv (s + 1) ω' = sc.Adv (s + 1) ω :=
    ⟨ω, rfl, rfl⟩
  have e : sc.r_LisV st s (sc.Adv (s + 1) ω) U (sc.GU st s 0 U ω) = sc.Lis st s ω U := by
    rw [r_LisV, dif_pos ex]; exact r_Lis hi ex.choose_spec.1 ex.choose_spec.2
  refine ⟨U, hU, y, hy, by rw [e]; exact h1, by rw [e]; exact h2, fun H => h3 ?_⟩
  exact mem_union_right _ (mem_biUnion.2 ⟨U, mem_powerset_self _, H⟩)

lemma r_cnd_congr {x : ℕ} {U : Finset X} {ω ω' : (Om X Y M R0 R pa)}
    (e : sc.GU st s x U ω' = sc.GU st s x U ω) (a y) :
    sc.r_cnd st s x a U y ω' ↔ sc.r_cnd st s x a U y ω := by
  have e0 : sc.GU st s 0 U ω' = sc.GU st s 0 U ω := by
    simp only [GU, Prod.mk.injEq] at e ⊢
    exact ⟨(PubN_eq e.1).2.2.2.2.2 0 (Nat.zero_le _), e.2⟩
  simp only [r_cnd, hv, e, e0]

lemma r_PubN_set (hi : sc.Inv st s) (ω : (Om X Y M R0 R pa)) (i : Fin pa.N) (c) :
    sc.PubN st s i (ω.set (.inr (s, .inr i)) c) = sc.PubN st s i ω := by
  have a1 := (hi.loc ω (ω.set (.inr (s, .inr i)) c) rfl rfl (r_early ω _ _)).1
  have a2 := (hi.loc' (ω := ω) (ω' := ω.set (.inr (s, .inr i)) c) rfl rfl (r_early ω _ _)).2.2.2.2.1
  refine (cls_eq _).2 ?_
  simp only [a1, a2, Prod.mk.injEq, true_and]
  constructor
  · funext j; rw [Om.pool_eq, Om.set_cell_ne _ (by simp)]; rfl
  · funext i'
    split_ifs with hlt
    · rw [Om.tail_eq, Om.set_cell_ne _ (by
        simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]; rintro rfl; omega)]; rfl
    · rfl

lemma r_bad_set (hi : sc.Inv st s) (ω : (Om X Y M R0 R pa)) (i : Fin pa.N) (c a ρ) :
    sc.r_bad st s i a (ω.set (.inr (s, .inr i)) c) ρ ↔ sc.r_bad st s i a ω ρ := by
  have a1 := (hi.loc ω (ω.set (.inr (s, .inr i)) c) rfl rfl (r_early ω _ _)).2.1
  obtain ⟨-, a2, -, -, a3, -⟩ := sc.world_congr (ω := ω) (ω' := ω.set (.inr (s, .inr i)) c) rfl rfl
  have : ∀ U, sc.GU st s i U (ω.set (.inr (s, .inr i)) c) = sc.GU st s i U ω := fun U => by
    simp only [GU, r_PubN_set hi, a1, a3]
  simp only [r_bad, a2, fun U => r_cnd_congr (this U)]

lemma r_bad_meas (hi : sc.Inv st s) {ω ω' : (Om X Y M R0 R pa)} (i : Fin pa.N) (a)
    (e : sc.PubN st s (i + 1) ω' = sc.PubN st s (i + 1) ω) :
    sc.r_bad st s i a ω' (ω'.tail s i).1 ↔ sc.r_bad st s i a ω (ω.tail s i).1 := by
  have e1 := congrFun (congrArg (fun z => z.2.2) ((cls_eq _).1 e)) i
  simp only [Nat.lt_succ_self, if_true, Option.some.injEq, That, TT, Prod.mk.injEq] at e1
  have hV := (Om.tab_eq.1 e1.1.2.2).1
  have ag := (Om.tab_eq.1 e1.2).2
  obtain ⟨p1, -, -, -, -, p2⟩ := PubN_eq e
  simp only [r_bad, hV]
  refine exists_congr fun U => and_congr_right fun hU => ?_
  have ag' : ∀ z ∈ st.Lam ω U, ω'.f z = ω.f z := fun z hz => ag z (mem_biUnion.2 ⟨U, hU, hz⟩)
  have : sc.GU st s i U ω' = sc.GU st s i U ω := by
    simp only [GU, p2 i (Nat.le_succ _)]
    rw [Om.tab_eq.2 ⟨hi.stop ω ω' U p1 ag', ag'⟩]
  simp only [r_cnd_congr this]

lemma r_pV (U : Finset X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.pV U ω := Law.E_nonneg _ fun _ => ind_nonneg _

lemma r_cond_U (h : sc.Hyp pa) (x : ℕ) (a) (ψ : (Om X Y M R0 R pa) → ℝ) (ψ0 : ∀ ω, 0 ≤ ψ ω)
    (hψ : ∀ ω ω', sc.PubN st s x ω' = sc.PubN st s x ω → ψ ω' = ψ ω) (U : Finset X) :
    ∑ y, ((sc.PO pa).E fun ω => ψ ω * ind (sc.r_cnd st s x a U y ω) * sc.pV (insert y U) ω)
      ≤ (sc.PO pa).E fun ω => pa.L * pa.eL * (ψ ω * sc.pV U ω) := by
  have hm := r_mpos h
  have eL := h.eL
  have ep : 0 < pa.epsU U := by unfold Par.epsU; split_ifs <;> positivity
  have pr : pa.LU U * pa.epsU U = pa.L * pa.eL := by
    unfold Par.epsU Par.LU; split_ifs
    · field_simp
    · rfl
  have e : ∀ y, ((sc.PO pa).E fun ω => ψ ω * ind (sc.r_cnd st s x a U y ω) * sc.pV (insert y U) ω)
      ≤ (sc.PO pa).E fun ω => ind (sc.r_cnd st s x a U y ω) * (pa.epsU U * (ψ ω * sc.pV U ω)) := by
    intro y
    rw [← (sc.PO pa).E_rat_eq (sc.GU st s x U) (fun ω => ψ ω * ind (sc.r_cnd st s x a U y ω))
      (sc.pV (insert y U)) (sc.pV U) (C := 1)
      (fun ω ω' e => by rw [hψ ω ω' (congrArg Prod.fst e), r_cnd_congr e]) (r_pV _) fun ω => by
        rw [one_mul]; exact Law.E_mono _ fun ρ => ind_mono fun H => (subset_insert _ _).trans H]
    refine Law.E_mono _ fun ω => ?_
    by_cases hc : sc.r_cnd st s x a U y ω
    · have := hc.2.2
      simp only [hv, mem_filter, mem_univ, true_and, not_le] at this
      have := mul_le_mul_of_nonneg_right this.le (mul_nonneg (ψ0 ω) (r_pV (sc := sc) U ω))
      rw [ind_pos hc]; linarith
    · simp [ind_neg hc]
  refine (sum_le_sum fun y _ => e y).trans ?_
  rw [← Law.E_sum]
  refine Law.E_mono _ fun ω => ?_
  rw [← sum_mul, ← pr, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ep.le (mul_nonneg (ψ0 ω) (r_pV _ _)))
  by_cases hc : ((sc.r_LisV st s a U (sc.GU st s 0 U ω)).card : ℝ) ≤ pa.LU U
  · refine le_trans (sum_le_sum fun y _ => ind_mono fun H => H.2.1) (le_trans (le_of_eq ?_) hc)
    exact sum_ind_mem _
  · rw [sum_eq_zero fun y _ => ind_neg fun H => hc H.1]; exact (r_LU h U).le

lemma r_cond (h : sc.Hyp pa) (x : ℕ) (a) (ψ : (Om X Y M R0 R pa) → ℝ) (ψ0 : ∀ ω, 0 ≤ ψ ω)
    (hψ : ∀ ω ω', sc.PubN st s x ω' = sc.PubN st s x ω → ψ ω' = ψ ω) :
    ((sc.PO pa).E fun ω => ψ ω * sc.rho.E fun ρ => ind (sc.r_bad st s x a ω ρ))
      ≤ pa.L * pa.eL * (pa.v + 1) ^ pa.k * (sc.PO pa).E ψ := by
  have := h.L
  have := h.eL
  calc _ ≤ ∑ U ∈ small pa.k (univ : Finset X), ∑ y, ((sc.PO pa).E fun ω =>
        ψ ω * ind (sc.r_cnd st s x a U y ω) * sc.pV (insert y U) ω) := by
        simp only [← Law.E_sum, mul_assoc, ← mul_sum]
        refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (ψ0 ω)
        simp only [pV, ← Law.E_mul, ← Law.E_sum]
        refine Law.E_mono _ fun ρ => r_exists_le _ (fun U => sum_nonneg fun _ _ =>
          mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun ⟨U, hU, y, hy, hc⟩ => ?_
        simp only [small, mem_filter, mem_powerset] at hU
        refine ⟨U, by simp [small, hU.2], le_trans (ind_pos trivial).ge (r_exists_le _
          (fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun _ => ⟨y, mem_univ _, ?_⟩)⟩
        rw [ind_pos hc, ind_pos (insert_subset hy hU.1), mul_one]
    _ ≤ _ := by
        refine (sum_le_sum fun U _ => r_cond_U h x a ψ ψ0 hψ U).trans ?_
        rw [← Law.E_sum, ← Law.E_mul]
        refine Law.E_mono _ fun ω => ?_
        rw [← mul_sum, ← mul_sum, mul_assoc (pa.L * pa.eL), mul_comm _ (ψ ω)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (ψ0 ω)) (by positivity)
        simp only [pV, ← Law.E_sum]
        refine Law.E_le _ fun ρ => ?_
        have c1 := (card_small (sc.Vr ω ρ) pa.k).trans
          (Nat.pow_le_pow_left (Nat.succ_le_succ (sc.Vr_card h ω ρ)) _)
        have c2 : ((small pa.k (univ : Finset X)).filter fun U => U ⊆ sc.Vr ω ρ)
            = small pa.k (sc.Vr ω ρ) := by
          ext U; simp [small, and_comm]
        have c3 : ∑ U ∈ small pa.k (univ : Finset X), ind (U ⊆ sc.Vr ω ρ)
            = (small pa.k (sc.Vr ω ρ)).card := by
          rw [← c2, ← sum_boole]
          exact sum_congr rfl fun U _ => by by_cases hh : U ⊆ sc.Vr ω ρ <;> simp [ind, hh]
        rw [c3]; exact_mod_cast c1

variable (sc s) in
def r_A (ω : (Om X Y M R0 R pa)) : Finset (Fin pa.S → pa.PJ → Fam X) :=
  Fintype.piFinset fun s' => Fintype.piFinset fun j =>
    small pa.k (if (s' : ℕ) < s + 1 then sc.Vr ω (ω.pool s' j).1 else ∅).powerset

lemma r_A_mem (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) : sc.Adv (s + 1) ω ∈ sc.r_A s ω := by
  simp only [r_A, Fintype.mem_piFinset, Adv, adv1, small, mem_filter, mem_powerset]
  intro s' j
  split_ifs
  · exact ⟨by simp [W], by simpa using h.hk⟩
  · refine ⟨fun U hU => ?_, (card_erase_le.trans card_image_le).trans (by simp)⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_of_mem_erase hU)
    exact mem_powerset.2 ((filter_subset _ _).trans inter_subset_left)
  all_goals simp

lemma r_A_card (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) :
    ((sc.r_A s ω).card : ℝ) ≤ Real.exp (pa.k * pa.S * pa.m * (pa.v + 1)) := by
  have c1 : (sc.r_A s ω).card ≤ (((2 ^ (pa.v + 1)) ^ pa.k) ^ pa.m) ^ pa.S := by
    simp only [r_A, Fintype.card_piFinset]
    refine (prod_le_pow_card _ _ (((2 ^ (pa.v + 1)) ^ pa.k) ^ pa.m) fun s' _ => ?_).trans (by simp)
    refine (prod_le_pow_card _ _ ((2 ^ (pa.v + 1)) ^ pa.k) fun j _ => ?_).trans
      (by rw [card_univ, card_PJ])
    refine (card_small _ _).trans (Nat.pow_le_pow_left ?_ _)
    have : (if (s' : ℕ) < s + 1 then sc.Vr ω (ω.pool s' j).1 else ∅).card ≤ pa.v := by
      split_ifs
      · exact sc.Vr_card h _ _
      · simp
    have a := Nat.pow_le_pow_right (n := 2) (by norm_num) this
    have b : 1 ≤ 2 ^ pa.v := Nat.one_le_two_pow
    rw [card_powerset, pow_succ]; omega
  have c2 : ((sc.r_A s ω).card : ℝ) ≤ 2 ^ ((pa.v + 1) * pa.k * pa.m * pa.S) := by
    rw [pow_mul, pow_mul, pow_mul]; exact_mod_cast c1
  refine c2.trans ((pow_le_pow_left₀ (by norm_num)
    (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]) _).trans_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

variable (sc st s) in
def r_B (x : ℕ) (a : Fin pa.S → pa.PJ → Fam X) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∃ hx : x < pa.N, sc.r_bad st s x a ω (ω.tail s ⟨x, hx⟩).1

lemma r_B_set (hi : sc.Inv st s) (ω : (Om X Y M R0 R pa)) (i : Fin pa.N) (c a) :
    sc.r_B st s i a (ω.set (.inr (s, .inr i)) c) ↔ sc.r_bad st s i a ω c.1 := by
  rw [← r_bad_set hi ω i c a]
  have e : (ω.set (.inr (s, .inr i)) c).tail s i = c := Om.set_cell ..
  exact ⟨fun ⟨_, H⟩ => by rw [Fin.eta, e] at H; exact H, fun H => ⟨i.2, by rw [Fin.eta, e]; exact H⟩⟩

lemma r_B_cond (h : sc.Hyp pa) (hi : sc.Inv st s) (x : ℕ) (a) (ψ : (Om X Y M R0 R pa) → ℝ) (ψ0 : ∀ ω, 0 ≤ ψ ω)
    (hψ : ∀ ω ω', sc.PubN st s x ω' = sc.PubN st s x ω → ψ ω' = ψ ω) :
    ((sc.PO pa).E fun ω => ψ ω * ind (sc.r_B st s x a ω))
      ≤ pa.L * pa.eL * (pa.v + 1) ^ pa.k * (sc.PO pa).E ψ := by
  have hL := h.L
  have eL := h.eL
  by_cases hx : x < pa.N
  · refine le_trans ?_ (r_cond h x a ψ ψ0 hψ)
    rw [sc.PO_run (.inr (s, .inr ⟨x, hx⟩))]
    refine Law.E_mono _ fun ω => ?_
    rw [← Law.E_mul]
    refine Law.E_mono _ fun ρ => ?_
    rw [hψ _ _ (r_PubN_set hi ω ⟨x, hx⟩ _)]
    exact mul_le_mul_of_nonneg_left (ind_mono (r_B_set hi ω ⟨x, hx⟩ _ a).1) (ψ0 ω)
  · refine le_trans (Law.E_le _ fun ω => ?_) (mul_nonneg (by positivity) (Law.E_nonneg _ ψ0))
    rw [ind_neg fun H => hx H.1, mul_zero]

lemma r_A_meas (hi : sc.Inv st s) (ω ω' : (Om X Y M R0 R pa)) (e : sc.PubN st s 0 ω' = sc.PubN st s 0 ω) :
    sc.r_A s ω' = sc.r_A s ω := by
  obtain ⟨p1, -, -, -, p2, -⟩ := PubN_eq e
  have : ∀ (s' : Fin pa.S) j, (if (s' : ℕ) < s + 1 then sc.Vr ω' (ω'.pool s' j).1 else ∅)
      = if (s' : ℕ) < s + 1 then sc.Vr ω (ω.pool s' j).1 else ∅ := by
    intro s' j
    split_ifs with hs
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with l | l
      · rw [hi.pubV ω ω' p1 s' l j]
      · rw [Fin.ext l, (p2 j).2]
    · rfl
  simp only [r_A, this]

lemma r_pick (h : sc.Hyp pa) : ∀ x' < pa.N,
    (sc.Ef pa fun ω ρ => ind (sc.badHit st s (sc.pick st s) ω ρ))
      ≤ sc.Ef pa fun ω ρ => ind (sc.badHit st s x' ω ρ) := by
  obtain ⟨x0, -, hx0⟩ := exists_min_image (range pa.N)
    (fun x => sc.Ef pa fun ω ρ => ind (sc.badHit st s x ω ρ)) ⟨0, mem_range.2 h.hN⟩
  exact Classical.epsilon_spec (p := fun x => ∀ x' < pa.N,
    (sc.Ef pa fun ω ρ => ind (sc.badHit st s x ω ρ)) ≤ sc.Ef pa fun ω ρ => ind (sc.badHit st s x' ω ρ))
    ⟨x0, fun x' hx' => hx0 x' (mem_range.2 hx')⟩

lemma r_tail (hi : sc.Inv st s) (i : Fin pa.N) :
    (sc.Ef pa fun ω ρ => ind (sc.badHit st s i ω ρ))
      ≤ (sc.PO pa).E fun ω => ind (sc.r_B st s i (sc.Adv (s + 1) ω) ω) := by
  refine le_trans ?_ (sc.PO_run (.inr (s, .inr i)) _).ge
  refine Law.E_mono _ fun ω => Law.E_mono _ fun ρ => ind_mono fun H => ?_
  have e : ∀ c, sc.Adv (s + 1) (ω.set (.inr (s, .inr i)) c) = sc.Adv (s + 1) ω := fun c => by
    funext s' j
    simp only [Adv, (sc.h0_congr (ω := ω) (ω' := ω.set (.inr (s, .inr i)) c) rfl rfl
      (r_h0 ω _ c)).2.2.2.2.1]
    rw [Om.pool_eq, Om.set_cell_ne _ (by simp)]; rfl
  rw [e]
  exact (r_B_set hi ω i _ _).2 (r_bad_of hi H)

lemma r_lBadHit (h : sc.Hyp pa) (hi : sc.Inv st s) :
    (sc.Ef pa fun ω ρ => ind (sc.badHit st s (sc.pick st s) ω ρ)) ≤ bHit pa := by
  have hN : (0 : ℝ) < pa.N := by exact_mod_cast h.hN
  have mix := r_mix (sc.PO pa) (sc.PubN st s) pa.N
    (fun x ω ω' e => (PubN_eq e).2.2.2.2.2 x (Nat.le_succ _)) (sc.r_B st s)
    (fun x a ω ω' e => exists_congr fun hx => r_bad_meas hi ⟨x, hx⟩ a e)
    (r_B_cond h hi) (sc.r_A s) (r_A_meas hi) (r_A_card h) (sc.Adv (s + 1)) (r_A_mem h)
  have low := (card_nsmul_le_sum (range pa.N) _
    (sc.Ef pa fun ω ρ => ind (sc.badHit st s (sc.pick st s) ω ρ)) fun x hx =>
      (r_pick h x (mem_range.1 hx)).trans (r_tail hi ⟨x, mem_range.1 hx⟩)).trans mix
  rw [card_range, nsmul_eq_mul] at low
  refine le_of_mul_le_mul_left (low.trans_eq ?_) hN
  rw [bHit]; field_simp

variable (sc) in
theorem bad_hit_bound (h : sc.Hyp pa) : sc.BadHitLe pa := fun s => r_lBadHit h (sc.inv h s s.2.le)
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.jump_sum_bound
#print axioms PlainSigFloors.Scheme.rare_list_bound
#print axioms PlainSigFloors.Scheme.bad_hit_bound
