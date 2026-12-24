import RedrawFloors.MarkedRuns
/-! The main argument, for marked runs. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace MS
open Scheme
variable (sc : MS X Y M R0 R SK PK S)
structure Bounds (Q0 qS v : ℕ) : Prop where
  base : ∃ v0, sc.toScheme.Bounds Q0 qS v0
  pay : ∀ r0 f ρ, (sc.V r0 f ρ f \ sc.D r0 f []).card ≤ v
lemma rank_le {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {r0 : R0} {f : X → Y} {l : List (M × R)}
    {x : X} (h : x ∈ sc.Lst r0 f l) : sc.rank r0 f l x ≤ Q0 + qS * l.length :=
  sc.toScheme.rank_le hb.base.choose_spec h
lemma free {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {r0 : R0} {f : X → Y} (l : List (M × R))
    {x : X} (h : x ∈ sc.D r0 f []) {a0 : ℝ} (ha : 0 < a0) (hQ : (Q0 : ℝ) ≤ a0) (j : ℕ) :
    lnp (sc.rank r0 f l x / (a0 * 2 ^ j)) = 0 := by
  have h1 : x ∈ sc.Lst r0 f [] := by simpa [D, Seen] using h
  have h2 := sc.rank_app r0 f [] l h1
  have h3 := sc.rank_le hb h1
  simp only [List.append_nil, List.length_nil, mul_zero, add_zero] at h2 h3
  have h4 : (sc.rank r0 f l x : ℝ) ≤ Q0 := by rw [h2]; exact_mod_cast h3
  have h5 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  exact max_eq_right (Real.log_nonpos (by positivity) (div_le_one_of_le₀ (by nlinarith) (by positivity)))
lemma pay_sum {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {r0 f ρ} {T : Finset X} (hT : T ⊆ sc.V r0 f ρ f)
    {φ : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ x ∈ T, φ x ≤ c) (h2 : ∀ x ∈ sc.D r0 f [], φ x = 0) :
    ∑ x ∈ T, φ x ≤ v * c := by
  rw [← sum_subset (sdiff_subset (t := sc.D r0 f [])) fun x a b => h2 x (by simpa [a] using b)]
  refine (sum_le_card_nsmul _ _ c fun x hx => h1 x (mem_sdiff.1 hx).1).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (card_le_card (sdiff_subset_sdiff hT (Subset.refl _))).trans (hb.pay r0 f ρ)) hc
def beta (r0 : R0) (f : X → Y) (l : List (M × R)) (T : Finset X) : ℝ :=
  sc.EFresh r0 f l fun ρ g => ind (sc.Acc r0 f ρ g ∧ sc.V r0 f ρ g ∩ sc.U r0 f l ⊆ T)

def Ev (ε : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) : Prop :=
  ∃ l', l' <:+ l ∧ l'.length < l.length ∧ ε ≤ sc.beta r0 f l' (sc.Seen r0 f l)
def prEv (ε : ℝ) (N : ℕ) : ℝ := sc.EW fun r0 f => sc.rho.iid N [] fun l => ind (sc.Ev ε r0 f l)

def betaR (r0 : R0) (f : X → Y) (l : List (M × R)) (Sig : Finset ℕ) : ℝ :=
  sc.beta r0 f l ((sc.U r0 f l).filter fun x => sc.rank r0 f l x ∈ Sig)

/-- `Sig_B` for the block of the `n` newest runs. -/
def SigB (r0 : R0) (f : X → Y) : ℕ → List (M × R) → Finset ℕ
  | n + 1, ρ :: l =>
      (if sc.Acc r0 f ρ f then (sc.V r0 f ρ f ∩ sc.U r0 f l).image (sc.rank r0 f l) else ∅)
        ∪ SigB r0 f n l
  | _, _ => ∅

/-- The product in `Y_B`; `e = 0` is allowed (in Lean `c / 0 = 0`). -/
def prodB (c c' : List (M × R) → (X → Y) → ℝ) (e : ℝ) (r0 : R0) (f : X → Y) (Sig : Finset ℕ) :
    ℕ → List (M × R) → ℝ
  | n + 1, ρ :: l =>
      (if sc.Acc r0 f ρ f then c l f / max (sc.betaR r0 f l Sig) e else c' l f)
        * prodB c c' e r0 f Sig n l
  | _, _ => 1

/-- `E[Y_B | H_t] ≤ 1`, tested against every `Z ≥ 0` that is a function of `H_t = l0`. -/
def CondMeanLeOne : Prop :=
  ∀ (P : Finset ℕ → ℝ) (supp : Finset (Finset ℕ)) (c c' : List (M × R) → (X → Y) → ℝ) (e : ℝ)
    (r0 : R0) (l0 : List (M × R)) (n : ℕ) (Z : (X → Y) → ℝ),
    (∀ s, 0 ≤ P s) → (∀ s ∉ supp, P s = 0) → ∑ s ∈ supp, P s ≤ 1 → 0 ≤ e →
    (∀ l, sc.OfHist r0 l (c l)) → (∀ l, sc.OfHist r0 l (c' l)) →
    (∀ l f, 0 ≤ c l f) → (∀ l f, 0 ≤ c' l f) →
    (∀ l f, c l f + c' l f * (sc.EFresh r0 f l fun ρ g => ind (¬ sc.Acc r0 f ρ g)) ≤ 1) →
    sc.OfHist r0 l0 Z → (∀ f, 0 ≤ Z f) →
    ((Law.pi sc.μ).E fun f => Z f * sc.rho.iid n l0 fun l =>
        P (sc.SigB r0 f n l) * sc.prodB c c' e r0 f (sc.SigB r0 f n l) n l) ≤ (Law.pi sc.μ).E Z

def C (a : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) : ℝ :=
  ∑ x ∈ sc.V r0 f ρ f ∩ sc.U r0 f l, lnp (sc.rank r0 f l x / a)

def alphaW (r0 : R0) (f : X → Y) : ℝ := sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f)
/-- Pr[alpha_w ≥ eta]. -/
def prGood (η : ℝ) : ℝ := sc.EW fun r0 f => ind (η ≤ sc.alphaW r0 f)

lemma beta_mono (r0 : R0) (f : X → Y) (l : List (M × R)) {T T' : Finset X}
    (h : T ∩ sc.U r0 f l ⊆ T') : sc.beta r0 f l T ≤ sc.beta r0 f l T' :=
  Law.E_mono _ fun _ => Law.E_mono _ fun _ => ind_mono fun H =>
    ⟨H.1, fun _ hx => h (mem_inter.2 ⟨H.2 hx, (mem_inter.1 hx).2⟩)⟩
section mart
variable (c c' : List (M × R) → (X → Y) → ℝ) (e : ℝ) (r0 : R0)

def Xs (Sig : Finset ℕ) (l : List (M × R)) (f : X → Y) (ρ : M × R) (g : X → Y) : ℝ :=
  c l f / max (sc.betaR r0 f l Sig) e *
      ind (sc.Acc r0 f ρ g ∧ sc.V r0 f ρ g ∩ sc.U r0 f l ⊆
        (sc.U r0 f l).filter fun x => sc.rank r0 f l x ∈ Sig)
    + c' l f * ind (¬ sc.Acc r0 f ρ g)

def prodX (Sig : Finset ℕ) : ℕ → List (M × R) → (X → Y) → ℝ
  | n + 1, ρ :: l, f => sc.Xs c c' e r0 Sig l f ρ f * prodX Sig n l f
  | _, _, _ => 1

variable {c c' e r0}
variable (he : 0 ≤ e) (hc : ∀ l, sc.OfHist r0 l (c l)) (hc' : ∀ l, sc.OfHist r0 l (c' l))
  (c0 : ∀ l f, 0 ≤ c l f) (c0' : ∀ l f, 0 ≤ c' l f)
  (h1 : ∀ l f, c l f + c' l f * (sc.EFresh r0 f l fun ρ g => ind (¬ sc.Acc r0 f ρ g)) ≤ 1)

include hc hc' in
lemma Xs_hist (Sig : Finset ℕ) (l : List (M × R)) : sc.OfHist r0 l (sc.Xs c c' e r0 Sig l) :=
  fun f g H => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := sc.all_hist r0 l H
    funext ρ u
    simp only [Xs, betaR, beta, a1, a2, a3, a4, a5, hc l f g H, hc' l f g H]

include he c0 c0' in
lemma Xs_nonneg (Sig : Finset ℕ) (l : List (M × R)) (f ρ g) : 0 ≤ sc.Xs c c' e r0 Sig l f ρ g :=
  add_nonneg (mul_nonneg (div_nonneg (c0 l f) (le_max_of_le_right he)) (ind_nonneg _))
    (mul_nonneg (c0' l f) (ind_nonneg _))

include he c0 c0' in
lemma prodX_nonneg (Sig : Finset ℕ) : ∀ n l f, 0 ≤ sc.prodX c c' e r0 Sig n l f
  | 0, _, _ => by simp [prodX]
  | _ + 1, [], _ => by simp [prodX]
  | n + 1, _ :: l, f => mul_nonneg (sc.Xs_nonneg he c0 c0' ..) (prodX_nonneg Sig n l f)

include hc hc' in
lemma prodX_hist (Sig : Finset ℕ) : ∀ n l, sc.OfHist r0 l (sc.prodX c c' e r0 Sig n l)
  | 0, _ => fun _ _ _ => by simp [prodX]
  | _ + 1, [] => fun _ _ _ => by simp [prodX]
  | n + 1, ρ :: l => fun f g H => by
      have a1 := (prodX_hist Sig n l).append sc.toScheme [ρ] f g H
      have a2 := (sc.Xs_hist (e := e) hc hc' Sig l).append sc.toScheme [ρ] f g H
      have a3 := sc.head_hist r0 ρ l f g H
      obtain ⟨-, -, a4, a5, -⟩ := sc.all_hist r0 _ H
      simp only [Prod.mk.injEq, a4, a5] at a3
      simp only [prodX, a1, a2]
      simp only [Xs, a3.2.1, a3.2.2]

include he c0 h1 in
lemma Xs_fresh (Sig : Finset ℕ) (l : List (M × R)) (f : X → Y) :
    sc.EFresh r0 f l (sc.Xs c c' e r0 Sig l f) ≤ 1 := by
  have : sc.EFresh r0 f l (sc.Xs c c' e r0 Sig l f) =
      c l f / max (sc.betaR r0 f l Sig) e * sc.betaR r0 f l Sig
        + c' l f * sc.EFresh r0 f l fun ρ g => ind (¬ sc.Acc r0 f ρ g) := by
    simp only [EFresh, Xs, Law.E_add, Law.E_mul]; rfl
  rw [this]
  refine le_trans (add_le_add_left ?_ _) (h1 l f)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_of_le_one_right (c0 l f)
    (div_le_one_of_le₀ (le_max_left _ _) (le_max_of_le_right he))

include he hc hc' c0 h1 in
lemma step (Sig : Finset ℕ) (l : List (M × R)) (W : (X → Y) → ℝ) (hW : sc.OfHist r0 l W)
    (W0 : ∀ f, 0 ≤ W f) :
    ((Law.pi sc.μ).E fun f => sc.rho.E fun ρ => W f * sc.Xs c c' e r0 Sig l f ρ f)
      ≤ (Law.pi sc.μ).E W := by
  rw [sc.stopped_law r0 l (fun f ρ g => W f * sc.Xs c c' e r0 Sig l f ρ g) fun f g H => by
    simp only [hW f g H, sc.Xs_hist hc hc' Sig l f g H]]
  refine Law.E_mono _ fun f => ?_
  have : sc.EFresh r0 f l (fun ρ g => W f * sc.Xs c c' e r0 Sig l f ρ g)
      = W f * sc.EFresh r0 f l (sc.Xs c c' e r0 Sig l f) := by
    simp only [EFresh, Law.E_mul]
  rw [this]
  exact mul_le_of_le_one_right (W0 f) (sc.Xs_fresh he c0 h1 Sig l f)

include he hc hc' c0 c0' h1 in
lemma mart (Sig : Finset ℕ) (l0 : List (M × R)) (Z : (X → Y) → ℝ) (hZ : sc.OfHist r0 l0 Z)
    (Z0 : ∀ f, 0 ≤ Z f) : ∀ n : ℕ,
    (sc.rho.iid n l0 fun l => (Law.pi sc.μ).E fun f => Z f * sc.prodX c c' e r0 Sig n l f)
      ≤ (Law.pi sc.μ).E Z
  | 0 => by simp [prodX]
  | n + 1 => by
      refine le_trans ?_ (mart Sig l0 Z hZ Z0 n)
      rw [Law.iid_succ]
      refine Law.iid_mono' _ _ _ fun l _ => ?_
      rw [Law.E_comm]
      refine le_trans (le_of_eq ?_) (sc.step he hc hc' c0 h1 Sig (l ++ l0) _ (fun f g H => by
        simp only [hZ.append sc.toScheme l f g H, sc.prodX_hist hc hc' Sig n _ f g H])
        fun f => mul_nonneg (Z0 f) (sc.prodX_nonneg he c0 c0' ..))
      congr 1; funext f; congr 1; funext ρ
      simp only [prodX]; ring

lemma prodB_eq (Sig : Finset ℕ) (f : X → Y) : ∀ n l, sc.SigB r0 f n l ⊆ Sig →
    sc.prodB c c' e r0 f Sig n l = sc.prodX c c' e r0 Sig n l f
  | 0, _, _ => by simp [prodX, prodB]
  | _ + 1, [], _ => by simp [prodX, prodB]
  | n + 1, ρ :: l, h => by
      simp only [SigB, union_subset_iff] at h
      simp only [prodB, prodX, prodB_eq Sig f n l h.2]
      congr 1
      by_cases hA : sc.Acc r0 f ρ f
      · have h' := h.1
        rw [if_pos hA] at h'
        rw [if_pos hA, Xs, ind_pos ⟨hA, fun x hx => mem_filter.2
          ⟨(mem_inter.1 hx).2, h' (mem_image_of_mem _ hx)⟩⟩, ind_neg (not_not.2 hA)]
        ring
      · rw [if_neg hA, Xs, ind_neg fun H => hA H.1, ind_pos hA]; ring
end mart

theorem redraw_mean : sc.CondMeanLeOne := by
  intro P supp c c' e r0 l0 n Z P0 Ps P1 he hc hc' c0 c0' h1 hZ Z0
  have hZE : 0 ≤ (Law.pi sc.μ).E Z := Law.E_nonneg _ Z0
  calc _ ≤ (Law.pi sc.μ).E fun f => Z f * sc.rho.iid n l0 fun l =>
          ∑ s ∈ supp, P s * sc.prodX c c' e r0 s n l f := by
        refine Law.E_mono _ fun f => mul_le_mul_of_nonneg_left (Law.iid_mono _ _ _ fun l => ?_) (Z0 f)
        have hn : ∀ s ∈ supp, 0 ≤ P s * sc.prodX c c' e r0 s n l f :=
          fun s _ => mul_nonneg (P0 s) (sc.prodX_nonneg he c0 c0' ..)
        by_cases hs : sc.SigB r0 f n l ∈ supp
        · rw [sc.prodB_eq _ f n l (Subset.refl _)]
          exact single_le_sum (f := fun s => P s * sc.prodX c c' e r0 s n l f) hn hs
        · rw [Ps _ hs, zero_mul]; exact sum_nonneg hn
    _ = ∑ s ∈ supp, P s * sc.rho.iid n l0 fun l =>
          (Law.pi sc.μ).E fun f => Z f * sc.prodX c c' e r0 s n l f := by
        simp only [Law.iid_comm, Law.iid_sum, Law.iid_mul, mul_sum, Law.E_sum, ← Law.E_mul]
        simp only [mul_left_comm]
    _ ≤ ∑ s ∈ supp, P s * (Law.pi sc.μ).E Z :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (sc.mart he hc hc' c0 c0' h1 s l0 Z hZ Z0 n) (P0 s)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hZE P1
lemma SigB_names (r0 : R0) (f : X → Y) : ∀ n l, ∀ k ∈ sc.SigB r0 f n l,
    ∃ x ∈ sc.Lst r0 f l, x ∈ sc.Seen r0 f l ∧ sc.rank r0 f l x = k
  | 0, _, _, h => by simp [SigB] at h
  | _ + 1, [], _, h => by simp [SigB] at h
  | n + 1, ρ :: l, k, h => by
      simp only [SigB, mem_union] at h
      have key : ∀ x ∈ sc.Lst r0 f l, x ∈ sc.Seen r0 f (ρ :: l) → sc.rank r0 f l x = k →
          ∃ x ∈ sc.Lst r0 f (ρ :: l), x ∈ sc.Seen r0 f (ρ :: l) ∧ sc.rank r0 f (ρ :: l) x = k :=
        fun x h1 h2 h3 => ⟨x, (sc.Lst_prefix r0 f l [ρ]).subset h1, h2,
          (sc.rank_app r0 f l [ρ] h1).trans h3⟩
      rcases h with h | h
      · split_ifs at h
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
          exact key x (sc.mem_Lst_of_U (mem_inter.1 hx).2) (mem_union_right _ (sc.V_sub _ _ _ _ (mem_inter.1 hx).1)) rfl
        · simp at h
      · obtain ⟨x, h1, h2, h3⟩ := SigB_names r0 f n l k h
        exact key x h1 (mem_union_left _ h2) h3

lemma betaR_le (r0 : R0) (f : X → Y) (n : ℕ) (l' l : List (M × R)) :
    sc.betaR r0 f l' (sc.SigB r0 f n (l ++ l')) ≤ sc.beta r0 f l' (sc.Seen r0 f (l ++ l')) := by
  refine sc.beta_mono r0 f l' fun x hx => ?_
  have hU := sc.mem_Lst_of_U (mem_inter.1 hx).2
  obtain ⟨z, h1, h2, h3⟩ := sc.SigB_names r0 f n _ _ (mem_filter.1 (mem_inter.1 hx).1).2
  rw [← sc.rank_app r0 f l' l hU] at h3
  have : z = x := (List.idxOf_inj h1).1 (by simpa [rank] using h3)
  exact this ▸ h2

lemma SigB_cost (a : ℝ) (r0 : R0) (f : X → Y) : ∀ n l, ∑ k ∈ sc.SigB r0 f n l, lnp (k / a) ≤
    bsum (fun ρ l => ind (sc.Acc r0 f ρ f) * sc.C a r0 f l ρ) n l
  | 0, _ => by simp [SigB, bsum]
  | _ + 1, [] => by simp [SigB, bsum]
  | n + 1, ρ :: l => by
      have ih := SigB_cost a r0 f n l
      simp only [SigB, bsum]
      by_cases hA : sc.Acc r0 f ρ f
      · rw [if_pos hA, ind_pos hA, one_mul]
        have h1 := sum_union_inter (f := fun k : ℕ => lnp (k / a))
          (s₁ := (sc.V r0 f ρ f ∩ sc.U r0 f l).image (sc.rank r0 f l)) (s₂ := sc.SigB r0 f n l)
        have h2 : 0 ≤ ∑ k ∈ (sc.V r0 f ρ f ∩ sc.U r0 f l).image (sc.rank r0 f l) ∩ sc.SigB r0 f n l,
          lnp (k / a) := sum_nonneg fun _ _ => lnp_nn _
        have h3 : ∑ k ∈ (sc.V r0 f ρ f ∩ sc.U r0 f l).image (sc.rank r0 f l), lnp (k / a)
            ≤ sc.C a r0 f l ρ := sum_image_le_of_nonneg fun _ _ => lnp_nn _
        linarith
      · rw [if_neg hA, ind_neg hA]; simpa using ih

def Cmax (D a : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) : ℝ :=
  ∑ x ∈ sc.V r0 f ρ f, if (sc.rank r0 f l x : ℝ) ≤ D * a then lnp (sc.rank r0 f l x / a) else 0

lemma C_le_Cmax {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {D a : ℝ} {r0 : R0} {f : X → Y}
    {l' : List (M × R)} (l : List (M × R)) (ρ : M × R)
    (h : ((Q0 + qS * l'.length : ℕ) : ℝ) ≤ D * a) :
    sc.C a r0 f l' ρ ≤ sc.Cmax D a r0 f (l ++ l') ρ := by
  unfold C Cmax
  refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => ?_)
  · have hx' := sc.mem_Lst_of_U (mem_inter.1 hx).2
    rw [sc.rank_append l hx', if_pos]
    exact le_trans (by exact_mod_cast sc.rank_le hb hx') h
  · split_ifs
    · exact lnp_nonneg _
    · exact le_rfl

lemma sum_Cmax {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {D a0 : ℝ} (hQ : (Q0 : ℝ) ≤ a0) (ha : 0 < a0) (hD : 1 ≤ D)
    (J : ℕ) (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) :
    ∑ j ∈ range J, sc.Cmax D (a0 * 2 ^ j) r0 f l ρ ≤ v * (Real.log (√2 * D) ^ 2 / (2 * Real.log 2)) := by
  unfold Cmax
  rw [sum_comm]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine sc.pay_sum hb (Subset.refl _) (by positivity) (fun x _ => cell_sum a0 D _ J ha hD ?_)
    fun x hx => sum_eq_zero fun j _ => by simp [sc.free hb l hx ha hQ]
  unfold rank; positivity

lemma SigB_hist (r0 : R0) : ∀ n l, sc.OfHist r0 l fun f => sc.SigB r0 f n l
  | 0, _ => fun _ _ _ => by simp [SigB]
  | _ + 1, [] => fun _ _ _ => by simp [SigB]
  | n + 1, ρ :: l => fun f g H => by
      have a1 := (SigB_hist r0 n l).append sc.toScheme [ρ] f g H
      have a3 := sc.head_hist r0 ρ l f g H
      obtain ⟨b1, b2, -⟩ := sc.all_hist r0 l fun x hx => H x (sc.D_sub r0 f l [ρ] hx)
      simp only [Prod.mk.injEq] at a3 a1
      simp only [SigB, a1, a3.2.1, a3.2.2, b1, b2]

lemma SigB_sub {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (r : R0) (f : X → Y) (n : ℕ)
    (l : List (M × R)) : sc.SigB r f n l ⊆ Icc 1 (Q0 + qS * l.length) := fun k hk => by
  obtain ⟨x, h1, -, rfl⟩ := sc.SigB_names r f n l k hk
  exact mem_Icc.2 ⟨by simp [rank], sc.rank_le hb h1⟩

def pB (η ε : ℝ) (r0 : R0) (f : X → Y) (Sig : Finset ℕ) (n : ℕ) (l : List (M × R)) : ℝ :=
  sc.prodB (fun _ _ => η / 2) (fun _ _ => Real.exp (-(η * Real.log 2))) ε r0 f Sig n l

def Yb (η ε a : ℝ) (nn n : ℕ) (r0 : R0) (f : X → Y) (l : List (M × R)) : ℝ :=
  code a nn (sc.SigB r0 f n l) * sc.pB η ε r0 f (sc.SigB r0 f n l) n l

lemma Yb_hist (η ε a : ℝ) (nn n : ℕ) (r0 : R0) (l : List (M × R)) :
    sc.OfHist r0 l fun f => sc.Yb η ε a nn n r0 f l := fun f g H => by
  have h1 : sc.SigB r0 g n l = sc.SigB r0 f n l := sc.SigB_hist r0 n l f g H
  simp only [Yb, pB]
  rw [sc.prodB_eq _ g n l (Subset.refl _), sc.prodB_eq _ f n l (Subset.refl _), h1,
    sc.prodX_hist (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ n l f g H]

lemma pB_pos {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (r0 : R0) (f : X → Y) (Sig : Finset ℕ) :
    ∀ n l, 0 < sc.pB η ε r0 f Sig n l
  | 0, _ => by simp [pB, prodB]
  | _ + 1, [] => by simp [pB, prodB]
  | n + 1, ρ :: l => by
      have ih := pB_pos hη hε r0 f Sig n l
      have hm : 0 < max (sc.betaR r0 f l Sig) ε := lt_max_of_lt_right hε
      simp only [pB, prodB] at *
      split_ifs <;> positivity

lemma log_pB {η ε G : ℝ} (hη : 0 < η) (hε : 0 < ε) (hG : G ≤ Real.log (η / 2 / ε)) (r0 : R0)
    (f : X → Y) (Sig : Finset ℕ) : ∀ (n : ℕ) (l : List (M × R)),
    (∀ l', l' <:+ l → l'.length < l.length → sc.betaR r0 f l' Sig ≤ ε) →
    bsum (fun ρ _ => ind (sc.Acc r0 f ρ f) * G) n l - n * (η * Real.log 2)
      ≤ Real.log (sc.pB η ε r0 f Sig n l)
  | 0, _, _ => by simp [pB, prodB, bsum]
  | n + 1, [], _ => by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      simp only [pB, prodB, bsum, Real.log_one, zero_sub, neg_nonpos]; positivity
  | n + 1, ρ :: l, h => by
      have ih := log_pB hη hε hG r0 f Sig n l fun l' h1 h2 =>
        h l' (h1.trans (List.suffix_cons _ _)) (by simp; omega)
      have ip := sc.pB_pos hη hε r0 f Sig n l
      have h0 := h l (List.suffix_cons _ _) (by simp)
      have l2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      have : 0 ≤ η * Real.log 2 := by positivity
      simp only [pB, prodB, bsum] at *
      by_cases hA : sc.Acc r0 f ρ f
      · rw [if_pos hA, ind_pos hA, max_eq_right h0, Real.log_mul (by positivity) ip.ne']
        push_cast; linarith
      · rw [if_neg hA, ind_neg hA, Real.log_mul (by positivity) ip.ne', Real.log_exp]
        push_cast; linarith

section Main
variable {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {η ε θ D : ℝ} {t0 : ℕ}
  (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hθ : 0 < θ) (hD : 1 ≤ D) (ht : 1 ≤ t0)
  (hd : ∀ j m : ℕ, m ≤ t0 * 2 ^ (j + 1) → ((Q0 + qS * m : ℕ) : ℝ) ≤ D * (θ * t0 * 2 ^ j))

def FY (Q0 qS t0 : ℕ) (η ε θ : ℝ) (r0 : R0) (f : X → Y) (j : ℕ) (l : List (M × R)) : ℝ :=
  1 / 2 ^ j * Real.log
    (sc.Yb η ε (θ * t0 * 2 ^ j) (Q0 + qS * (t0 * 2 ^ (j + 1))) (t0 * 2 ^ j) r0 f l)

include hb hη hη1 hε hθ hD ht hd in
/-- E prod_j Y_j^(t0/t_j) ≤ 1. -/
lemma prodY (r0 : R0) : ∀ J : ℕ, (sc.rho.iid (t0 * 2 ^ J) [] fun l => (Law.pi sc.μ).E fun f =>
      Real.exp (∑ j ∈ range J, sc.FY Q0 qS t0 η ε θ r0 f j (suf (t0 * 2 ^ (j + 1)) l))) ≤ 1
  | 0 => by simp
  | J + 1 => by
      refine le_trans ?_ (prodY r0 J)
      rw [show t0 * 2 ^ (J + 1) = t0 * 2 ^ J + t0 * 2 ^ J by ring, Law.iid_add_len]
      refine Law.iid_mono' _ _ _ fun l0 hl => ?_
      rw [List.append_nil, Law.iid_comm]
      have ht' : (0 : ℝ) < t0 := by exact_mod_cast ht
      have ha : 0 < θ * t0 * 2 ^ J := by positivity
      obtain ⟨c1, c2⟩ := codeLemma _ _ _ ha (le_mul_of_one_le_left ha.le hD) (hd J _ le_rfl)
      set Z : (X → Y) → ℝ := fun f =>
        Real.exp (∑ j ∈ range J, sc.FY Q0 qS t0 η ε θ r0 f j (suf (t0 * 2 ^ (j + 1)) l0)) with hZ
      set s : ℝ := 1 / 2 ^ J with hs
      have s0 : 0 ≤ s := by positivity
      have s1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have L2 := sc.redraw_mean (code (θ * t0 * 2 ^ J) (Q0 + qS * (t0 * 2 ^ (J + 1)))) _
        (fun _ _ => η / 2) (fun _ _ => Real.exp (-(η * Real.log 2))) ε r0 l0 (t0 * 2 ^ J) Z
        (fun s => by
          by_cases hs : s ⊆ Icc 1 (Q0 + qS * (t0 * 2 ^ (J + 1)))
          · exact (c2 s hs).1.le
          · simp only [code, if_neg hs, le_refl])
        (fun s hs => by simp only [mem_powerset] at hs; simp only [code, if_neg hs]) c1.le hε.le
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => by positivity)
        (fun _ _ => by positivity)
        (fun l f => by
          have e1 : (sc.EFresh r0 f l fun ρ g => ind (¬ sc.Acc r0 f ρ g)) ≤ 1 :=
            Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _
          have e2 := exp_mul_le hη.le hη1 (-Real.log 2)
          rw [Real.exp_neg, Real.exp_log (by norm_num), mul_neg] at e2
          have e3 := mul_le_of_le_one_right (Real.exp_pos (-(η * Real.log 2))).le e1
          linarith)
        (fun f g H => by
          simp only [hZ]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          obtain ⟨u, hu⟩ := suf_suffix (t0 * 2 ^ (j + 1)) l0
          have := (sc.Yb_hist η ε (θ * t0 * 2 ^ j) (Q0 + qS * (t0 * 2 ^ (j + 1))) (t0 * 2 ^ j) r0
            (suf (t0 * 2 ^ (j + 1)) l0)).append sc.toScheme u f g (by rw [hu]; exact H)
          simp only [FY]; rw [show sc.Yb _ _ _ _ _ r0 g _ = _ from this])
        (fun _ => (Real.exp_pos _).le)
      calc _ ≤ (Law.pi sc.μ).E fun f => s * (Z f * sc.rho.iid (t0 * 2 ^ J) l0 fun l =>
              sc.Yb η ε (θ * t0 * 2 ^ J) (Q0 + qS * (t0 * 2 ^ (J + 1))) (t0 * 2 ^ J) r0 f l)
              + (1 - s) * Z f := by
            refine Law.E_mono _ fun f => ?_
            rw [← Law.iid_mul, ← Law.iid_mul, ← sc.rho.iid_const ((1 - s) * Z f) (t0 * 2 ^ J) l0,
              ← Law.iid_add]
            refine Law.iid_mono' _ _ _ fun l1 h1 => ?_
            rw [sum_suf_succ _ t0 J l1 l0 h1 hl, Real.exp_add]
            have hs := sc.SigB_sub hb r0 f (t0 * 2 ^ J) (l1 ++ l0)
            rw [show (l1 ++ l0).length = t0 * 2 ^ (J + 1) by simp [h1, hl]; ring] at hs
            have hY : 0 < sc.Yb η ε (θ * t0 * 2 ^ J) (Q0 + qS * (t0 * 2 ^ (J + 1))) (t0 * 2 ^ J)
              r0 f (l1 ++ l0) := mul_pos (c2 _ hs).1 (sc.pB_pos hη hε ..)
            have e := exp_mul_le s0 s1 (Real.log (sc.Yb η ε (θ * t0 * 2 ^ J)
              (Q0 + qS * (t0 * 2 ^ (J + 1))) (t0 * 2 ^ J) r0 f (l1 ++ l0)))
            rw [Real.exp_log hY] at e
            have e' := mul_le_mul_of_nonneg_left e (show 0 ≤ Z f from (Real.exp_pos _).le)
            refine le_trans e' (le_of_eq ?_); ring
        _ ≤ _ := by
            rw [Law.E_add, Law.E_mul, Law.E_mul]
            have := mul_le_mul_of_nonneg_left L2 s0
            simp only [Yb, pB]
            linarith

def Zr (a G : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) : ℝ :=
  ind (sc.Acc r0 f ρ f) * sc.C a r0 f l ρ - ind (sc.Acc r0 f ρ f) * G

def FZ (t0 : ℕ) (θ G Rr u : ℝ) (r0 : R0) (f : X → Y) (j : ℕ) (l : List (M × R)) : ℝ :=
  bsum (fun ρ l => u / 2 ^ j * (sc.Zr (θ * t0 * 2 ^ j) G r0 f l ρ
    - sc.rho.E (sc.Zr (θ * t0 * 2 ^ j) G r0 f l)) - (u / 2 ^ j) ^ 2 * Rr ^ 2 / 8) (t0 * 2 ^ j) l

include hb hθ hD ht hd in
/-- The exponential supermartingale behind Azuma-Hoeffding, in a fixed world. -/
lemma prodZ {G Rr : ℝ} (hQa : (Q0 : ℝ) ≤ θ * t0) (hG : 0 ≤ G) (hGR : G ≤ Rr) (hR : v * Real.log D ≤ Rr) (u : ℝ) (r0 : R0)
    (f : X → Y) (J : ℕ) : (sc.rho.iid (t0 * 2 ^ J) [] fun l =>
      Real.exp (∑ j ∈ range J, sc.FZ t0 θ G Rr u r0 f j (suf (t0 * 2 ^ (j + 1)) l))) ≤ 1 := by
  refine Law.iid_blocks _ _ t0 (fun j l0 hl => Law.iid_exp_bsum _ _ _ _ fun l h => ?_) J
  have ht' : (0 : ℝ) < t0 := by exact_mod_cast ht
  have ha : 0 < θ * t0 * 2 ^ j := by positivity
  have lD := Real.log_nonneg hD
  have H := sc.rho.hoeff (sc.Zr (θ * t0 * 2 ^ j) G r0 f l) (a := -G) (hG.trans hGR) (fun ρ => by
    have c0 : 0 ≤ sc.C (θ * t0 * 2 ^ j) r0 f l ρ := sum_nonneg fun _ _ => lnp_nonneg _
    have c1 : sc.C (θ * t0 * 2 ^ j) r0 f l ρ ≤ v * Real.log D := by
      refine sc.pay_sum hb inter_subset_left lD (fun x hx => ?_) fun x hx => ?_
      · have r1 := sc.rank_le hb (sc.mem_Lst_of_U (mem_inter.1 hx).2)
        have r2 := hd j l.length (by rw [pow_succ, ← mul_assoc]; omega)
        have r3 : (sc.rank r0 f l x : ℝ) ≤ D * (θ * t0 * 2 ^ j) :=
          le_trans (by exact_mod_cast r1) r2
        refine max_le (Real.log_le_log (by unfold rank; positivity) ?_) lD
        rwa [div_le_iff₀ ha]
      · exact sc.free hb l hx (by positivity) hQa j
    unfold Zr
    by_cases hA : sc.Acc r0 f ρ f
    · rw [ind_pos hA]; constructor <;> linarith
    · rw [ind_neg hA]; constructor <;> linarith) (u / 2 ^ j)
  simp only [Real.exp_sub, div_eq_mul_inv (Real.exp _), Law.E_mul']
  rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact H

include hb hη hε hθ hD ht hd in
lemma ptw {G Rr u : ℝ} (hQa : (Q0 : ℝ) ≤ θ * t0) (hG : G ≤ Real.log (η / 2 / ε)) (hu : 0 < u) (r0 : R0) (f : X → Y) (J : ℕ)
    (l : List (M × R)) (hl : l.length = t0 * 2 ^ J) (hE : ¬ sc.Ev ε r0 f l) :
    u * t0 * (J * (sc.alphaW r0 f * G - θ * Real.log (2 * D) - η * Real.log 2)
        - sc.alphaW r0 f * (v * (Real.log (√2 * D) ^ 2 / (2 * Real.log 2))))
      - t0 * u ^ 2 * Rr ^ 2 / 4
    ≤ u * ∑ j ∈ range J, sc.FY Q0 qS t0 η ε θ r0 f j (suf (t0 * 2 ^ (j + 1)) l)
      + ∑ j ∈ range J, sc.FZ t0 θ G Rr u r0 f j (suf (t0 * 2 ^ (j + 1)) l) := by
  have ht' : (0 : ℝ) < t0 := by exact_mod_cast ht
  set Φ := v * (Real.log (√2 * D) ^ 2 / (2 * Real.log 2))
  let b : ℕ → ℝ := fun j =>
    sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f) * sc.Cmax D (θ * t0 * 2 ^ j) r0 f l ρ
  have hsum : ∑ j ∈ range J, b j ≤ sc.alphaW r0 f * Φ := by
    rw [← Law.E_sum, alphaW, ← Law.E_mul']
    refine Law.E_mono _ fun ρ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sc.sum_Cmax hb hQa (by positivity) hD J r0 f l ρ) (ind_nonneg _)
  have hblk : ∀ j ∈ range J,
      u * t0 * (sc.alphaW r0 f * G - θ * Real.log (2 * D) - η * Real.log 2) - u * t0 * b j
        - t0 * u ^ 2 * Rr ^ 2 / 8 * (1 / 2) ^ j
      ≤ u * sc.FY Q0 qS t0 η ε θ r0 f j (suf (t0 * 2 ^ (j + 1)) l)
        + sc.FZ t0 θ G Rr u r0 f j (suf (t0 * 2 ^ (j + 1)) l) := by
    intro j hj
    have hlen := suf_length (hl ▸ blk_le t0 (mem_range.1 hj) : t0 * 2 ^ (j + 1) ≤ l.length)
    have hsuf := suf_suffix (t0 * 2 ^ (j + 1)) l
    set k := suf (t0 * 2 ^ (j + 1)) l
    have ha : 0 < θ * t0 * 2 ^ j := by positivity
    obtain ⟨-, c2⟩ := codeLemma _ _ _ ha (le_mul_of_one_le_left ha.le hD) (hd j _ le_rfl)
    have hs := sc.SigB_sub hb r0 f (t0 * 2 ^ j) k
    rw [hlen] at hs
    obtain ⟨p1, p2⟩ := c2 _ hs
    rw [show 2 * (D * (θ * t0 * 2 ^ j)) / (θ * t0 * 2 ^ j) = 2 * D by field_simp] at p2
    have p3 := sc.pB_pos hη hε r0 f (sc.SigB r0 f (t0 * 2 ^ j) k) (t0 * 2 ^ j) k
    have p4 := sc.log_pB hη hε hG r0 f (sc.SigB r0 f (t0 * 2 ^ j) k) (t0 * 2 ^ j) k
      fun l' h1 h2 => by
        have h3 := h1.trans hsuf
        have h4 := hsuf.length_le
        obtain ⟨w, hw⟩ := h1
        obtain ⟨w', hw'⟩ := hsuf
        have h5 := sc.betaR_le r0 f (t0 * 2 ^ j) l' w
        have h6 := sc.Seen_sub r0 f k w'
        rw [hw] at h5; rw [hw'] at h6
        exact (h5.trans (sc.beta_mono r0 f l' (inter_subset_left.trans h6))).trans
          (le_of_not_ge fun h7 => hE ⟨l', h3, by omega, h7⟩)
    have p5 := sc.SigB_cost (θ * t0 * 2 ^ j) r0 f (t0 * 2 ^ j) k
    have hc : 0 < u / 2 ^ j := by positivity
    have p6 := bsum_le (fun ρ l' => sc.Zr (θ * t0 * 2 ^ j) G r0 f l' ρ)
      (fun ρ l => u / 2 ^ j * (sc.Zr (θ * t0 * 2 ^ j) G r0 f l ρ
        - sc.rho.E (sc.Zr (θ * t0 * 2 ^ j) G r0 f l)) - (u / 2 ^ j) ^ 2 * Rr ^ 2 / 8) (u / 2 ^ j)
      (u / 2 ^ j * (b j - sc.alphaW r0 f * G) + (u / 2 ^ j) ^ 2 * Rr ^ 2 / 8) (t0 * 2 ^ j) k
      (by rw [hlen, pow_succ, ← mul_assoc]; omega) fun ρ l' h1 h2 => by
        obtain ⟨w, hw⟩ := h1.trans hsuf
        have : sc.rho.E (sc.Zr (θ * t0 * 2 ^ j) G r0 f l') ≤ b j - sc.alphaW r0 f * G := by
          rw [alphaW, ← Law.E_mul', ← Law.E_sub]
          refine Law.E_mono _ fun ρ => sub_le_sub_right
            (mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)) _
          rw [← hw]; exact sc.C_le_Cmax hb w ρ (hd j _ (by omega))
        have := mul_le_mul_of_nonneg_left this hc.le
        linarith
    have p7 : bsum (fun ρ l' => sc.Zr (θ * t0 * 2 ^ j) G r0 f l' ρ) (t0 * 2 ^ j) k = _ :=
      bsum_sub _ _ _ _
    have p8 : -bsum (fun ρ l' => sc.Zr (θ * t0 * 2 ^ j) G r0 f l' ρ) (t0 * 2 ^ j) k
        - θ * t0 * 2 ^ j * Real.log (2 * D) - (t0 * 2 ^ j) * (η * Real.log 2) ≤ Real.log
        (sc.Yb η ε (θ * t0 * 2 ^ j) (Q0 + qS * (t0 * 2 ^ (j + 1))) (t0 * 2 ^ j) r0 f k) := by
      rw [Yb, Real.log_mul p1.ne' p3.ne', p7]; push_cast at p4; linarith
    have p9 := mul_le_mul_of_nonneg_left p8 hc.le
    have e1 : ((t0 * 2 ^ j : ℕ) : ℝ) * (u / 2 ^ j * (b j - sc.alphaW r0 f * G)
        + (u / 2 ^ j) ^ 2 * Rr ^ 2 / 8) = u * t0 * (b j - sc.alphaW r0 f * G)
        + t0 * u ^ 2 * Rr ^ 2 / 8 * (1 / 2) ^ j := by
      push_cast; rw [one_div_pow]; field_simp
    have e2 : ∀ B : ℝ, u / 2 ^ j * (-B - θ * t0 * 2 ^ j * Real.log (2 * D)
        - (t0 * 2 ^ j) * (η * Real.log 2)) = -(u / 2 ^ j * B)
        - u * t0 * (θ * Real.log (2 * D) + η * Real.log 2) := fun B => by field_simp; ring
    rw [e1] at p6; rw [e2] at p9
    simp only [FY, FZ]
    rw [← mul_assoc u, mul_one_div]
    linarith
  have hall := sum_le_sum hblk
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, ← mul_sum] at hall
  have g1 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J)
    (show 0 ≤ t0 * u ^ 2 * Rr ^ 2 / 8 by positivity)
  have g2 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ u * t0 by positivity)
  linarith
end Main

set_option maxHeartbeats 1000000 in
lemma no_rewind_floor_event_eta (Q0 qS v J t0 : ℕ) (q η δ : ℝ) (hb : sc.Bounds Q0 qS v) (hv : 1 ≤ v)
    (hqS : (qS : ℝ) ≤ q) (hvq : (v : ℝ) ≤ q) (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hJ : 1 ≤ J) (ht : 1 ≤ t0) (hQ : (Q0 : ℝ) ≤ q * t0)
    (h1 : 4 * RA η q v J ^ 2 * Real.log (1 / δ) / (J * η) ^ 2 ≤ t0)
    (h2 : 3 * Real.log (1 / δ) / (J * η) ≤ t0)
    (hQa : (Q0 : ℝ) ≤ η * v / (J * Real.log 2) * t0) :
    sc.prGood η - 2 * δ ≤ sc.prEv (epsA η q v J) (t0 * 2 ^ J) := by
  obtain ⟨k1, k2, k3, -⟩ := const_h η q v J hη hη1 hv hvq hJ
  have k4 : hPrime η q v J = hA η q v J + Real.log (1 / η) := rfl
  rw [k4] at k3
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hl : 0 < Real.log 2 := by linarith
  have ht' : (1 : ℝ) ≤ t0 := by exact_mod_cast ht
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hy : yA η q v J = Real.log (4 * (3 * q / (η * v / (J * Real.log 2)))) := by
    unfold yA; congr 1; field_simp; ring
  have hR1 : v * yA η q v J ≤ RA η q v J := le_max_left _ _
  have hR2 : hA η q v J + 2 ≤ RA η q v J := le_max_right _ _
  have hh : 0 ≤ hA η q v J := by unfold hA; positivity
  have hε : 0 < epsA η q v J := by unfold epsA; positivity
  have hG : hA η q v J + 1 + Real.log 2 ≤ Real.log (η / 2 / epsA η q v J) := by
    rw [Real.le_log_iff_exp_le (by positivity), Real.exp_add, Real.exp_add,
      Real.exp_log (by norm_num)]
    have e : η / 2 / epsA η q v J = Real.exp (hA η q v J) * (11 / 4) * 2 := by
      unfold epsA; rw [Real.exp_neg]; field_simp; norm_num
    have := Real.exp_one_lt_d9
    have := Real.exp_pos (hA η q v J)
    rw [e]; nlinarith
  set θ := η * v / (J * Real.log 2)
  set h := hA η q v J
  set Rr := RA η q v J
  set ε := epsA η q v J
  set ℓ := Real.log (1 / δ) with hℓ
  have hq0 : 0 ≤ q := le_trans (by positivity) hvq
  have hD : 1 ≤ 3 * q / θ := by rw [le_div_iff₀ k1]; linarith
  have hd : ∀ j m : ℕ, m ≤ t0 * 2 ^ (j + 1) →
      ((Q0 + qS * m : ℕ) : ℝ) ≤ 3 * q / θ * (θ * t0 * 2 ^ j) := by
    intro j m hm
    have hm' : (m : ℝ) ≤ t0 * 2 ^ (j + 1) := by exact_mod_cast hm
    have e : 3 * q / θ * (θ * t0 * 2 ^ j) = 3 * q * (t0 * 2 ^ j) := by field_simp
    have e1 := mul_le_mul hqS hm' (by positivity) hq0
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have e2 : q * t0 ≤ q * t0 * 2 ^ j := le_mul_of_one_le_right (by positivity) h2j
    rw [e]; push_cast; rw [pow_succ] at e1; linarith
  set D := 3 * q / θ
  have hRD : v * Real.log D ≤ Rr := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hv'.le) hR1
    rw [hy]; exact Real.log_le_log (by linarith) (by linarith)
  have hR0 : 0 < Rr := by linarith
  set u := J * η / Rr ^ 2 with hud
  have hu : 0 < u := by positivity
  set Φ := v * (Real.log (√2 * D) ^ 2 / (2 * Real.log 2))
  have l2D : 0 ≤ θ * Real.log (2 * D) := mul_nonneg k1.le (Real.log_nonneg (by linarith))
  have k5 : η * Φ + J * (θ * Real.log (2 * D)) ≤ J * (η * h) := by
    have e : η * Φ = J * (η * Φ / J) := by field_simp
    rw [e, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hJ'.le
  have k6 : Φ ≤ J * h := le_of_mul_le_mul_left (by nlinarith) hη
  have m1 : ℓ ≤ u * t0 * (J * η) / 4 := by
    rw [div_le_iff₀ (by positivity)] at h1
    rw [hud]; field_simp; linarith
  have m2 : u * ℓ ≤ u * t0 * (J * η) / 3 := by
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith
  have m3 : t0 * u ^ 2 * Rr ^ 2 / 4 = u * t0 * (J * η) / 4 := by rw [hud]; field_simp
  let W1 : R0 → (X → Y) → List (M × R) → ℝ := fun r0 f l =>
    Real.exp (∑ j ∈ range J, sc.FY Q0 qS t0 η ε θ r0 f j (suf (t0 * 2 ^ (j + 1)) l))
  let W2 : R0 → (X → Y) → List (M × R) → ℝ := fun r0 f l => Real.exp
    (∑ j ∈ range J, sc.FZ t0 θ (h + 1 + Real.log 2) Rr u r0 f j (suf (t0 * 2 ^ (j + 1)) l))
  have w1 : sc.EE (t0 * 2 ^ J) W1 ≤ 1 := Law.E_le _ fun r0 => by
    rw [← Law.iid_comm]; exact sc.prodY hb hη hη1 hε k1 hD ht hd r0 J
  have w2 : sc.EE (t0 * 2 ^ J) W2 ≤ 1 := Law.E_le _ fun r0 => Law.E_le _ fun f =>
    sc.prodZ hb k1 hD ht hd hQa (by linarith) (by linarith) hRD u r0 f J
  have big : ∀ s : ℝ, ℓ ≤ s → 1 ≤ δ * Real.exp s := fun s hs => by
    have := Real.exp_le_exp.2 hs
    rw [hℓ, Real.exp_log (by positivity), div_le_iff₀ hδ] at this
    linarith
  have hpt : sc.EE (t0 * 2 ^ J) (fun r f _ => ind (η ≤ sc.alphaW r f)) ≤
      sc.EE (t0 * 2 ^ J) fun r f l => ind (sc.Ev ε r f l) + (δ * W1 r f l + δ * W2 r f l) := by
    refine sc.EE_mono fun r f l hl => ?_
    have n1 : 0 ≤ δ * W1 r f l := by positivity
    have n2 : 0 ≤ δ * W2 r f l := by positivity
    have n3 := ind_nonneg (sc.Ev ε r f l)
    by_cases hg : η ≤ sc.alphaW r f
    swap
    · rw [ind_neg hg]; linarith
    rw [ind_pos hg]
    by_cases hE : sc.Ev ε r f l
    · rw [ind_pos hE]; linarith
    have P := sc.ptw hb hη hε k1 hD ht hd (Rr := Rr) hQa hG hu r f J l hl hE
    by_cases c1 : ℓ ≤ ∑ j ∈ range J, sc.FY Q0 qS t0 η ε θ r f j (suf (t0 * 2 ^ (j + 1)) l)
    · have := big _ c1; simp only [W1] at *; linarith
    by_cases c2 : ℓ ≤ ∑ j ∈ range J,
        sc.FZ t0 θ (h + 1 + Real.log 2) Rr u r f j (suf (t0 * 2 ^ (j + 1)) l)
    · have := big _ c2; simp only [W2] at *; linarith
    exfalso
    push Not at c1 c2
    have c3 := mul_le_mul_of_nonneg_left c1.le hu.le
    have c4 : 0 ≤ (sc.alphaW r f - η) * (J * (h + 1 + Real.log 2) - Φ) :=
      mul_nonneg (sub_nonneg.2 hg) (by
        have : 0 ≤ J * (1 + Real.log 2) := by positivity
        linarith only [this, k6])
    have c5 : J * η ≤ J * (sc.alphaW r f * (h + 1 + Real.log 2) - θ * Real.log (2 * D)
        - η * Real.log 2) - sc.alphaW r f * Φ := by linarith only [c4, k5]
    have c6 := mul_le_mul_of_nonneg_left c5 (show 0 ≤ u * t0 by positivity)
    have c7 : 0 < u * t0 * (J * η) := by positivity
    linarith
  rw [EE_world, EE_add, EE_add, EE_mul, EE_mul] at hpt
  have e1 : sc.prEv ε (t0 * 2 ^ J) = sc.EE (t0 * 2 ^ J) fun r f l => ind (sc.Ev ε r f l) := rfl
  have := mul_le_of_le_one_right hδ.le w1
  have := mul_le_of_le_one_right hδ.le w2
  rw [e1, prGood]; linarith

end MS
end PlainSigFloors
