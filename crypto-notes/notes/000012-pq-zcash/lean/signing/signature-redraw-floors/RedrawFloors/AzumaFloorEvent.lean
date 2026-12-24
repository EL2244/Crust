import RedrawFloors.HoeffdingLemma
import RedrawFloors.LevelFloorStatements
import RedrawFloors.FloorAssembly
import RedrawFloors.LateRedrawForger
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma SigB_hist (r0 : R0) : ∀ n l, sc.OfHist r0 l fun f => sc.SigB r0 f n l
  | 0, _ => fun _ _ _ => by simp [SigB]
  | _ + 1, [] => fun _ _ _ => by simp [SigB]
  | n + 1, ρ :: l => fun f g H => by
      have a1 := (SigB_hist r0 n l).append sc [ρ] f g H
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
            (suf (t0 * 2 ^ (j + 1)) l0)).append sc u f g (by rw [hu]; exact H)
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
lemma prodZ {G Rr : ℝ} (hG : 0 ≤ G) (hGR : G ≤ Rr) (hR : v * Real.log D ≤ Rr) (u : ℝ) (r0 : R0)
    (f : X → Y) (J : ℕ) : (sc.rho.iid (t0 * 2 ^ J) [] fun l =>
      Real.exp (∑ j ∈ range J, sc.FZ t0 θ G Rr u r0 f j (suf (t0 * 2 ^ (j + 1)) l))) ≤ 1 := by
  refine Law.iid_blocks _ _ t0 (fun j l0 hl => Law.iid_exp_bsum _ _ _ _ fun l h => ?_) J
  have ht' : (0 : ℝ) < t0 := by exact_mod_cast ht
  have ha : 0 < θ * t0 * 2 ^ j := by positivity
  have lD := Real.log_nonneg hD
  have H := sc.rho.hoeff (sc.Zr (θ * t0 * 2 ^ j) G r0 f l) (a := -G) (hG.trans hGR) (fun ρ => by
    have c0 : 0 ≤ sc.C (θ * t0 * 2 ^ j) r0 f l ρ := sum_nonneg fun _ _ => lnp_nonneg _
    have c1 : sc.C (θ * t0 * 2 ^ j) r0 f l ρ ≤ v * Real.log D := by
      refine le_trans (sum_le_card_nsmul _ _ (Real.log D) fun x hx => ?_) ?_
      · have r1 := sc.rank_le hb (sc.mem_Lst_of_U (mem_inter.1 hx).2)
        have r2 := hd j l.length (by rw [pow_succ, ← mul_assoc]; omega)
        have r3 : (sc.rank r0 f l x : ℝ) ≤ D * (θ * t0 * 2 ^ j) :=
          le_trans (by exact_mod_cast r1) r2
        refine max_le (Real.log_le_log (by unfold rank; positivity) ?_) lD
        rwa [div_le_iff₀ ha]
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ lD
        exact_mod_cast (card_le_card inter_subset_left).trans (sc.V_card hb r0 f ρ f)
    unfold Zr
    by_cases hA : sc.Acc r0 f ρ f
    · rw [ind_pos hA]; constructor <;> linarith
    · rw [ind_neg hA]; constructor <;> linarith) (u / 2 ^ j)
  simp only [Real.exp_sub, div_eq_mul_inv (Real.exp _), Law.E_mul']
  rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact H

include hb hη hε hθ hD ht hd in
lemma ptw {G Rr u : ℝ} (hG : G ≤ Real.log (η / 2 / ε)) (hu : 0 < u) (r0 : R0) (f : X → Y) (J : ℕ)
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
    exact mul_le_mul_of_nonneg_left (sc.sum_Cmax hb (by positivity) hD J r0 f l ρ) (ind_nonneg _)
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
    (h2 : 3 * Real.log (1 / δ) / (J * η) ≤ t0) :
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
    sc.prodZ hb k1 hD ht hd (by linarith) (by linarith) hRD u r0 f J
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
    have P := sc.ptw hb hη hε k1 hD ht hd (Rr := Rr) hG hu r f J l hl hE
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

theorem no_rewind_floor : sc.NoRewindFloor := by
  intro Q0 qS v J t0 q η δ hb hv hqS hvq hη hη1 hδ hδ1 hJ ht hQ h1 h2 hM
  have hev := sc.no_rewind_floor_event_eta Q0 qS v J t0 q η δ hb hv hqS hvq hη hη1 hδ hJ ht hQ h1 h2
  have hε : 0 < epsA η q v J := by unfold epsA; positivity
  set ε := epsA η q v J
  obtain ⟨A, hA, hw⟩ := sc.forger_phase Q0 qS v (t0 * 2 ^ J) ⌈2 * Real.log (1 / δ) / ε⌉₊ ε hb hε hM
  refine ⟨A, hA, le_trans ?_ hw⟩
  have k1 := Nat.le_ceil (2 * Real.log (1 / δ) / ε)
  rw [div_le_iff₀ hε, one_div, Real.log_inv] at k1
  have k2 : Real.exp (-(⌈2 * Real.log (1 / δ) / ε⌉₊ * ε / 2)) ≤ δ := by
    rw [← Real.le_log_iff_exp_le hδ, one_div, Real.log_inv]; linarith
  have p1 : sc.prEv ε (t0 * 2 ^ J) ≤ 1 := by
    rw [← sc.EE_const (t0 * 2 ^ J) 1]; exact sc.EE_mono fun _ _ _ _ => ind_le_one _
  have := mul_le_of_le_one_left (Real.exp_pos (-(⌈2 * Real.log (1 / δ) / ε⌉₊ * ε / 2))).le p1
  linarith

theorem prGood_ge : sc.PrGood := by
  intro η hη hη1
  have a1 : ∀ r f, sc.alphaW r f ≤ 1 := fun r f => Law.E_le _ fun _ => ind_le_one _
  have ea : sc.alpha = sc.EW sc.alphaW := rfl
  constructor
  · have : sc.EW sc.alphaW ≤ sc.EW fun r f => ind (η ≤ sc.alphaW r f) + η := sc.EW_mono fun r f => by
      by_cases h : η ≤ sc.alphaW r f
      · rw [ind_pos h]; linarith [a1 r f]
      · rw [ind_neg h]; linarith [not_le.1 h]
    simp only [EW, Law.E_add, Law.E_const] at this
    simp only [ea, prGood, EW]; linarith
  · intro h
    let L := sc.coin0.prod (Law.pi sc.μ)
    have e : ∀ g : R0 → (X → Y) → ℝ, sc.EW g = L.E fun w => g w.1 w.2 := fun g => by
      rw [Law.E_prod]; rfl
    have z : ∑ w, L.p w * (1 - sc.alphaW w.1 w.2) = 0 := by
      have := L.E_sub (fun _ => 1) fun w => sc.alphaW w.1 w.2
      rw [Law.E_const, ← e, ← ea, h, sub_self] at this
      exact this
    rw [sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (L.nonneg w) (sub_nonneg.2 (a1 _ _))] at z
    rw [prGood, e, ← L.sum_one]
    refine sum_congr rfl fun w _ => ?_
    rcases mul_eq_zero.1 (z w (mem_univ _)) with h0 | h0
    · simp [h0]
    · beta_reduce; rw [ind_pos (show η ≤ sc.alphaW w.1 w.2 by linarith), mul_one]
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.no_rewind_floor
#print axioms PlainSigFloors.Scheme.prGood_ge
