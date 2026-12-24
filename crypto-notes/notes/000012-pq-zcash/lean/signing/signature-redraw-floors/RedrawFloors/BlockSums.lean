import RedrawFloors.BlockMartingale
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

/-- Sum over the n newest runs. -/
def bsum {Ω : Type} (g : Ω → List Ω → ℝ) : ℕ → List Ω → ℝ
  | n + 1, ρ :: l => g ρ l + bsum g n l
  | _, _ => 0

lemma bsum_sub {Ω : Type} (g h : Ω → List Ω → ℝ) : ∀ n l,
    bsum (fun ρ l => g ρ l - h ρ l) n l = bsum g n l - bsum h n l
  | 0, _ => by simp [bsum]
  | _ + 1, [] => by simp [bsum]
  | n + 1, _ :: l => by simp only [bsum, bsum_sub g h n l]; ring

lemma lnp_nn (z : ℝ) : 0 ≤ lnp z := le_max_right _ _

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

/-- Expectation over the world and n runs. -/
def EE (n : ℕ) (G : R0 → (X → Y) → List (M × R) → ℝ) : ℝ :=
  sc.EW fun r0 f => sc.rho.iid n [] (G r0 f)

lemma EW_mono {g h : R0 → (X → Y) → ℝ} (H : ∀ r f, g r f ≤ h r f) : sc.EW g ≤ sc.EW h :=
  Law.E_mono _ fun r => Law.E_mono _ fun f => H r f
lemma EE_mono {n : ℕ} {G H : R0 → (X → Y) → List (M × R) → ℝ}
    (h : ∀ r f l, l.length = n → G r f l ≤ H r f l) : sc.EE n G ≤ sc.EE n H :=
  sc.EW_mono fun r f => Law.iid_mono' _ _ _ fun l hl => h r f _ (by simpa using hl)
lemma EE_add (n : ℕ) (G H : R0 → (X → Y) → List (M × R) → ℝ) :
    sc.EE n (fun r f l => G r f l + H r f l) = sc.EE n G + sc.EE n H := by
  simp only [EE, EW, Law.iid_add, Law.E_add]
lemma EE_mul (n : ℕ) (c : ℝ) (G : R0 → (X → Y) → List (M × R) → ℝ) :
    sc.EE n (fun r f l => c * G r f l) = c * sc.EE n G := by
  simp only [EE, EW, Law.iid_mul, Law.E_mul]
lemma EE_sum (n : ℕ) (s : Finset ℕ) (G : ℕ → R0 → (X → Y) → List (M × R) → ℝ) :
    sc.EE n (fun r f l => ∑ j ∈ s, G j r f l) = ∑ j ∈ s, sc.EE n (G j) := by
  simp only [EE, EW, Law.iid_sum, Law.E_sum]
lemma EE_world (n : ℕ) (g : R0 → (X → Y) → ℝ) : sc.EE n (fun r f _ => g r f) = sc.EW g := by
  simp only [EE, Law.iid_const]
lemma EE_const (n : ℕ) (c : ℝ) : sc.EE n (fun _ _ _ => c) = c := by
  simp [EE, EW]
lemma EE_extend {n N : ℕ} (hn : n ≤ N) {G H : R0 → (X → Y) → List (M × R) → ℝ}
    (h : ∀ r f l' l, l'.length = n → G r f l' ≤ H r f (l ++ l')) : sc.EE n G ≤ sc.EE N H := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : sc.EE (n + b) H = sc.EE n fun r f l' => sc.rho.iid b l' (H r f) := by
    simp only [EE, Law.iid_add_len]
  rw [this]
  refine sc.EE_mono fun r f l' hl => ?_
  rw [← sc.rho.iid_const (G r f l') b l']
  exact Law.iid_mono' _ _ _ fun l _ => h r f l' l hl

lemma EE_bsum (g : R0 → (X → Y) → M × R → List (M × R) → ℝ) (t : ℕ) (b : ℝ) : ∀ n : ℕ,
    (∀ k < n, b ≤ sc.EE (t + k) fun r f l => sc.rho.E fun ρ => g r f ρ l) →
    n * b ≤ sc.EE (t + n) fun r f => bsum (g r f) n
  | 0, _ => by
      have : (fun r f => bsum (g r f) 0) = fun _ _ _ => (0 : ℝ) := by
        funext r f l; simp [bsum]
      rw [this, EE_const]; simp
  | n + 1, h => by
      have h1 := EE_bsum g t b n fun k hk => h k (by omega)
      have h2 := h n (by omega)
      have : sc.EE (t + (n + 1)) (fun r f => bsum (g r f) (n + 1)) =
          sc.EE (t + n) fun r f l => (sc.rho.E fun ρ => g r f ρ l) + bsum (g r f) n l := by
        simp only [EE, ← add_assoc, Law.iid_succ, bsum, Law.E_add, Law.E_const]
      rw [this, EE_add]; push_cast; linarith

/-- alpha_i. -/
def alphaH (r0 : R0) (l : List (M × R)) (f : X → Y) : ℝ :=
  sc.EFresh r0 f l fun ρ g => ind (sc.Acc r0 f ρ g)

lemma alphaH_hist (r0 : R0) (l : List (M × R)) : sc.OfHist r0 l (sc.alphaH r0 l) := fun f g H => by
  obtain ⟨-, -, -, a4, a5⟩ := sc.all_hist r0 l H
  simp only [alphaH, a4, a5]

lemma EE_alphaH (n : ℕ) : (sc.EE n fun r f l => sc.alphaH r l f) = sc.alpha := by
  simp only [EE, EW, alpha]
  congr 1; funext r0
  rw [← Law.iid_comm, ← sc.rho.iid_const (Law.E _ _) n []]
  congr 1; funext l
  refine (sc.stopped_law r0 l (fun f ρ g => ind (sc.Acc r0 f ρ g)) fun f g H => ?_).symm
  simp only [(sc.all_hist r0 l H).2.2.2.1]

lemma rank_app (r0 : R0) (f : X → Y) (l' l : List (M × R)) {x : X} (hx : x ∈ sc.Lst r0 f l') :
    sc.rank r0 f (l ++ l') x = sc.rank r0 f l' x := by
  obtain ⟨u, hu⟩ := sc.Lst_prefix r0 f l' l
  simp [rank, ← hu, List.idxOf_append_of_mem hx]

/-- A rank in Sig_B names a cell of the list that some verifier has read. -/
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
          exact key x (sc.mem_Lst_of_U (mem_inter.1 hx).2) (mem_union_right _ (mem_inter.1 hx).1) rfl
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

lemma log_prodB {α H I : ℝ} (hα : 0 < α) (hH : 0 ≤ H) (hI : 0 ≤ I) (r0 : R0) (f : X → Y)
    (Sig : Finset ℕ) : ∀ (n : ℕ) (l : List (M × R)),
    (∀ l', l' <:+ l → l'.length < l.length →
      H * (1 - I) ≤ -Real.log (max (sc.betaR r0 f l' Sig) (Real.exp (-H)))) →
    0 < sc.prodB (fun l f => α * Real.exp (sc.alphaH r0 l f - α))
        (fun l f => Real.exp (sc.alphaH r0 l f - α)) (Real.exp (-H)) r0 f Sig n l ∧
    bsum (fun ρ l => (Real.log α + H) * ind (sc.Acc r0 f ρ f) + (sc.alphaH r0 l f - α)) n l
        - n * H * I ≤ Real.log (sc.prodB (fun l f => α * Real.exp (sc.alphaH r0 l f - α))
        (fun l f => Real.exp (sc.alphaH r0 l f - α)) (Real.exp (-H)) r0 f Sig n l)
  | 0, _, _ => by simp [prodB, bsum]
  | n + 1, [], _ => by
      simp only [prodB, bsum, Real.log_one]
      exact ⟨one_pos, by have : 0 ≤ ((n + 1 : ℕ) : ℝ) * H * I := by positivity
                         linarith⟩
  | n + 1, ρ :: l, h => by
      obtain ⟨ih1, ih2⟩ := log_prodB hα hH hI r0 f Sig n l fun l' h1 h2 =>
        h l' (h1.trans (List.suffix_cons _ _)) (by simp; omega)
      have h0 := h l (List.suffix_cons _ _) (by simp)
      have hm : 0 < max (sc.betaR r0 f l Sig) (Real.exp (-H)) := lt_max_of_lt_right (Real.exp_pos _)
      have hHI : 0 ≤ H * I := by positivity
      simp only [prodB, bsum]
      by_cases hA : sc.Acc r0 f ρ f
      · rw [if_pos hA, ind_pos hA]
        refine ⟨by positivity, ?_⟩
        rw [Real.log_mul (by positivity) ih1.ne', Real.log_div (by positivity) hm.ne',
          Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp]
        push_cast; nlinarith
      · rw [if_neg hA, ind_neg hA]
        refine ⟨by positivity, ?_⟩
        rw [Real.log_mul (by positivity) ih1.ne', Real.log_exp]
        push_cast; nlinarith

/-- One block (t, t+n]. -/
lemma block (hcode : CodeLemma) {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (hα : 0 < sc.alpha)
    {H a d b : ℝ} (hH : 0 ≤ H) (ha : 0 < a) (had : a ≤ d) (t n : ℕ)
    (hd : ((Q0 + qS * (t + n) : ℕ) : ℝ) ≤ d)
    (hC : ∀ k < n, (sc.EE (t + k) fun r f l =>
      sc.rho.E fun ρ => ind (sc.Acc r f ρ f) * sc.C a r f l ρ) ≤ b) :
    n * (sc.alpha * (Real.log sc.alpha + H) - b) - a * Real.log (2 * d / a)
      ≤ n * H * sc.prEv (Real.exp (-H)) (t + n) := by
  set α := sc.alpha with hαdef
  set nn := Q0 + qS * (t + n)
  obtain ⟨c1, c2⟩ := hcode a d nn ha had hd
  let Yv : R0 → (X → Y) → List (M × R) → ℝ := fun r0 f l =>
    code a nn (sc.SigB r0 f n l) * sc.prodB (fun l f => α * Real.exp (sc.alphaH r0 l f - α))
        (fun l f => Real.exp (sc.alphaH r0 l f - α)) (Real.exp (-H)) r0 f (sc.SigB r0 f n l) n l
  have hY : sc.EE (t + n) Yv ≤ 1 := by
    refine Law.E_le _ fun r0 => ?_
    simp only [Law.iid_add_len]
    rw [← Law.iid_comm, ← sc.rho.iid_const 1 t []]
    refine Law.iid_mono _ _ _ fun l0 => ?_
    have := sc.redraw_mean (code a nn) (Icc 1 nn).powerset
      (fun l f => α * Real.exp (sc.alphaH r0 l f - α)) (fun l f => Real.exp (sc.alphaH r0 l f - α))
      (Real.exp (-H)) r0 l0 n (fun _ => 1)
      (fun s => by
        by_cases hs : s ⊆ Icc 1 nn
        · exact (c2 s hs).1.le
        · simp [code, hs])
      (fun s hs => by simp only [mem_powerset] at hs; simp [code, hs]) c1.le (Real.exp_pos _).le
      (fun l f g H => by simp only [sc.alphaH_hist r0 l f g H])
      (fun l f g H => by simp only [sc.alphaH_hist r0 l f g H])
      (fun l f => by positivity) (fun l f => by positivity)
      (fun l f => by
        have e1 : (sc.EFresh r0 f l fun ρ g => ind (¬ sc.Acc r0 f ρ g)) = 1 - sc.alphaH r0 l f := by
          simp only [EFresh, alphaH, ind_not, Law.E_sub, Law.E_const]
        have e2 := Real.add_one_le_exp (α - sc.alphaH r0 l f)
        have e3 : Real.exp (α - sc.alphaH r0 l f) * Real.exp (sc.alphaH r0 l f - α) = 1 := by
          rw [← Real.exp_add]; simp
        have e4 := Real.exp_pos (sc.alphaH r0 l f - α)
        rw [e1]; nlinarith)
      (fun _ _ _ => rfl) (fun _ => zero_le_one)
    simpa using this
  let g : R0 → (X → Y) → M × R → List (M × R) → ℝ := fun r0 f ρ l =>
    ((Real.log α + H) * ind (sc.Acc r0 f ρ f) + (sc.alphaH r0 l f - α))
      - ind (sc.Acc r0 f ρ f) * sc.C a r0 f l ρ
  have hg := sc.EE_bsum g t (α * (Real.log α + H) - b) n fun k hk => by
    have e1 : (sc.EE (t + k) fun r f l => sc.rho.E fun ρ => g r f ρ l) =
        sc.EE (t + k) fun r f l => ((Real.log α + H) * (sc.rho.E fun ρ => ind (sc.Acc r f ρ f))
          + (sc.alphaH r l f + -α))
          + (-1) * sc.rho.E fun ρ => ind (sc.Acc r f ρ f) * sc.C a r f l ρ := by
      congr 1; funext r f l
      simp only [g, Law.E_sub, Law.E_add, Law.E_mul, Law.E_const]; ring
    rw [e1, EE_add, EE_add, EE_add, EE_mul, EE_mul, EE_world, EE_alphaH, EE_const]
    have := hC k hk
    have e2 : (sc.EW fun r f => sc.rho.E fun ρ => ind (sc.Acc r f ρ f)) = α := rfl
    rw [e2]; linarith
  have hpt : sc.EE (t + n) (fun r f => bsum (g r f) n) ≤ sc.EE (t + n) fun r f l =>
      Yv r f l + ((a * Real.log (2 * d / a) - 1) + n * H * ind (sc.Ev (Real.exp (-H)) r f l)) := by
    refine sc.EE_mono fun r f l hl => ?_
    have hs : sc.SigB r f n l ⊆ Icc 1 nn := fun k hk => by
      obtain ⟨x, h1, -, rfl⟩ := sc.SigB_names r f n l k hk
      have h2 := List.idxOf_lt_length_of_mem h1
      have h3 := sc.Lst_len hb r f l
      rw [hl] at h3
      simp only [rank, mem_Icc]; omega
    obtain ⟨p1, p2⟩ := c2 _ hs
    obtain ⟨p3, p4⟩ := sc.log_prodB hα hH (ind_nonneg (sc.Ev (Real.exp (-H)) r f l)) r f
      (sc.SigB r f n l) n l fun l' h1 h2 => by
        by_cases hE : sc.Ev (Real.exp (-H)) r f l
        · rw [ind_pos hE, sub_self, mul_zero, neg_nonneg]
          exact Real.log_nonpos (le_max_of_le_right (Real.exp_pos _).le)
            (max_le (sc.beta_le_one ..) (Real.exp_le_one_iff.2 (by linarith)))
        · have h3 : sc.betaR r f l' (sc.SigB r f n l) ≤ Real.exp (-H) := by
            obtain ⟨u, rfl⟩ := h1
            exact (sc.betaR_le r f n l' u).trans
              (le_of_not_ge fun h4 => hE ⟨l', List.suffix_append _ _, h2, h4⟩)
          rw [ind_neg hE, max_eq_right h3, Real.log_exp]; simp
    have p5 := sc.SigB_cost a r f n l
    have p6 := Real.log_le_sub_one_of_pos (mul_pos p1 p3)
    rw [Real.log_mul p1.ne' p3.ne'] at p6
    simp only [g, Yv, bsum_sub]
    linarith
  rw [EE_add, EE_add, EE_const, EE_mul] at hpt
  have : sc.prEv (Real.exp (-H)) (t + n) =
    sc.EE (t + n) fun r f l => ind (sc.Ev (Real.exp (-H)) r f l) := rfl
  rw [this]; linarith

lemma prEv_mono (ε : ℝ) {n N : ℕ} (h : n ≤ N) : sc.prEv ε n ≤ sc.prEv ε N :=
  sc.EE_extend h fun r f l' l _ => ind_mono fun ⟨u, h1, h2, h3⟩ =>
    ⟨u, h1.trans (List.suffix_append _ _), by simp; omega,
      h3.trans (sc.beta_mono r f u (inter_subset_left.trans (sc.Seen_sub r f l' l)))⟩
end Scheme
end PlainSigFloors
