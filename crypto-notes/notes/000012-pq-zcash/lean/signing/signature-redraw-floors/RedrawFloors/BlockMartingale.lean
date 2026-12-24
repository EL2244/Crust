import RedrawFloors.RedrawBasics
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma OfHist.append {β : Type} {r0 : R0} {l' : List (M × R)} {c : (X → Y) → β}
    (h : sc.OfHist r0 l' c) (l : List (M × R)) : sc.OfHist r0 (l ++ l') c :=
  fun f g H => h f g fun x hx => H x (sc.D_sub r0 f l' l hx)

lemma gen_hist (r0 : R0) (l : List (M × R)) :
    sc.OfHist r0 l fun f => ((sc.Gen r0).run f, (sc.Gen r0).calls f) := by
  have : sc.OfHist r0 [] fun f => ((sc.Gen r0).run f, (sc.Gen r0).calls f) := fun f g H => by
    have := (sc.Gen r0).congr (f := f) (g := g) fun x hx => H x (by simp [D, Lst, hx])
    simp [this]
  simpa using this.append sc l

lemma verT_hist (r0 : R0) (l : List (M × R)) : sc.OfHist r0 l (sc.verT r0) := fun f g H => by
  have := congrArg Prod.fst (sc.gen_hist r0 l f g H)
  funext ρ u
  simp only at this
  simp [verT, sk, pk, this]

/-- The newest run's view is part of the history. -/
lemma head_hist (r0 : R0) (ρ : M × R) (l : List (M × R)) :
    sc.OfHist r0 (ρ :: l) fun f => ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).calls f,
      sc.V r0 f ρ f, sc.Acc r0 f ρ f) := fun f g H => by
  have h0 := congrArg Prod.fst (sc.gen_hist r0 _ f g H)
  simp only at h0
  have hsk : sc.sk r0 g = sc.sk r0 f := by simp [sk, h0]
  have hpk : sc.pk r0 g = sc.pk r0 f := by simp [pk, h0]
  have h1 := (sc.Sign (sc.sk r0 f) ρ.1 ρ.2).congr (f := f) (g := g)
    fun x hx => H x (by simp [D, Lst, hx])
  have hT : sc.verT r0 g ρ g = sc.verT r0 f ρ f := by simp [verT, hsk, hpk, h1]
  have h2 := (sc.verT r0 f ρ f).congr (f := f) (g := g)
    fun x hx => H x (by simp [D, Seen, V, hx])
  simp [V, Acc, hT, hsk, h1, h2]

lemma LS_hist (r0 : R0) : ∀ l : List (M × R),
    sc.OfHist r0 l fun f => (sc.Lst r0 f l, sc.Seen r0 f l)
  | [] => fun f g H => by
      have := congrArg Prod.snd (sc.gen_hist r0 _ f g H)
      simp only at this
      simp [Lst, Seen, this]
  | ρ :: l => fun f g H => by
      have h1 := (LS_hist r0 l).append sc [ρ] f g H
      have h2 := sc.head_hist r0 ρ l f g H
      simp only [Prod.mk.injEq] at h1 h2
      simp [Lst, Seen, h1, h2]

lemma D_hist (r0 : R0) (l : List (M × R)) : sc.OfHist r0 l fun f => sc.D r0 f l := fun f g H => by
  have h1 := sc.LS_hist r0 l f g H
  simp only [Prod.mk.injEq] at h1
  simp [D, h1]

lemma all_hist (r0 : R0) (l : List (M × R)) {f g : X → Y} (H : ∀ x ∈ sc.D r0 f l, g x = f x) :
    sc.U r0 g l = sc.U r0 f l ∧ sc.rank r0 g l = sc.rank r0 f l ∧ sc.V r0 g = sc.V r0 f ∧
      sc.Acc r0 g = sc.Acc r0 f ∧ sc.EFresh r0 g l = sc.EFresh r0 f l := by
  have h1 := sc.LS_hist r0 l f g H
  have h2 : sc.D r0 g l = sc.D r0 f l := sc.D_hist r0 l f g H
  have h3 := sc.verT_hist r0 l f g H
  simp only [Prod.mk.injEq] at h1
  have h4 : sc.fresh r0 g l = sc.fresh r0 f l := by
    funext f' x
    simp only [fresh, h2]
    split_ifs with hx
    · exact H x hx
    · rfl
  refine ⟨by simp [U, h1, h2], ?_, ?_, ?_, ?_⟩
  · funext x; simp [rank, h1]
  · funext ρ u; simp [V, h3]
  · funext ρ u; simp [Acc, h3]
  · funext φ; simp [EFresh, h4]

theorem stopped_law : sc.FreshRunGivenHistory := by
  intro r0 l Φ hΦ
  rw [pi_stop sc.μ (fun f => sc.D r0 f l) (sc.D_hist r0 l)]
  congr 1; funext f
  unfold EFresh
  rw [Law.E_comm]
  congr 1; funext ρ; congr 1; funext f'
  rw [hΦ f _ fun x hx => by simp [hx]]
  rfl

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
      have a1 := (prodX_hist Sig n l).append sc [ρ] f g H
      have a2 := (sc.Xs_hist (e := e) hc hc' Sig l).append sc [ρ] f g H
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
        simp only [hZ.append sc l f g H, sc.prodX_hist hc hc' Sig n _ f g H])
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

theorem redraw_mean : sc.CondMeanAtMostOne := by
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
end Scheme
end PlainSigFloors
