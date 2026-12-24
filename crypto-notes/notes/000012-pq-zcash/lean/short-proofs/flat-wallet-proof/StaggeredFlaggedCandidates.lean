import StaggeredCountAndItems
import StaggeredPlanes

/-! For staggered_bound: flagged candidates and near pairs. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x : ι → F} {v : ι → R → F} {κ a t0 : ℕ} {O : Type} [Fintype O] (Kp : Submodule F[X] (PG F R) → O → Prop)

variable (x v κ) in
def Flag (π : PG F R) (ω k : ℕ) (o : O) : Prop := ∃ P, IsPl κ ω P ∧ π ∈ P ∧ Kp P o ∧
  ∃ S : Finset ι, Tr x S ∧ S.card = k ∧ ∀ s ∈ S, s ∉ Ag x v π ∧ OnP x v P s

lemma Pr_flag {π : PG F R} (r : Red π) {ω k : ℕ} {p : ℚ} (p0 : 0 ≤ p) (hk : 2 * ω + 1 - nrm κ π ≤ k)
    (hp : ∀ P, IsPl κ ω P → π ∈ P → Pr (Kp P) ≤ p) : Pr (Flag x v κ Kp π ω k) ≤
      p * (Fintype.card ι).choose (2 * ω + 1 - nrm κ π) / k.choose (2 * ω + 1 - nrm κ π) := by
  classical
  refine (markov (powersetCard (2 * ω + 1 - nrm κ π) (univ : Finset ι)) (fun _ => 1) (by simp)
    (fun S o => ∃ P, (IsPl κ ω P ∧ π ∈ P ∧ Tr x S ∧ ∀ s ∈ S, s ∉ Ag x v π ∧ OnP x v P s) ∧ Kp P o)
    (c := k.choose (2 * ω + 1 - nrm κ π)) (by exact_mod_cast Nat.choose_pos hk) _ ?_).trans
    (div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ p fun S hS => ?_).trans (by simp [mul_comm]))
      (by positivity))
  · rintro o ⟨P, a1, a2, a3, S, b1, rfl, b3⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_powersetCard, Nat.cast_le]
    exact card_le_card fun T h => let ⟨c, d⟩ := mem_powersetCard.1 h
      mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, d⟩, P, ⟨a1, a2, b1.mono c, fun s e => b3 s (c e)⟩, a3⟩
  · rw [one_mul]
    by_cases z : ∃ P, IsPl κ ω P ∧ π ∈ P ∧ Tr x S ∧ ∀ s ∈ S, s ∉ Ag x v π ∧ OnP x v P s
    · obtain ⟨P, a1, a2, a3, a4⟩ := z
      refine (Pr_mono fun o ⟨P', b, c⟩ => ?_).trans (hp P a1 a2)
      have := (mem_powersetCard.1 hS).2
      rwa [plane_unique a1 b.1 a2 b.2.1 r a3 (fun s e => ⟨(a4 s e).1, (a4 s e).2, (b.2.2.2 s e).2⟩) (by omega)]
    · rw [Pr_false fun _ ⟨P, b, _⟩ => z ⟨P, b⟩]; exact p0

open Classical in
theorem ups {om : ℕ} {low : ℕ → ℕ → Bool} {xx : ℕ → ℕ → ℕ → ℕ} {La : ℕ → ℕ → ℚ} {Lx : ℕ → ℕ → ℕ → ℚ}
    {w : ℕ → ℕ → ℚ} {p : ℕ → ℚ} {mu : ℚ} (hmu : 0 < mu) (w0 : ∀ σ u, 0 ≤ w σ u) (p0 : ∀ ω, 0 ≤ p ω)
    (L0 : ∀ k σ u, 0 ≤ Lx k σ u) (hLa : ClassBound x v κ a t0 La) (hLx : ClassX x v κ a t0 Lx)
    (hom : ∀ σ u σ' u', low σ u → low σ' u' → κ + σ + σ' < om)
    (hx : ∀ ω σ u, 0 < xx ω σ u → xx ω σ u + 2 * ω + u ≤ a)
    (hp : ∀ ω P π, IsPl κ ω P → π ∈ P → π ∈ Cand x v κ a t0 → Pr (Kp P) ≤ p ω) :
    ∃ bad : O → Prop, Pr bad ≤ sumP (Fintype.card ι) κ a t0 om low xx La Lx w p mu ∧
      ∀ o, ¬ bad o → ∀ Al : PG F R → Prop, (∀ π, Al π → low (nrm κ π) (uu x v a π)) →
      (∀ π π' ω P, Al π → Al π' → IsPl κ ω P → π ∈ P → π' ∈ P → (∀ c ∈ P, c ∈ satu (Submodule.span F[X] {π, π'})) →
        Kp P o ∧ nrm κ π ≤ ω ∧ nrm κ π' ≤ ω) →
      ∃ π0, ∑ π ∈ ((Cand x v κ a t0).filter Al).erase π0, w (nrm κ π) (uu x v a π) ≤ 2 * mu := by
  set Cd := Cand x v κ a t0
  have mC : ∀ π, π ∈ Cd ↔ _ := fun π => mem_Cand x v κ a t0 (π := π)
  have ex : ∀ π π' : PG F R, π ∈ Cd ∧ π' ∈ Cd ∧ π ≠ π' → _ := fun π π' h =>
    pl_ex (κ := κ) ((mC _).1 h.1).1.1.ne_zero fun c => h.2.2 (red_eq ((mC _).1 h.1).1 ((mC _).1 h.2.1).1 c)
  choose! dg Pl e1 e2 e3 e4 using ex
  let W : PG F R → ℚ := fun π => w (nrm κ π) (uu x v a π)
  let X' : ℕ → PG F R → ℕ := fun ω π => xx ω (nrm κ π) (uu x v a π)
  let Fl : ℕ × PG F R → O → Prop := fun j o => ((low (nrm κ j.2) (uu x v a j.2) ∧ nrm κ j.2 ≤ j.1) ∧ 0 < X' j.1 j.2) ∧
    Flag x v κ Kp j.2 j.1 (a + 1 - X' j.1 j.2 - nrm κ j.2 - uu x v a j.2) o
  let St : ℕ → PG F R → PG F R → Prop := fun ω π π' => (low (nrm κ π) (uu x v a π) ∧ nrm κ π ≤ ω) ∧
    (low (nrm κ π') (uu x v a π') ∧ nrm κ π' ≤ ω ∧ nrm κ π' + uu x v a π' ≤ nrm κ π + uu x v a π ∧
      X' ω π + ω ≤ κ + nrm κ π + nrm κ π') ∧
    ∃ S ∈ powersetCard (X' ω π) (univ : Finset ι), Tr x S ∧ S ⊆ Ag x v π ∧ S ⊆ Ag x v π'
  let Nr : PG F R × PG F R → O → Prop := fun j o => (j.1 ≠ j.2 ∧ St (dg j.1 j.2) j.1 j.2) ∧ Kp (Pl j.1 j.2) o
  have nB : ∀ ω k σ u, 0 ≤ nearB κ t0 low Lx w ω k σ u := fun ω k σ u =>
    sum_nonneg fun _ _ => mul_nonneg (L0 _ _ _) (by split_ifs; exacts [w0 _ _, le_rfl])
  have dom : ∀ π π', π ∈ Cd ∧ π' ∈ Cd ∧ π ≠ π' → ∀ S : Finset ι, Tr x S → S ⊆ Ag x v π → S ⊆ Ag x v π' → _ :=
    fun π π' h S a b c => plane_agree_card (e1 _ _ h) (e2 _ _ h) (e3 _ _ h) ((mC _).1 h.1).1 ((mC _).1 h.2.1).1
      (fun c => h.2.2 (red_eq ((mC _).1 h.1).1 ((mC _).1 h.2.1).1 c)) a b c
  have dom0 := fun π π' h => dom π π' h ∅ (by simp [Tr]) (by simp) (by simp)
  have P1 := (markov (range om ×ˢ Cd) (fun j => W j.2) (fun _ _ => w0 _ _) Fl hmu _ fun _ h => h).trans
    (div_le_div_of_nonneg_right (show _ ≤ ∑ ω ∈ range om, ∑ c ∈ cls t0, La c.1 c.2 *
      if (low c.1 c.2 ∧ c.1 ≤ ω) ∧ 0 < xx ω c.1 c.2 then w c.1 c.2 * (p ω * (Fintype.card ι).choose (2 * ω + 1 - c.1) /
        (a + 1 - xx ω c.1 c.2 - c.1 - c.2).choose (2 * ω + 1 - c.1)) else 0 by
      rw [sum_product]
      refine sum_le_sum fun ω _ => le_trans (sum_le_sum fun π hπ => ?_) (cand_sum x v κ a t0 hLa
        (fun σ u => if (low σ u ∧ σ ≤ ω) ∧ 0 < xx ω σ u then w σ u * (p ω * (Fintype.card ι).choose (2 * ω + 1 - σ) /
          (a + 1 - xx ω σ u - σ - u).choose (2 * ω + 1 - σ)) else 0) fun σ u => by
          have := w0 σ u; have := p0 ω; split_ifs <;> positivity)
      split_ifs with h
      · have := hx _ _ _ h.2
        exact mul_le_mul_of_nonneg_left ((Pr_mono fun _ e => e.2).trans (Pr_flag Kp ((mC _).1 hπ).1 (p0 ω)
          (show _ ≤ a + 1 - xx ω (nrm κ π) (uu x v a π) - nrm κ π - uu x v a π by omega) fun P a b => hp ω P π a b hπ)) (w0 _ _)
      · rw [Pr_false fun _ e => h e.1, mul_zero]) hmu.le)
  have cnt : ∀ ω, ∑ π ∈ Cd, ∑ π' ∈ Cd, (if St ω π π' then W π * W π' else 0) ≤ ∑ c ∈ cls t0,
      ((Fintype.card ι).choose (xx ω c.1 c.2) : ℚ) * (Lx (xx ω c.1 c.2) c.1 c.2 * if low c.1 c.2 ∧ c.1 ≤ ω then
        w c.1 c.2 * nearB κ t0 low Lx w ω (xx ω c.1 c.2) c.1 c.2 else 0) := fun ω => by
    let f : ℕ → ℕ → ℚ := fun σ u => if low σ u ∧ σ ≤ ω then w σ u * nearB κ t0 low Lx w ω (xx ω σ u) σ u else 0
    have f0 : ∀ σ u, 0 ≤ f σ u := fun σ u => by
      simp only [f]; split_ifs; exacts [mul_nonneg (w0 _ _) (nB _ _ _ _), le_rfl]
    refine le_trans (sum_le_sum (g := fun π => ∑ c ∈ cls t0, ∑ S ∈ powersetCard (xx ω c.1 c.2) (univ : Finset ι),
      if Tr x S ∧ S ⊆ Ag x v π then (if (nrm κ π, uu x v a π) = c then f (nrm κ π) (uu x v a π) else 0) else 0)
      fun π hπ => ?_) ?_
    · refine le_trans ?_ (single_le_sum (a := (nrm κ π, uu x v a π)) (fun _ _ => sum_nonneg fun _ _ => by
        split_ifs; exacts [f0 _ _, le_rfl, le_rfl]) (by
          have := ((mC _).1 hπ).2
          simp only [cls, mem_filter, mem_product, mem_range]; omega))
      let g : ℕ → ℕ → ℚ := fun σ u => if low σ u ∧ σ ≤ ω ∧ σ + u ≤ nrm κ π + uu x v a π ∧
        X' ω π + ω ≤ κ + nrm κ π + σ then w σ u else 0
      have g0 : ∀ σ u, 0 ≤ g σ u := fun σ u => by simp only [g]; split_ifs; exacts [w0 _ _, le_rfl]
      by_cases l : low (nrm κ π) (uu x v a π) ∧ nrm κ π ≤ ω
      swap
      · rw [sum_eq_zero fun π' _ => ite_eq_right fun e => l e.1]
        exact sum_nonneg fun _ _ => by split_ifs; exacts [f0 _ _, le_rfl, le_rfl]
      refine le_trans (sum_le_sum (g := fun π' => ∑ S ∈ powersetCard (X' ω π) (univ : Finset ι),
        if Tr x S ∧ S ⊆ Ag x v π then W π * (if Tr x S ∧ S ⊆ Ag x v π' then g (nrm κ π') (uu x v a π') else 0)
        else 0) fun π' _ => ?_) ?_
      · have nn : ∀ S ∈ powersetCard (X' ω π) (univ : Finset ι), 0 ≤ if Tr x S ∧ S ⊆ Ag x v π then
            W π * (if Tr x S ∧ S ⊆ Ag x v π' then g (nrm κ π') (uu x v a π') else 0) else 0 := fun S _ => by
          split_ifs; exacts [mul_nonneg (w0 _ _) (g0 _ _), by simp, le_rfl]
        by_cases h : St ω π π'
        · rw [ite_eq_left h]
          obtain ⟨-, h2, S, h3, h4, h5, h6⟩ := h
          refine le_trans ?_ (single_le_sum nn h3)
          rw [ite_eq_left ⟨h4, h5⟩, ite_eq_left ⟨h4, h6⟩, show g _ _ = W π' from ite_eq_left h2]
        · rw [ite_eq_right h]; exact sum_nonneg nn
      rw [sum_comm]
      refine sum_le_sum fun S hS => ?_
      have c := (mem_powersetCard.1 hS).2
      by_cases h : Tr x S ∧ S ⊆ Ag x v π
      · simp only [ite_eq_left h, ← mul_sum, ite_true, f, ite_eq_left l]
        refine mul_le_mul_of_nonneg_left ((cand_sumX hLx L0 S g g0 fun σ u e => ite_eq_right ?_).trans
          (le_of_eq (by rw [c]; rfl))) (w0 _ _)
        omega
      · simp only [ite_eq_right h, sum_const_zero, le_refl]
    rw [sum_comm]
    refine sum_le_sum fun c hc => ?_
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (Lx (xx ω c.1 c.2) c.1 c.2 * f c.1 c.2) fun S hS => ?_).trans (by simp [f])
    have k := (mem_powersetCard.1 hS).2
    refine (cand_sumX hLx L0 S (fun σ u => if (σ, u) = c then f σ u else 0) (fun σ u => by
      split_ifs; exacts [f0 _ _, le_rfl]) fun σ u e => ?_).trans (by simp [k, hc])
    split_ifs with h
    · subst h
      simp only [f, nearB] at k ⊢
      rw [sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), mul_zero]]; simp
    · rfl
  have P2 := (markov (Cd ×ˢ Cd) (fun j => W j.1 * W j.2) (fun _ _ => mul_nonneg (w0 _ _) (w0 _ _)) Nr
    (c := mu ^ 2 / 2) (by positivity) _ fun _ h => h).trans (div_le_div_of_nonneg_right (le_trans
      (show _ ≤ ∑ ω ∈ range om, p ω * ∑ π ∈ Cd, ∑ π' ∈ Cd, if St ω π π' then W π * W π' else 0 by
        simp only [← sum_product', mul_sum]
        rw [sum_product_right (range om)]
        refine sum_le_sum fun j hj => ?_
        have nn : ∀ ω ∈ range om, 0 ≤ p ω * if St ω j.1 j.2 then W j.1 * W j.2 else 0 := fun ω _ =>
          mul_nonneg (p0 _) (by split_ifs; exacts [mul_nonneg (w0 _ _) (w0 _ _), le_rfl])
        by_cases h : j.1 ≠ j.2 ∧ St (dg j.1 j.2) j.1 j.2
        · have m : j.1 ∈ Cd ∧ j.2 ∈ Cd ∧ j.1 ≠ j.2 := ⟨(mem_product.1 hj).1, (mem_product.1 hj).2, h.1⟩
          have := dom0 _ _ m
          have := hom _ _ _ _ h.2.1.1 h.2.2.1.1
          refine le_trans ?_ (single_le_sum nn (a := dg j.1 j.2) (mem_range.2 (by omega)))
          rw [ite_eq_left h.2, mul_comm]
          exact mul_le_mul_of_nonneg_right ((Pr_mono fun _ e => e.2).trans (hp _ _ _ (e1 _ _ m) (e2 _ _ m) m.1))
            (mul_nonneg (w0 _ _) (w0 _ _))
        · rw [Pr_false fun _ e => h e.1, mul_zero]; exact sum_nonneg nn)
      (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (cnt ω) (p0 ω))) (by positivity))
  refine ⟨_, (Pr_or P1 P2).trans (le_of_eq ?_), fun o b Al h1 h2 => ?_⟩
  · simp only [sumP, sum_div, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => sum_congr rfl fun c _ => ?_
    by_cases l : low c.1 c.2 ∧ c.1 ≤ ω <;> by_cases k : 0 < xx ω c.1 c.2 <;>
      simp only [l, k, and_self, and_true, and_false, ite_true, ite_false] <;> ring
  rw [not_or, not_le, not_le] at b
  let Fg : PG F R → Prop := fun π => ∃ ω ∈ range om, Fl (ω, π) o
  have near : ∀ π ∈ Cd, ∀ π' ∈ Cd, π ≠ π' → Al π → Al π' → ¬ Fg π →
      nrm κ π' + uu x v a π' ≤ nrm κ π + uu x v a π → Nr (π, π') o := fun π c π' c' n a1 a2 nf le => by
    have m : π ∈ Cd ∧ π' ∈ Cd ∧ π ≠ π' := ⟨c, c', n⟩
    obtain ⟨k1, k2, k3⟩ := h2 _ _ _ _ a1 a2 (e1 _ _ m) (e2 _ _ m) (e3 _ _ m) (e4 _ _ m)
    obtain ⟨T, t1, t2, t3⟩ := tr_sub (x := x) (Ag x v π')
    by_cases h : X' (dg π π') π ≤ (T ∩ Ag x v π).card
    · obtain ⟨S, s1, s2⟩ := exists_subset_card_eq h
      have s3 := s1.trans inter_subset_left
      have := dom _ _ m S (t2.mono s3) (s1.trans inter_subset_right) (s3.trans t1)
      exact ⟨⟨n, ⟨h1 _ a1, k2⟩, ⟨h1 _ a2, k3, le, s2 ▸ this⟩, S, mem_powersetCard.2 ⟨subset_univ _, s2⟩,
        t2.mono s3, s1.trans inter_subset_right, s3.trans t1⟩, k1⟩
    have := card_sdiff_add_card_inter T (Ag x v π)
    have u : uu x v a π' = a - T.card := t3 a
    obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := T \ Ag x v π)
      (n := a + 1 - X' (dg π π') π - nrm κ π - uu x v a π) (by omega)
    have := dom0 _ _ m
    have := hom _ _ _ _ (h1 _ a1) (h1 _ a2)
    refine absurd ⟨dg π π', mem_range.2 (by omega), ⟨⟨h1 _ a1, k2⟩, Nat.zero_lt_of_lt (not_le.1 h)⟩, _, e1 _ _ m,
      e2 _ _ m, k1, S, t2.mono (s1.trans sdiff_subset), s2, fun s e => ⟨(mem_sdiff.1 (s1 e)).2, ?_⟩⟩ nf
    have g := t1 (mem_sdiff.1 (s1 e)).1
    have z := red_eval_ne ((mC _).1 c').1 g
    exact ⟨(π'.1.eval (x s))⁻¹ • π', Submodule.smul_of_tower_mem _ _ (e3 _ _ m), by simp [z], fun i => by
      simp [← mem_Ag'.1 g, z]⟩
  have : Nonempty (PG F R) := ⟨0⟩
  have sb : ∑ i ∈ Cd.filter (fun π => Al π ∧ ¬ Fg π), ∑ j ∈ Cd.filter (fun π => Al π ∧ ¬ Fg π),
      (if Nr (i, j) o then W i * W j else 0) < mu ^ 2 / 2 := by
    rw [← sum_product']
    exact (sum_le_sum_of_subset_of_nonneg (product_subset_product (filter_subset _ _) (filter_subset _ _))
      fun j _ _ => by split_ifs; exacts [mul_nonneg (w0 _ _) (w0 _ _), le_rfl]).trans_lt (by convert b.2)
  obtain ⟨π0, h0⟩ := rest_sum (Cd.filter fun π => Al π ∧ ¬ Fg π) W hmu (fun _ => w0 _ _) (by
    refine lt_of_le_of_lt ?_ ((add_lt_add sb (sum_comm.le.trans_lt sb)).trans_le (le_of_eq (by ring)))
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i hi => le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg
      (erase_subset i _) fun j _ _ => by
        have : 0 ≤ W i * W j := mul_nonneg (w0 _ _) (w0 _ _)
        rw [mul_comm (W j)]; split_ifs <;> linarith)
    have : 0 ≤ W i * W j := mul_nonneg (w0 _ _) (w0 _ _)
    obtain ⟨n, hj⟩ := mem_erase.1 hj
    obtain ⟨i1, i2, i3⟩ := mem_filter.1 hi
    obtain ⟨j1, j2, j3⟩ := mem_filter.1 hj
    rw [mul_comm (W j)]
    rcases le_total (nrm κ j + uu x v a j) (nrm κ i + uu x v a i) with l | l
    · rw [ite_eq_left (near i i1 j j1 n.symm i2 j2 i3 l)]; split_ifs <;> linarith
    · rw [ite_eq_left (near j j1 i i1 n j2 i2 j3 l)]; split_ifs <;> linarith)
  refine ⟨π0, ?_⟩
  rw [← sum_filter_add_sum_filter_not _ Fg, two_mul]
  refine add_le_add (le_trans ?_ b.1.le) ((sum_le_sum_of_subset_of_nonneg (fun π h => ?_) fun _ _ _ => w0 _ _).trans
    h0.le)
  · rw [sum_product, sum_comm]
    have nn : ∀ π, ∀ ω ∈ range om, 0 ≤ @ite _ (Fl (ω, π) o) (propDecidable _) (W π) 0 := fun π ω _ => by
      split_ifs; exacts [w0 _ _, le_rfl]
    refine le_trans (sum_le_sum fun π h => ?_) (sum_le_sum_of_subset_of_nonneg ((filter_subset Fg _).trans
      ((erase_subset π0 _).trans (filter_subset Al _))) fun π _ _ => sum_nonneg (nn π))
    obtain ⟨ω, a1, a2⟩ := (mem_filter.1 h).2
    exact (ite_eq_left a2).ge.trans (single_le_sum (nn π) a1)
  · simp only [mem_filter, mem_erase] at h ⊢
    tauto
end SampledLists
#print axioms SampledLists.ups
