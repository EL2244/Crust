import Unforgeability
import WalletSets
import Mathlib.Analysis.SpecialFunctions.Exp
open Finset SiblingCounting
namespace Walk
variable {α : Type} {N q : ℕ}

/-- every node on the path of D is a selector node or lies on one of the paths P i -/
def Revealed (h w : ℕ) (P : Fin q → Fin N → α) (D : Fin N → α) : Prop :=
  ∀ t ≤ N, t < h ∨ ∃ i t', addr h w t' (P i) = addr h w t D

/-- the event of Corollary 2, in terms of nodes, is the one that the cover bound counts -/
theorem revealed_eq (a h n w q : ℕ) (D : Fin (h + n) → Fin a) :
    pr (fun P : Fin q → Fin (h + n) → Fin a => Revealed h w P D)
      = coverProb a (a ^ h) q n w id n (finFunctionFinEquiv (pre h D)) (rest h D) := by
  classical
  let e : (Fin q → Fin (h + n) → Fin a) ≃ (Fin q → Fin (a ^ h)) × (Fin q → Fin n → Fin a) :=
    (Equiv.piCongrRight fun _ => (Fin.appendEquiv h n).symm.trans (finFunctionFinEquiv.prodCongr (.refl _))).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  unfold pr coverProb
  rw [Fintype.card_congr e, cnt_eq]
  congr 2
  refine card_equiv e fun P => ?_
  simp only [mem_filter, mem_univ, true_and]
  have key : ∀ k i, (∃ t', addr h w t' (P i) = addr h w (h + k) D) ↔
      (e P).1 i = finFunctionFinEquiv (pre h D) ∧ Match (rest h D) w k ((e P).2 i) := fun k i => by
    refine Iff.trans ⟨?_, fun c => ⟨_, c⟩⟩ ((addr_eq_iff h w k D (P i)).trans ?_)
    · rintro ⟨t', c⟩
      obtain rfl : t' = h + k := congrArg Prod.fst c
      exact c
    · exact and_congr finFunctionFinEquiv.injective.eq_iff.symm Iff.rfl
  constructor
  · intro c k hk
    obtain ⟨i, hi⟩ := (c (h + k) (by omega)).resolve_left (by omega)
    exact ⟨i, (key k i).1 hi⟩
  · intro c t ht
    rcases Nat.lt_or_ge t h with l | l
    · exact Or.inl l
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨i, hi⟩ := c k (by omega)
      exact Or.inr ⟨i, (key k i).2 hi⟩

/-- a uniform digest: g bits that must be zero, and digits with a covered path -/
lemma grind {Ω Δ : Type} [Fintype Ω] [Fintype Δ] [Nonempty Δ] (G : ℕ) [NeZero G] (p : Ω → Δ → Prop) (ε : ℝ)
    (h : ∀ D, pr (fun P => p P D) ≤ ε) : pr (fun s : Fin G × Δ × Ω => s.1 = 0 ∧ p s.2.2 s.2.1) ≤ ε / G := by
  have hG : (0:ℝ) < G := by exact_mod_cast NeZero.pos G
  have hΔ : (0:ℝ) < Fintype.card Δ := by exact_mod_cast Fintype.card_pos
  have e : cnt (fun s : Fin G × Δ × Ω => s.1 = 0 ∧ p s.2.2 s.2.1) = ∑ D, cnt fun P => p P D := by
    rw [cnt_prod, sum_eq_single 0 (fun b _ hb => by simp [cnt, hb]) (by simp), cnt_prod]; simp
  have : ∑ D, pr (fun P => p P D) ≤ Fintype.card Δ * ε := by
    simpa using sum_le_sum (s := univ) fun D _ => h D
  unfold pr at this ⊢
  rw [← sum_div] at this
  rw [e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; push_cast
  calc _ = (∑ D, (cnt fun P => p P D : ℝ)) / Fintype.card Ω / Fintype.card Δ / G := by
        rw [div_div, div_div]; congr 1; ring
    _ ≤ _ := by gcongr; rwa [div_le_iff₀ hΔ, mul_comm]

lemma covered_le (a h n w q G : ℕ) [NeZero a] [NeZero G] (ε : ℝ) (hc : ∀ b y, coverProb a (a ^ h) q n w id n b y ≤ ε) :
    pr (fun s : Fin G × (Fin (h + n) → Fin a) × (Fin q → Fin (h + n) → Fin a) =>
      s.1 = 0 ∧ Revealed h w s.2.2 s.2.1) ≤ ε / G :=
  grind G (Revealed h w) ε fun D => (revealed_eq a h n w q D).le.trans (hc _ _)

/-- Corollary 2 at the main parameters: after 2^12 signatures, a uniform digest has its 12 zero bits and a covered
path with probability at most 2^-159 -/
theorem main_covered : pr (fun s : Fin 4096 × (Fin (4 + 91) → Fin 4) × (Fin 4096 → Fin (4 + 91) → Fin 4) =>
    s.1 = 0 ∧ Revealed 4 4 s.2.2 s.2.1) ≤ 1 / 2 ^ 159 :=
  (covered_le 4 4 91 4 4096 4096 _ wallet_q12).trans (by norm_num)

/-- a lower bound: each node escapes q paths with probability at most (1 - a^-(h+w))^q -/
theorem revealed_ge [Fintype α] [DecidableEq α] [Nonempty α] (h w q : ℕ) (D : Fin N → α) :
    1 - (N + 1) * (1 - (Fintype.card α : ℝ)⁻¹ ^ (h + w)) ^ q ≤ pr fun P : Fin q → Fin N → α => Revealed h w P D := by
  classical
  set p : ℝ := (Fintype.card α : ℝ)⁻¹ with hp
  have a1 : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := inv_le_one_of_one_le₀ a1
  have one : ∀ t, ((univ.filter fun s : Fin N → α => addr h w t s ≠ addr h w t D).card : ℝ)
      ≤ (1 - p ^ (h + w)) * Fintype.card (Fin N → α) := fun t => by
    let A : Finset (Fin N) := univ.filter fun c => c.val < t ∧ (c.val < h ∨ t - w ≤ c.val)
    have hA : A.card ≤ h + w := by
      refine (card_le_card_of_injOn (t := range h ∪ Ico (t - w) t) Fin.val (fun c hc => ?_)
        Fin.val_injective.injOn).trans ((card_union_le _ _).trans (by simp; omega))
      have := (mem_filter.1 (mem_coe.1 hc)).2
      simp only [coe_union, coe_range, coe_Ico, Set.mem_union, Set.mem_Iio, Set.mem_Ico]; omega
    have s := sum_M D (fun _ => 1) A fun _ _ _ _ => rfl
    simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at s
    have b : ((univ.filter fun s : Fin N → α => addr h w t s ≠ addr h w t D).card : ℝ) ≤ ∑ s, (1 - M D A s) := by
      rw [card_filter]; push_cast
      refine sum_le_sum fun s _ => ?_
      split_ifs with c
      · rw [M, if_neg, sub_zero]
        refine fun k => c (Prod.ext rfl (funext fun x => ?_))
        simp only [addr]
        split_ifs with y
        · rw [k x (mem_filter.2 ⟨mem_univ _, y⟩)]
        · rfl
      · exact sub_nonneg.2 (M_le_one _ _ _)
    rw [sum_sub_distrib, s, sum_const, card_univ, nsmul_eq_mul, mul_one] at b
    have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p0 p1 hA) (Nat.cast_nonneg (Fintype.card (Fin N → α)))
    linarith
  have pos : (0:ℝ) < Fintype.card (Fin q → Fin N → α) := by exact_mod_cast Fintype.card_pos
  have c1 : (univ.filter fun P : Fin q → Fin N → α => ¬ Revealed h w P D) ⊆ (range (N + 1)).biUnion fun t =>
      Fintype.piFinset fun _ => univ.filter fun s : Fin N → α => addr h w t s ≠ addr h w t D := fun P hP => by
    have := (mem_filter.1 hP).2
    simp only [Revealed, not_forall, not_or, not_exists] at this
    obtain ⟨t, ht, _, c⟩ := this
    exact mem_biUnion.2 ⟨t, mem_range.2 (by omega), Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, c i t⟩⟩
  have c2 : ((univ.filter fun P : Fin q → Fin N → α => ¬ Revealed h w P D).card : ℝ)
      ≤ (N + 1) * (1 - p ^ (h + w)) ^ q * Fintype.card (Fin q → Fin N → α) := by
    refine (Nat.cast_le.2 ((card_le_card c1).trans card_biUnion_le)).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ (((1 - p ^ (h + w)) * Fintype.card (Fin N → α)) ^ q) fun t _ => ?_).trans (le_of_eq ?_)
    · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]; push_cast
      exact pow_le_pow_left₀ (by positivity) (one t) q
    · rw [Fintype.card_fun (α := Fin q), mul_pow]; simp [mul_assoc]
  have c3 := card_filter_add_card_filter_not (s := univ) fun P : Fin q → Fin N → α => Revealed h w P D
  rw [pr, cnt_eq, le_div_iff₀ pos]
  have c4 := congrArg (Nat.cast (R := ℝ)) c3
  rw [card_univ] at c4; push_cast at c4
  linarith

lemma worn_value (q : ℕ) (hq : (q:ℝ) = 2 ^ 20) : 96 * (1 - (4:ℝ)⁻¹ ^ 8) ^ q ≤ 1 / 2 ^ 16 := by
  have a : (1 - (4:ℝ)⁻¹ ^ 8) ^ q ≤ Real.exp (-(1 / 2 ^ 16)) ^ q := by
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    linarith [Real.add_one_le_exp (-(1 / 2 ^ 16))]
  rw [← Real.exp_nat_mul, hq, show (2:ℝ) ^ 20 * -(1 / 2 ^ 16) = -16 by norm_num, Real.exp_neg] at a
  have b := Real.sum_le_exp_of_nonneg (x := 16) (by norm_num) 20
  have c : (96 * 2 ^ 16 : ℝ) ≤ Real.exp 16 := le_trans (by norm_num [sum_range_succ, Nat.factorial]) b
  linarith [a.trans (inv_anti₀ (by positivity) c)]

/-- past the budget: after 2^20 signatures at the main parameters, almost every path is covered -/
theorem main_worn (q : ℕ) (hq : q = 2 ^ 20) (D : Fin 95 → Fin 4) :
    1 - 1 / 2 ^ 16 ≤ pr fun P : Fin q → Fin 95 → Fin 4 => Revealed 4 4 P D := by
  refine le_trans ?_ (revealed_ge 4 4 q D)
  have := worn_value q (by exact_mod_cast hq)
  rw [Fintype.card_fin]; push_cast; linarith

#print axioms main_covered
#print axioms main_worn
end Walk
