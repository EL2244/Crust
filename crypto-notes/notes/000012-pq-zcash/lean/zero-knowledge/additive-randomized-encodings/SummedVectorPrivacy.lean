import Mathlib
import InnerProductEncoding
import LeftoverHash
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Polynomial Finset
namespace ZeroErrorEncodings
variable {F V ι : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
abbrev Vec (ι V : Type*) [Fintype ι] := Fin (Fintype.card ι + 1) → V
/-- the whole multiset C (power sums and P_C are functions of it) -/
def ps (c : ι → F) : Multiset F := univ.val.map c
/-- the summed vector U: party 1 holds c on Sᶜ, party 2 on S -/
def sumU (S : Finset ι) (Xv G : V) (c : ι → F) (r : ι → V) : ℕ → V :=
  (payload (Fintype.card ι) G (Xv + (∑ e ∈ Sᶜ, c e) • G) + fun i => ∑ e ∈ Sᶜ, c e ^ i • r e)
    + fun i => ∑ e ∈ S, c e ^ i • r e
noncomputable def hyp (c : ι → F) (out : V) : Finset (Vec ι V) :=
  {U | ∑ i : Fin (Fintype.card ι + 1), (PC c).coeff i • U i = out}
noncomputable def realC (S : Finset ι) (Xv G : V) (D : Multiset F → Vec ι V → ℝ) (c : ι → F) : ℝ :=
  (∑ r : ι → V, D (ps c) fun i => sumU S Xv G c r i) / Fintype.card (ι → V)
noncomputable def simC (out : V) (D : Multiset F → Vec ι V → ℝ) (c : ι → F) : ℝ :=
  (∑ U ∈ hyp c out, D (ps c) U) / #(hyp c out)

lemma pair_fin (U : ℕ → V) (N) (q : F[X]) : pair N U q = ∑ i : Fin (N+1), q.coeff i • U i :=
  (Fin.sum_univ_eq_sum_range (fun i => q.coeff i • U i) (N+1)).symm

lemma sumU_eq (S : Finset ι) (Xv G : V) (c : ι → F) (r : ι → V) (i) :
    sumU S Xv G c r i = sumU S Xv G c 0 i + noise c r i := by
  simp [sumU, noise, add_assoc, sum_compl_add_sum]

/-- distinct elements: U is uniform on the affine hyperplane fixed by the output -/
theorem uniformU [Nonempty ι] (S : Finset ι) (β : F) (Xv G : V) (c : ι → F)
    (hc : Function.Injective c) (hB : ∑ e ∈ S, c e = -β) (f : Vec ι V → ℝ) :
    ∑ r : ι → V, f (fun i => sumU S Xv G c r i) = ∑ U ∈ hyp c (Xv + β • G), f U := by
  refine sum_nbij (fun r (i : Fin _) => sumU S Xv G c r i) ?_ ?_ ?_ fun _ _ => rfl
  · intro r _
    simp only [hyp, mem_filter, mem_univ, true_and]
    rw [← pair_fin]; exact correct c S β hB Xv G r
  · intro r _ r' _ h
    refine (spans c hc _ (kills c r')).unique (fun i hi => ?_) fun _ _ => rfl
    have := congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
    simp only at this
    rw [sumU_eq, sumU_eq S Xv G c r'] at this; exact add_left_cancel this
  · intro U hU
    simp only [hyp, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hU
    obtain ⟨r, hr, -⟩ := spans c hc
      (fun i => (if h : i < Fintype.card ι + 1 then U ⟨i, h⟩ else 0) - sumU S Xv G c 0 i) (by
        have := correct c S β hB Xv G 0
        rw [pair_fin] at this ⊢
        simp only [Fin.is_lt, dif_pos, smul_sub, sum_sub_distrib, Fin.eta, hU]
        exact sub_eq_zero.2 this.symm)
    refine ⟨r, by simp, funext fun i => ?_⟩
    simp only
    rw [sumU_eq, hr i (Nat.lt_succ_iff.1 i.2), dif_pos i.2]; simp

lemma avg01 {A : Type*} (s : Finset A) (f : A → ℝ) (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (∑ a ∈ s, f a) / #s ∧ (∑ a ∈ s, f a) / #s ≤ 1 :=
  ⟨div_nonneg (sum_nonneg fun a _ => (h a).1) (by positivity),
   div_le_one_of_le₀ (by simpa using sum_le_card_nsmul s f 1 fun a _ => (h a).2) (by positivity)⟩

/-- End to end: every [0,1]-distinguisher D on (multiset C, U) has advantage at most
C(|ι|,2)/|F| + (1/2) sqrt((|F|-1)/C(|ι|,|S|)) between the real sum and a simulator given only X+βG. -/
theorem privacy (S : Finset ι) (hS : S.Nonempty) (β : F) (Xv G : V)
    (D : Multiset F → Vec ι V → ℝ) (hD : ∀ a U, 0 ≤ D a U ∧ D a U ≤ 1) :
    |(∑ c with ∑ e ∈ S, c e = -β, realC S Xv G D c) / #{c : ι → F | ∑ e ∈ S, c e = -β}
      - (∑ c, simC (Xv + β • G) D c) / Fintype.card (ι → F)|
    ≤ (Fintype.card ι).choose 2 / Fintype.card F
      + √((Fintype.card F - 1) / (Fintype.card ι).choose #S) / 2 := by
  have : Nonempty ι := ⟨hS.choose⟩
  set h := simC (Xv + β • G) D with hh
  set ρ := realC S Xv G D with hρ
  have h01 : ∀ c, 0 ≤ h c ∧ h c ≤ 1 := fun c => avg01 _ _ (hD _)
  have r01 : ∀ c, 0 ≤ ρ c ∧ ρ c ≤ 1 := fun c => avg01 univ _ fun _ => hD _ _
  have heq : ∀ c, Function.Injective c → ∑ e ∈ S, c e = -β → ρ c = h c := by
    intro c hc hB
    have := uniformU S β Xv G c hc hB fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at this
    rw [hρ, hh, realC, simC, this, uniformU S β Xv G c hc hB]
  have hsym : ∀ (σ : Equiv.Perm ι) c, h (c ∘ σ) = h c := by
    intro σ c
    have e1 : ps (c ∘ σ) = ps c := by
      rw [ps, ← Multiset.map_map, Multiset.map_univ_val_equiv, ps]
    have e2 : PC (c ∘ σ) = PC c := Equiv.prod_comp σ fun e => X - C (c e)
    simp only [hh, simC, hyp, e1, e2]
  have K := fun (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) => abs_le.1 (sym_lhl S hS (-β)
    (fun c => if Function.Injective c then h c else t)
    (fun c => by split_ifs; exacts [(h01 c).1, t0]) (fun c => by split_ifs; exacts [(h01 c).2, t1])
    (fun σ c => by simp only [hsym, Equiv.injective_comp]))
  have K0 := (K 0 le_rfl zero_le_one).1
  have K1 := (K 1 zero_le_one le_rfl).2
  have B : (#{c : ι → F | ¬ Function.Injective c} : ℝ)
      = ∑ c : ι → F, if ¬ Function.Injective c then 1 else 0 := by rw [sum_boole]
  have a0 : ∑ c with ∑ e ∈ S, c e = -β, (if Function.Injective c then h c else 0)
      ≤ ∑ c with ∑ e ∈ S, c e = -β, ρ c := sum_le_sum fun c hc => by
    split_ifs with hi; exacts [(heq c hi (mem_filter.1 hc).2).ge, (r01 c).1]
  have a1 : ∑ c with ∑ e ∈ S, c e = -β, ρ c
      ≤ ∑ c with ∑ e ∈ S, c e = -β, (if Function.Injective c then h c else 1) :=
    sum_le_sum fun c hc => by
      split_ifs with hi; exacts [(heq c hi (mem_filter.1 hc).2).le, (r01 c).2]
  have b0 : ∑ c, h c ≤ ∑ c, (if Function.Injective c then h c else 0)
      + #{c : ι → F | ¬ Function.Injective c} := by
    rw [B, ← sum_add_distrib]
    exact sum_le_sum fun c _ => by by_cases hi : Function.Injective c <;> simp [hi, h01 c]
  have b1 : ∑ c, (if Function.Injective c then h c else 1) ≤ ∑ c, h c
      + #{c : ι → F | ¬ Function.Injective c} := by
    rw [B, ← sum_add_distrib]
    exact sum_le_sum fun c _ => by by_cases hi : Function.Injective c <;> simp [hi, h01 c]
  have p0 : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have O0 : (0:ℝ) < Fintype.card (ι → F) := by exact_mod_cast Fintype.card_pos
  have U : (Fintype.card F : ℝ) * #{c : ι → F | ∑ e ∈ S, c e = -β} = Fintype.card (ι → F) := by
    exact_mod_cast uniform S hS (-β)
  have Co : (#{c : ι → F | ¬ Function.Injective c} : ℝ)
      ≤ Fintype.card (ι → F) * ((Fintype.card ι).choose 2 / Fintype.card F) := by
    rw [← mul_div_assoc, le_div_iff₀' p0, mul_comm (Fintype.card (ι → F) : ℝ)]
    exact_mod_cast collide
  rw [← mul_div_mul_left _ _ p0.ne', U, ← sub_div, abs_div, abs_of_pos O0, div_le_iff₀' O0,
    mul_add, abs_le]
  have := mul_le_mul_of_nonneg_left a0 p0.le
  have := mul_le_mul_of_nonneg_left a1 p0.le
  constructor <;> linarith

/-- the simulator is a probability distribution: the hyperplane is never empty -/
theorem hyp_nonempty (c : ι → F) (out : V) : (hyp c out).Nonempty := by
  refine ⟨Pi.single (Fin.last _) out, ?_⟩
  have := (PC_monic c).coeff_natDegree
  rw [PC_deg] at this
  simp [hyp, Pi.single_apply, this]

/-- At q = 2^145, D = 407 and b = 203 the advantage is at most 2^-128. -/
theorem privacy_128 (hF : Fintype.card F = 2 ^ 145) (hι : Fintype.card ι = 407) (S : Finset ι) (hS : #S = 203)
    (β : F) (Xv G : V) (D : Multiset F → Vec ι V → ℝ) (hD : ∀ a U, 0 ≤ D a U ∧ D a U ≤ 1) :
    |(∑ c with ∑ e ∈ S, c e = -β, realC S Xv G D c) / #{c : ι → F | ∑ e ∈ S, c e = -β}
      - (∑ c, simC (Xv + β • G) D c) / Fintype.card (ι → F)| ≤ 1 / 2 ^ 128 := by
  refine (privacy S (card_pos.1 (by omega)) β Xv G D hD).trans ?_
  have h1 : (2 : ℝ) ^ 402 ≤ (Nat.choose 407 203 : ℕ) := by
    have : 2 ^ 402 ≤ Nat.choose 407 203 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel
    exact_mod_cast this
  have h2 : √(((2 : ℝ) ^ 145 - 1) / (Nat.choose 407 203 : ℕ)) ≤ 71 / 100 / 2 ^ 128 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1).trans ?_⟩
    rw [show (402 : ℕ) = 201 + 201 from rfl, pow_add]; norm_num
  rw [hF, hι, hS, show Nat.choose 407 2 = 82621 by rw [Nat.choose_two_right]]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right h2 zero_le_two)).trans ?_
  norm_num

example : Nat.card (GaloisField 2 145) = 2 ^ 145 := GaloisField.card 2 145 (by norm_num)

open Classical in
/-- The evaluator's test after a repeated root x: pair U with P_C / (Y - x) and compare with G. -/
noncomputable def leakTest (G : V) (a : Multiset F) (U : Vec ι V) : ℝ :=
  if ∃ x ∈ a, x ∈ a.erase x ∧
    ∑ i : Fin (Fintype.card ι + 1), (((a.erase x).map fun t => X - C t).prod).coeff i • U i = G then 1 else 0

lemma pair_repeat (S : Finset ι) (Xv G : V) (c : ι → F) (r : ι → V) (x : F) (h1 : x ∈ ps c)
    (h2 : x ∈ (ps c).erase x) :
    pair (Fintype.card ι) (sumU S Xv G c r) (((ps c).erase x).map fun t => X - C t).prod = G := by
  set q := (((ps c).erase x).map fun t => X - C t).prod with hq
  have cd : (ps c).card = Fintype.card ι := by simp [ps]
  have pos : 0 < Fintype.card ι := cd ▸ Multiset.card_pos_iff_exists_mem.2 ⟨x, h1⟩
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
  have dg : q.natDegree = M := by
    rw [hq, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_erase_of_mem h1, cd, hM]; rfl
  have mo : q.coeff M = 1 := dg ▸ (monic_multiset_prod_of_monic _ _ fun t _ => monic_X_sub_C t).coeff_natDegree
  have ev : ∀ e, q.eval (c e) = 0 := fun e => by
    have : c e ∈ (ps c).erase x := by
      by_cases h : c e = x
      · exact h ▸ h2
      · exact (Multiset.mem_erase_of_ne h).2 (by simp [ps])
    rw [hq, eval_multiset_prod]
    exact Multiset.prod_eq_zero (by simp only [Multiset.map_map, Multiset.mem_map]; exact ⟨_, this, by simp⟩)
  have : sumU S Xv G c r = payload (Fintype.card ι) G (Xv + (∑ e ∈ Sᶜ, c e) • G) + noise c r := by
    funext i; simp [sumU, noise, add_assoc, sum_compl_add_sum]
  rw [this, pair_add, pair_noise _ _ _ _ (by omega)]
  simp only [ev, zero_smul, sum_const_zero, add_zero, pair, LinearMap.coe_mk, AddHom.coe_mk, hM, sum_range_succ,
    mo, coeff_eq_zero_of_natDegree_lt (show q.natDegree < M + 1 by omega), payload]
  rw [sum_eq_zero]
  · simp
  · intro i hi
    have := mem_range.1 hi
    rw [if_neg (by omega), if_neg (by omega), smul_zero]

/-- The collision term is needed: a repeated root shows G. The test accepts every real view with input G
and a repeated root, and no real view with another G'. -/
theorem collision_leak (S : Finset ι) (Xv Xv' G G' : V) (hG : G' ≠ G) (c : ι → F) :
    (¬ Function.Injective c → realC S Xv G (leakTest G) c = 1) ∧ realC S Xv' G' (leakTest G) c = 0 := by
  constructor
  · intro hc
    have : ¬ (ps c).Nodup := fun h => hc fun a b e =>
      Multiset.inj_on_of_nodup_map h a (by simp) b (by simp) e
    obtain ⟨x, hx⟩ : ∃ x, 1 < (ps c).count x := by simpa [Multiset.nodup_iff_count_le_one] using this
    have h1 : x ∈ ps c := Multiset.count_pos.1 (by omega)
    have h2 : x ∈ (ps c).erase x := Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega)
    have : ∀ r, leakTest G (ps c) (fun i : Fin (Fintype.card ι + 1) => sumU S Xv G c r i) = 1 := fun r =>
      if_pos ⟨x, h1, h2, by rw [← pair_fin, pair_repeat S Xv G c r x h1 h2]⟩
    simp [realC, this]
  · have : ∀ r, leakTest G (ps c) (fun i : Fin (Fintype.card ι + 1) => sumU S Xv' G' c r i) = 0 := fun r =>
      if_neg fun ⟨x, h1, h2, h3⟩ => hG (by rw [← h3, ← pair_fin, pair_repeat S Xv' G' c r x h1 h2])
    simp [realC, this]

/-- The second term is needed: if party 2 has one root, the test whether -β is a root has advantage at
least 1 - D/q. -/
theorem single_root_leak (s : ι) (β : F) (Xv G : V) :
    let D : Multiset F → Vec ι V → ℝ := fun a _ => if -β ∈ a then 1 else 0
    1 - (Fintype.card ι : ℝ) / Fintype.card F ≤
      (∑ c with ∑ e ∈ {s}, c e = -β, realC {s} Xv G D c) / #{c : ι → F | ∑ e ∈ {s}, c e = -β}
      - (∑ c, simC (Xv + β • G) D c) / Fintype.card (ι → F) := by
  intro D
  have p0 : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have O0 : (0:ℝ) < Fintype.card (ι → F) := by exact_mod_cast Fintype.card_pos
  have U : ∀ e, (Fintype.card F : ℝ) * #{c : ι → F | ∑ e ∈ {e}, c e = -β} = Fintype.card (ι → F) := fun e => by
    exact_mod_cast uniform {e} (by simp) (-β)
  have h1 : ∑ c with ∑ e ∈ {s}, c e = -β, realC {s} Xv G D c = #{c : ι → F | ∑ e ∈ {s}, c e = -β} := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun c hc => ?_
    have : -β ∈ ps c := by rw [← (mem_filter.1 hc).2]; simp [ps]
    simp [realC, D, this]
  have n0 : (#{c : ι → F | ∑ e ∈ {s}, c e = -β} : ℝ) ≠ 0 := fun h => by
    have := U s; rw [h, mul_zero] at this; exact O0.ne this
  have h2 : ∑ c, simC (Xv + β • G) D c ≤ ∑ e : ι, (#{c : ι → F | ∑ e ∈ {e}, c e = -β} : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    by_cases h : -β ∈ ps c
    · obtain ⟨e, he⟩ : ∃ e, c e = -β := by simpa [ps] using h
      refine (avg01 _ _ fun _ => by simp only [D]; split_ifs <;> simp).2.trans ?_
      refine le_trans (by simp [he]) (single_le_sum (a := e) (fun _ _ => Nat.cast_nonneg _) (mem_univ e))
    · simp only [simC, D, h, if_false, sum_const_zero, zero_div]; positivity
  have h3 : ∑ e : ι, (#{c : ι → F | ∑ e ∈ {e}, c e = -β} : ℝ)
      = Fintype.card ι / Fintype.card F * Fintype.card (ι → F) := by
    rw [sum_congr rfl fun e _ => eq_div_of_mul_eq p0.ne' ((mul_comm _ _).trans (U e))]
    simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [h1, div_self n0]
  have := (div_le_iff₀ O0).2 (h2.trans_eq h3)
  linarith
end ZeroErrorEncodings
#print axioms ZeroErrorEncodings.uniformU
#print axioms ZeroErrorEncodings.privacy
#print axioms ZeroErrorEncodings.hyp_nonempty
#print axioms ZeroErrorEncodings.privacy_128
#print axioms ZeroErrorEncodings.collision_leak
#print axioms ZeroErrorEncodings.single_root_leak
