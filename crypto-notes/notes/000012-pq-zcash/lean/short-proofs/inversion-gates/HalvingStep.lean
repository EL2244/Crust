import Mathlib
set_option linter.unusedSectionVars false
open Finset
namespace GateProtocolRounds

open Polynomial

/-! ## Halving step -/
section Halve
variable {K : Type*} {ι : Type*} [Fintype ι]

def ip [CommRing K] (A B : ι → K) : K := ∑ i, A i * B i

/-- err' = d0 + r err + r^2 d2. -/
theorem halve_err [CommRing K] (Alo Ahi Blo Bhi : ι → K) (v c0 c2 r : K) :
    (c0 + r * v + r ^ 2 * c2)
        - ip (fun i => Alo i + r * Ahi i) (fun i => r * Blo i + Bhi i)
      = (c0 - ip Alo Bhi) + r * (v - (ip Alo Blo + ip Ahi Bhi)) + r ^ 2 * (c2 - ip Ahi Blo) := by
  have : ip (fun i => Alo i + r * Ahi i) (fun i => r * Blo i + Bhi i)
      = ip Alo Bhi + r * (ip Alo Blo + ip Ahi Bhi) + r ^ 2 * ip Ahi Blo := by
    simp only [ip, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem roots_count [Field K] [Fintype K] [DecidableEq K] (p : K[X]) (hp : p ≠ 0) (d : ℕ)
    (hd : p.natDegree ≤ d) : (univ.filter fun r => p.eval r = 0).card ≤ d := by
  calc _ ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card; intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr
        simp [hp, hr]
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ d := hd

theorem quad_count [Field K] [Fintype K] [DecidableEq K] (d0 e d2 : K) (he : e ≠ 0) :
    (univ.filter fun r => d0 + r * e + r ^ 2 * d2 = 0).card ≤ 2 := by
  have h := roots_count (C d2 * X ^ 2 + C e * X + C d0) (by
    intro h; have := congrArg (fun p => coeff p 1) h
    simp [coeff_C] at this; exact he this) 2 natDegree_quadratic_le
  refine le_trans (le_of_eq ?_) h
  congr 1; ext r; simp only [mem_filter, mem_univ, true_and, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  constructor <;> intro h <;> linear_combination h

/-- One halving round: a false claim becomes true for at most 2 challenges, whatever c0, c2. -/
theorem halve_round [Field K] [Fintype K] [DecidableEq K] (Alo Ahi Blo Bhi : ι → K) (v c0 c2 : K)
    (hv : v ≠ ip Alo Blo + ip Ahi Bhi) :
    (univ.filter fun r => c0 + r * v + r ^ 2 * c2
        = ip (fun i => Alo i + r * Ahi i) (fun i => r * Blo i + Bhi i)).card ≤ 2 := by
  refine le_trans (le_of_eq ?_) (quad_count (c0 - ip Alo Bhi) _ (c2 - ip Ahi Blo) (sub_ne_zero.2 hv))
  congr 1; ext r; simp only [mem_filter, mem_univ, true_and]
  rw [← halve_err, sub_eq_zero]

/-- Term index of n halving rounds. -/
abbrev Tm (n : ℕ) := Fin n → Bool

/-- the claim <A,B> over (term, inner index) -/
def ipT [CommRing K] {n : ℕ} (A B : Tm n → ι → K) : K := ∑ m, ip (A m) (B m)

def foldA {α : Type*} [CommRing K] {n : ℕ} (r : K) (A : Tm (n+1) → α → K) : Tm n → α → K :=
  fun m i => A (Fin.cons false m) i + r * A (Fin.cons true m) i
def foldB {α : Type*} [CommRing K] {n : ℕ} (r : K) (B : Tm (n+1) → α → K) : Tm n → α → K :=
  fun m i => r * B (Fin.cons false m) i + B (Fin.cons true m) i

theorem sum_cons {M α : Type*} [AddCommMonoid M] [Fintype α] {n : ℕ} (f : (Fin (n+1) → α) → M) :
    ∑ m, f m = ∑ a : α, ∑ m : Fin n → α, f (Fin.cons a m) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ (fun x => rfl)).symm

theorem ipT_eq [CommRing K] {n : ℕ} (A B : Tm n → ι → K) :
    ipT A B = ip (fun x : Tm n × ι => A x.1 x.2) (fun x => B x.1 x.2) := by
  simp [ipT, ip, Fintype.sum_prod_type]

theorem ipT_split [CommRing K] {n : ℕ} (A B : Tm (n+1) → ι → K) :
    ipT A B = ipT (fun m => A (Fin.cons false m)) (fun m => B (Fin.cons false m))
      + ipT (fun m => A (Fin.cons true m)) (fun m => B (Fin.cons true m)) := by
  simp only [ipT]; rw [sum_cons]; simp [add_comm]

theorem ipT_zero [CommRing K] (A B : Tm 0 → ι → K) : ipT A B = ip (A Fin.elim0) (B Fin.elim0) :=
  Fintype.sum_subsingleton _ _

/-- Adaptive prover for n rounds: (c0,c2), then a continuation for each challenge. -/
inductive Strat (K : Type*) : ℕ → Type _
  | done : Strat K 0
  | step {n : ℕ} (c0 c2 : K) (next : K → Strat K n) : Strat K (n+1)

def claimN [CommRing K] : {n : ℕ} → Strat K n → (Fin n → K) → K → K
  | _, .done, _, v => v
  | _, .step c0 c2 nx, r, v => claimN (nx (r 0)) (Fin.tail r) (c0 + r 0 * v + r 0 ^ 2 * c2)

def foldAN {α : Type*} [CommRing K] : {n : ℕ} → (Fin n → K) → (Tm n → α → K) → α → K
  | 0, _, A => A Fin.elim0
  | _+1, r, A => foldAN (Fin.tail r) (foldA (r 0) A)
def foldBN {α : Type*} [CommRing K] : {n : ℕ} → (Fin n → K) → (Tm n → α → K) → α → K
  | 0, _, B => B Fin.elim0
  | _+1, r, B => foldBN (Fin.tail r) (foldB (r 0) B)

/-- n rounds, adaptive prover: a false claim survives with probability at most 2n/|K|. -/
theorem halve_sound [Field K] [Fintype K] [DecidableEq K] {n : ℕ} (S : Strat K n)
    (A B : Tm n → ι → K) (v : K) (hv : v ≠ ipT A B) :
    (univ.filter fun r : Fin n → K => claimN S r v = ip (foldAN r A) (foldBN r B)).card
      * Fintype.card K ≤ 2 * n * Fintype.card K ^ n := by
  induction S generalizing v with
  | done =>
    rw [ipT_zero] at hv
    simp [claimN, foldAN, foldBN, hv]
  | @step n c0 c2 nx ih =>
    set q := Fintype.card K with hq
    have hbad : (univ.filter fun a : K => c0 + a * v + a ^ 2 * c2
        = ipT (foldA a A) (foldB a B)).card ≤ 2 := by
      rw [ipT_split, ipT_eq, ipT_eq] at hv
      have := halve_round _ _ _ _ v c0 c2 hv
      simpa only [ipT_eq, foldA, foldB] using this
    rw [Finset.card_filter, sum_cons, Finset.sum_mul]
    calc _ ≤ ∑ a : K, (2 * n * q ^ n + if c0 + a * v + a ^ 2 * c2
        = ipT (foldA a A) (foldB a B) then q ^ (n+1) else 0) := by
          apply Finset.sum_le_sum; intro a _
          rw [← Finset.card_filter]
          simp only [claimN, foldAN, foldBN, Fin.cons_zero, Fin.tail_cons]
          split_ifs with h
          · refine le_trans ?_ (Nat.le_add_left _ _)
            rw [pow_succ]; apply Nat.mul_le_mul_right
            refine le_trans (Finset.card_filter_le _ _) ?_
            simp [hq]
          · exact ih a _ _ _ h
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [Finset.sum_const, card_univ, smul_eq_mul, ← hq]
          have := Nat.mul_le_mul_right (q ^ (n+1)) hbad
          calc _ ≤ q * (2 * n * q ^ n) + 2 * q ^ (n+1) := by omega
            _ = _ := by ring

end Halve

/-! ## Reduction of a weighted bit sum -/
section BitSumReduction
variable {K Cell Bit : Type*} [Fintype Cell] [Fintype Bit]

/-- partial evaluation Z[c] = sum_cell om(cell) bit_c(cell) -/
def Zv [CommRing K] (bit : Cell → Bit → K) (om : Cell → K) : Bit → K :=
  fun c => ∑ x, om x * bit x c

theorem bitsum_claim [CommRing K] {T : Type*} [Fintype T] (bit : Cell → Bit → K) (om : T → Cell → K)
    (g : T → Bit → K) :
    ∑ x, ∑ c, (∑ m, om m x * g m c) * bit x c = ∑ m, ip (Zv bit (om m)) (g m) := by
  simp only [ip, Zv, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (γ := T)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => by ring

omit [Fintype Bit] in
theorem bitsum_fold [CommRing K] {n : ℕ} (bit : Cell → Bit → K) (om : Tm (n+1) → Cell → K) (r : K) :
    foldA r (fun m => Zv bit (om m)) = fun m => Zv bit (foldA r om m) := by
  funext m c
  simp only [foldA, Zv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype Bit] in
theorem bitsum_foldN [CommRing K] {n : ℕ} (bit : Cell → Bit → K) (om : Tm n → Cell → K)
    (r : Fin n → K) : foldAN r (fun m => Zv bit (om m)) = Zv bit (foldAN r om) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [foldAN, bitsum_fold, ih]

/-- Weighted bit-sum reduction, soundness: M = 2^n terms, n rounds, one pair (Z(om*), g*) left. -/
theorem bitsum_reduction_sound [Field K] [Fintype K] [DecidableEq K] {n : ℕ} (S : Strat K n)
    (bit : Cell → Bit → K) (om : Tm n → Cell → K) (g : Tm n → Bit → K) (v : K)
    (hv : v ≠ ∑ x, ∑ c, (∑ m, om m x * g m c) * bit x c) :
    (univ.filter fun r : Fin n → K =>
        claimN S r v = ip (Zv bit (foldAN r om)) (foldBN r g)).card * Fintype.card K
      ≤ 2 * n * Fintype.card K ^ n := by
  rw [bitsum_claim] at hv
  simpa only [bitsum_foldN] using halve_sound S (fun m => Zv bit (om m)) g v hv

omit [Fintype Cell] in
/-- Every weight matrix is a sum of |Bit| terms. -/
theorem bitsum_terms_le_bits [CommRing K] [DecidableEq Bit] (W : Cell → Bit → K) :
    ∃ (om : Bit → Cell → K) (g : Bit → Bit → K), ∀ x c, W x c = ∑ m, om m x * g m c :=
  ⟨fun m x => W x m, fun m c => if m = c then 1 else 0, fun x c => by simp⟩
end BitSumReduction

/-! ## Skip step -/
section Skip
variable {K : Type*} [Field K]

/-- abstract skip step. -/
theorem skip_abstract [Fintype K] [DecidableEq K] (Cs Ct : K[X]) (d : ℕ) (G h : K)
    (h1 : Cs.natDegree ≤ d) (h2 : Ct.natDegree ≤ d) (hz : Cs.eval h = 0)
    (hD : Ct.eval h + G ≠ 0) :
    (univ.filter fun r => Cs.eval r = Ct.eval r + G).card ≤ d := by
  have hd : (Ct + C G - Cs).natDegree ≤ d := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ h1)
    rw [natDegree_add_C]; exact h2
  refine le_trans (le_of_eq ?_) (roots_count (Ct + C G - Cs) ?_ d hd)
  · congr 1; ext r; simp only [mem_filter, mem_univ, true_and, eval_sub, eval_add, eval_C]
    rw [sub_eq_zero, eq_comm]
  · intro h0; apply hD
    have := congrArg (eval h) h0
    simpa [hz] using this

variable {J Gt : Type*} [Fintype J] [DecidableEq J] [Fintype Gt]

/-- extension along copies: the interpolant of degree < k on the nodes h. -/
noncomputable def ext (h : J → K) (x : J → K) : K[X] := Lagrange.interpolate univ h x

/-- true C(p) = sum_g w_g (X_g Y_g + R_g)(p) -/
noncomputable def Ctrue (h : J → K) (w : Gt → K) (x y ρ : Gt → J → K) : K[X] :=
  ∑ g, C (w g) * (ext h (x g) * ext h (y g) + ext h (ρ g))

/-- V's C': zero on H, the sent values on H'. -/
noncomputable def Csent (h h' : J → K) (msg : J → K) : K[X] :=
  Lagrange.interpolate univ (Sum.elim h h') (Sum.elim 0 msg)

/-- fold of the k copies by L_j(r) -/
noncomputable def foldL (h : J → K) (r : K) (x : J → K) : K :=
  ∑ j, x j * (Lagrange.basis univ h j).eval r

theorem ext_eval (h x : J → K) (r : K) : (ext h x).eval r = foldL h r x := by
  simp [ext, foldL, Lagrange.interpolate_apply, eval_finsetSum]

theorem ext_node (h x : J → K) (hi : Function.Injective h) (j : J) :
    (ext h x).eval (h j) = x j :=
  Lagrange.eval_interpolate_at_node x hi.injOn (mem_univ j)

theorem ext_deg (h x : J → K) (hi : Function.Injective h) :
    (ext h x).natDegree ≤ Fintype.card J - 1 :=
  natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le x hi.injOn)

theorem Ctrue_eval (h : J → K) (w : Gt → K) (x y ρ : Gt → J → K) (r : K) :
    (Ctrue h w x y ρ).eval r
      = ∑ g, w g * (foldL h r (x g) * foldL h r (y g) + foldL h r (ρ g)) := by
  simp [Ctrue, eval_finsetSum, ext_eval]

theorem Ctrue_node (h : J → K) (hi : Function.Injective h) (w : Gt → K) (x y ρ : Gt → J → K)
    (j : J) : (Ctrue h w x y ρ).eval (h j) = ∑ g, w g * (x g j * y g j + ρ g j) := by
  simp [Ctrue, eval_finsetSum, ext_node _ _ hi]

theorem Ctrue_deg (h : J → K) (hi : Function.Injective h) (w : Gt → K) (x y ρ : Gt → J → K) :
    (Ctrue h w x y ρ).natDegree ≤ 2 * Fintype.card J - 2 := by
  apply natDegree_sum_le_of_forall_le; intro g _
  refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_add_le _ _) (max_le ?_ ?_))
  · have a := ext_deg h (x g) hi
    have b := ext_deg h (y g) hi
    have c := natDegree_mul_le (p := ext h (x g)) (q := ext h (y g))
    omega
  · have a := ext_deg h (ρ g) hi
    omega

theorem inj_left {h h' : J → K} (hi : Function.Injective (Sum.elim h h')) :
    Function.Injective h := fun a b e =>
  Sum.inl.inj (hi (a₁ := .inl a) (a₂ := .inl b) e)

/-- Skip step, soundness.  k = |J| copies on H, H and H' disjoint,
G = Gam + e0.  If D_j + G ≠ 0 for some copy j, then for ANY sent values the claim
C'(r) = sum_g w_g (X_g(r) Y_g(r) + R_g(r)) + G holds for at most 2k-1 challenges r. -/
theorem skip_sound [Fintype K] [DecidableEq K] (h h' : J → K)
    (hi : Function.Injective (Sum.elim h h')) (w : Gt → K) (x y ρ : Gt → J → K) (G : K)
    (msg : J → K) (j : J) (hD : ∑ g, w g * (x g j * y g j + ρ g j) + G ≠ 0) :
    (univ.filter fun r => (Csent h h' msg).eval r
      = ∑ g, w g * (foldL h r (x g) * foldL h r (y g) + foldL h r (ρ g)) + G).card
      ≤ 2 * Fintype.card J - 1 := by
  have hl := inj_left hi
  have := skip_abstract (Csent h h' msg) (Ctrue h w x y ρ) (2 * Fintype.card J - 1) G (h j)
    (by have := ext_deg (Sum.elim h h') (Sum.elim 0 msg) hi
        rw [Fintype.card_sum, ← two_mul] at this; exact this)
    (by have := Ctrue_deg h hl w x y ρ; omega)
    (ext_node (Sum.elim h h') (Sum.elim 0 msg) hi (.inl j))
    (by rwa [Ctrue_node _ hl])
  simpa only [Ctrue_eval] using this

/-- Skip step, completeness: if all D_j = 0, the k values of C on H' determine C. -/
theorem skip_complete [Nonempty J] (h h' : J → K)
    (hi : Function.Injective (Sum.elim h h')) (w : Gt → K) (x y ρ : Gt → J → K)
    (hD : ∀ j, ∑ g, w g * (x g j * y g j + ρ g j) = 0) :
    Csent h h' (fun j => (Ctrue h w x y ρ).eval (h' j)) = Ctrue h w x y ρ := by
  have hl := inj_left hi
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ hi.injOn
  · have a := Ctrue_deg h hl w x y ρ
    have b : 0 < Fintype.card J := Fintype.card_pos
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_univ, Fintype.card_sum]
    exact_mod_cast (by omega)
  · rintro (j | j) _
    · simp [Ctrue_node _ hl, hD]
    · simp

end Skip

/-! ## Rounds for eta and rho -/
section EtaRhoRounds
variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem eta_round (A B P : ι → K) (v p : K) (hv : v ≠ ip A B) :
    (univ.filter fun r => v + r * p = ip (fun i => A i + r * P i) B).card ≤ 1 := by
  have key : ∀ r, ip (fun i => A i + r * P i) B = ip A B + r * ip P B := fun r => by
    simp only [ip, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.card_le_one]; intro a ha b hb
  simp only [mem_filter, mem_univ, true_and, key] at ha hb
  by_contra hab
  have : p = ip P B := by
    have : (a - b) * (p - ip P B) = 0 := by linear_combination ha - hb
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab))
  apply hv; rw [this] at ha; linear_combination ha

/-- a nonzero affine form c + <d,rho> vanishes on at most a 1/|K| fraction. -/
theorem affine_count (c : K) (d : ι → K) (h : c ≠ 0 ∨ d ≠ 0) :
    (univ.filter fun ρ : ι → K => c + ip d ρ = 0).card * Fintype.card K
      ≤ Fintype.card K ^ Fintype.card ι := by
  by_cases hd : d = 0
  · have hc : c ≠ 0 := h.resolve_right (not_not.2 hd)
    simp [hd, ip, hc]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
    have key : ∀ (ρ : ι → K) t, ip d (ρ + Pi.single i t) = ip d ρ + d i * t := fun ρ t => by
      simp [ip, mul_add, Finset.sum_add_distrib, Pi.single_apply]
    rw [← Fintype.card_fun, ← card_univ (α := K), ← card_product, ← card_univ]
    apply card_le_card_of_injOn (fun z => z.1 + Pi.single i z.2) (by intro _ _; simp)
    rintro ⟨a, s⟩ ha ⟨b, t⟩ hb e
    simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb e
    have e2 := congrArg (ip d) e
    rw [key, key] at e2
    have : s = t := by
      apply mul_left_cancel₀ hi; linear_combination e2 - ha.1 + hb.1
    subst this
    rw [add_right_cancel e]

/-- rho round (form err - <A'-A*, B+rho>): A* the true A + eta P, A' sent in clear. -/
theorem rho_round (As A' B : ι → K) (v : K) (hv : v ≠ ip As B) :
    (univ.filter fun ρ : ι → K => v = ip A' B + ip (A' - As) ρ).card * Fintype.card K
      ≤ Fintype.card K ^ Fintype.card ι := by
  have := affine_count (ip A' B - v) (A' - As) (by
    by_cases e : A' = As
    · left; rw [e]; exact sub_ne_zero.2 hv.symm
    · right; exact sub_ne_zero.2 e)
  refine le_trans (le_of_eq ?_) this
  congr 2; ext ρ; simp only [mem_filter, mem_univ, true_and]
  constructor <;> intro h <;> linear_combination -h
end EtaRhoRounds

/-! ## Top step -/
section Top
open MvPolynomial (rename totalDegree)
variable {K : Type*} [Field K]

theorem sz [Fintype K] [DecidableEq K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ K) (hp : p ≠ 0) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (univ.filter fun x : σ → K => MvPolynomial.eval x p = 0).card * Fintype.card K
      ≤ d * Fintype.card K ^ Fintype.card σ := by
  let e := Fintype.equivFin σ
  have hp' : rename e p ≠ 0 := fun h => hp (MvPolynomial.rename_injective e e.injective (by simpa using h))
  have h := MvPolynomial.schwartz_zippel_totalDegree hp' (univ : Finset K)
  have hd' : (rename e p).totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le _ _).trans hd
  have hq : (0 : ℚ≥0) < (Fintype.card K : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  rw [card_univ, div_le_div_iff₀ (by positivity) hq, Fintype.piFinset_univ] at h
  have hc : (univ.filter fun x : σ → K => MvPolynomial.eval x p = 0).card
      = (univ.filter fun f : Fin (Fintype.card σ) → K => MvPolynomial.eval f (rename e p) = 0).card := by
    symm
    apply card_bij (fun f _ => f ∘ e)
    · intro f hf; simpa [MvPolynomial.eval_rename] using hf
    · intro f _ g _ hfg; funext i
      simpa using congrFun hfg (e.symm i)
    · intro x hx
      refine ⟨x ∘ e.symm, ?_, by funext i; simp⟩
      have : (x ∘ e.symm) ∘ e = x := by funext i; simp
      simpa [MvPolynomial.eval_rename, this] using hx
  rw [hc]
  have h2 : (univ.filter fun f : Fin (Fintype.card σ) → K =>
      MvPolynomial.eval f (rename e p) = 0).card * Fintype.card K
      ≤ (rename e p).totalDegree * Fintype.card K ^ Fintype.card σ := by exact_mod_cast h
  exact h2.trans (Nat.mul_le_mul_right _ hd')

variable {R P τ : Type*} [Fintype R] [Fintype P]

/-- D_j = sum_{r,p} a_r b_p (E1 + be E2)(r,p); coins a_r = inl r, all other coins in τ. -/
noncomputable def Dpoly (b : P → τ) (be : τ) (E1 E2 : R → P → K) : MvPolynomial (R ⊕ τ) K :=
  ∑ r, ∑ p, MvPolynomial.X (.inl r) * MvPolynomial.X (.inr (b p)) *
    (MvPolynomial.C (E1 r p) + MvPolynomial.X (.inr be) * MvPolynomial.C (E2 r p))

theorem Dpoly_eval (b : P → τ) (be : τ) (E1 E2 : R → P → K) (x : R ⊕ τ → K) :
    MvPolynomial.eval x (Dpoly b be E1 E2)
      = ∑ r, ∑ p, x (.inl r) * x (.inr (b p)) * (E1 r p + x (.inr be) * E2 r p) := by
  simp [Dpoly]

theorem Dpoly_deg (b : P → τ) (be : τ) (E1 E2 : R → P → K) :
    (Dpoly b be E1 E2).totalDegree ≤ 3 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ =>
    MvPolynomial.totalDegree_finsetSum_le fun p _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have a : (MvPolynomial.X (.inl r) * MvPolynomial.X (.inr (b p)) :
      MvPolynomial (R ⊕ τ) K).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have c : (MvPolynomial.C (E1 r p) + MvPolynomial.X (.inr be) * MvPolynomial.C (E2 r p) :
      MvPolynomial (R ⊕ τ) K).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  omega

/-- Glue Gam has no gate-layer coin a_r and no constant term; e0 is any constant.
A false gate equation in this copy, or Gam ≠ 0, makes D + Gam + e0 a nonzero polynomial. -/
theorem top_ne_zero (b : P → τ) (be : τ) (hb : Function.Injective b) (hbe : ∀ p, b p ≠ be)
    (E1 E2 : R → P → K) (Gam : MvPolynomial τ K) (h0 : MvPolynomial.constantCoeff Gam = 0) (e0 : K)
    (hf : (∃ r p, E1 r p ≠ 0 ∨ E2 r p ≠ 0) ∨ Gam ≠ 0) :
    Dpoly b be E1 E2 + rename Sum.inr Gam + MvPolynomial.C e0 ≠ 0 := by
  classical
  intro h
  have ev : ∀ (u : R → K) (x : τ → K),
      ∑ r, ∑ p, u r * x (b p) * (E1 r p + x be * E2 r p) = 0 := by
    intro u x
    have h1 := congrArg (MvPolynomial.eval (Sum.elim u x)) h
    have h2 := congrArg (MvPolynomial.eval (Sum.elim (0 : R → K) x)) h
    simp only [map_add, Dpoly_eval, MvPolynomial.eval_rename, Sum.elim_comp_inr, MvPolynomial.eval_C,
      Sum.elim_inl, Sum.elim_inr, map_zero, Pi.zero_apply, zero_mul, sum_const_zero] at h1 h2
    linear_combination h1 - h2
  have ev2 : ∀ r p t, E1 r p + t * E2 r p = 0 := by
    intro r p t
    have := ev (fun s => if s = r then 1 else 0)
      (fun s => if s = be then t else if s = b p then 1 else 0)
    simpa [hbe, hb.eq_iff] using this
  have z1 : ∀ r p, E1 r p = 0 := fun r p => by simpa using ev2 r p 0
  have z2 : ∀ r p, E2 r p = 0 := fun r p => by simpa [z1] using ev2 r p 1
  rcases hf with ⟨r, p, h1 | h1⟩ | hG
  · exact h1 (z1 r p)
  · exact h1 (z2 r p)
  · have hD : Dpoly b be E1 E2 = 0 := by simp [Dpoly, z1, z2]
    rw [hD, zero_add] at h
    have := congrArg MvPolynomial.constantCoeff h
    simp only [map_add, MvPolynomial.constantCoeff_rename, h0, MvPolynomial.constantCoeff_C,
      zero_add, map_zero] at this
    rw [this, map_zero, add_zero] at h
    exact hG (MvPolynomial.rename_injective _ Sum.inr_injective (by simpa using h))

/-- Top round, error 5/|K|: if some gate equation in some copy is false or
Gam ≠ 0, the coins with D_j + Gam + e0 = 0 for ALL copies j are at most a 5/|K| fraction.
Outside that set the hypothesis of skip_sound holds. -/
theorem top_round [Fintype K] [DecidableEq K] [Fintype τ] [DecidableEq τ] [DecidableEq R]
    {J : Type*} [Fintype J] [Nonempty J]
    (b : P → τ) (be : τ) (hb : Function.Injective b) (hbe : ∀ p, b p ≠ be)
    (E1 E2 : J → R → P → K) (Gam : MvPolynomial τ K) (h0 : MvPolynomial.constantCoeff Gam = 0)
    (h5 : Gam.totalDegree ≤ 5) (e0 : K)
    (hf : (∃ j r p, E1 j r p ≠ 0 ∨ E2 j r p ≠ 0) ∨ Gam ≠ 0) :
    (univ.filter fun x : R ⊕ τ → K => ∀ j,
      ∑ r, ∑ p, x (.inl r) * x (.inr (b p)) * (E1 j r p + x (.inr be) * E2 j r p)
        + (MvPolynomial.eval (x ∘ Sum.inr) Gam + e0) = 0).card * Fintype.card K
      ≤ 5 * Fintype.card K ^ Fintype.card (R ⊕ τ) := by
  obtain ⟨j, hj⟩ : ∃ j, (∃ r p, E1 j r p ≠ 0 ∨ E2 j r p ≠ 0) ∨ Gam ≠ 0 := by
    rcases hf with ⟨j, h⟩ | h
    · exact ⟨j, .inl h⟩
    · exact ⟨Classical.arbitrary J, .inr h⟩
  have hd : (Dpoly b be (E1 j) (E2 j) + rename Sum.inr Gam + MvPolynomial.C e0).totalDegree ≤ 5 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ((Dpoly_deg _ _ _ _).trans (by omega))
        ((MvPolynomial.totalDegree_rename_le _ _).trans h5))) (by simp))
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (sz _ (top_ne_zero b be hb hbe _ _ Gam h0 e0 hj) 5 hd)
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  simp only [map_add, Dpoly_eval, MvPolynomial.eval_rename, MvPolynomial.eval_C]
  rw [add_assoc]; exact hx j
end Top

/-! ## Onto mask maps; nonce counts -/
section ZK
variable {K : Type*} [Field K]

/-- Onto mask map, core: columns e0, e1 and the rest (Col). Earlier rows u_i have a nonzero minor on
columns >= 2; the last two rows are s_t e_t + a combination of the u_i, s_t ≠ 0.
Then M ↦ (all messages' mask parts) is onto. -/
theorem mask_map_onto {I Col : Type*} [Fintype I] [DecidableEq I] [Fintype Col] [DecidableEq Col]
    (u : I → Bool ⊕ Col → K) (sel : I → Col)
    (hdet : (Matrix.of fun i j => u i (.inr (sel j))).det ≠ 0)
    (s : Bool → K) (hs : ∀ t, s t ≠ 0) (a : Bool → I → K) (y : I → K) (z : Bool → K) :
    ∃ M : Bool ⊕ Col → K, (∀ i, ip (u i) M = y i) ∧
      ∀ t, ip (fun c => (if c = .inl t then s t else 0) + ∑ i, a t i * u i c) M = z t := by
  let m0 : Bool → K := fun t => (z t - ∑ i, a t i * y i) / s t
  have hu : IsUnit (Matrix.of fun i j => u i (.inr (sel j))) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet)
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu
    (fun i => y i - ∑ t, u i (.inl t) * m0 t)
  let M : Bool ⊕ Col → K := Sum.elim m0 fun c => ∑ j, if c = sel j then w j else 0
  have h1 : ∀ i, ip (u i) M = y i := by
    intro i
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [ip, M, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
    rw [Finset.sum_comm (γ := Col)]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [this]; ring
  refine ⟨M, h1, fun t => ?_⟩
  have : ip (fun c => (if c = .inl t then s t else 0) + ∑ i, a t i * u i c) M
      = s t * M (.inl t) + ∑ i, a t i * ip (u i) M := by
    simp only [ip, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [this]; simp only [h1, M, Sum.elim_inl, m0]
  have := hs t
  field_simp; ring

/-- an onto additive map has equal fibres (uniform masks give uniform messages). -/
theorem onto_uniform {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [DecidableEq B]
    (f : A →+ B) (hf : Function.Surjective f) (x y : B) :
    (univ.filter fun a => f a = x).card = (univ.filter fun a => f a = y).card :=
  AddMonoidHom.card_fiber_eq_of_mem_range f (hf x) (hf y)

/-- Nonce count, one nonce: positions in Bad pass for one value each; any extra acceptance
condition on Delta only shrinks the set: fraction <= |V|^-|Bad|. -/
theorem nonce_count_one {Pos V : Type*} [Fintype Pos] [DecidableEq Pos] [Fintype V] [DecidableEq V]
    (Bad : Finset Pos) (val : Pos → V) (win : (Pos → V) → Prop) [DecidablePred win] :
    (univ.filter fun Δ : Pos → V => win Δ ∧ ∀ i ∈ Bad, Δ i = val i).card
      * Fintype.card V ^ Bad.card ≤ Fintype.card V ^ Fintype.card Pos := by
  have hsub : (univ.filter fun Δ : Pos → V => win Δ ∧ ∀ i ∈ Bad, Δ i = val i)
      ⊆ Fintype.piFinset fun i => if i ∈ Bad then {val i} else univ := by
    intro Δ h
    simp only [mem_filter, mem_univ, true_and] at h
    rw [Fintype.mem_piFinset]; intro i
    split_ifs with hi
    · simp [h.2 i hi]
    · simp
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card hsub)) (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have : ∀ i, (if i ∈ Bad then ({val i} : Finset V) else univ).card
      = if i ∈ Badᶜ then Fintype.card V else 1 := fun i => by
    by_cases hi : i ∈ Bad <;> simp [hi]
  simp only [this]
  rw [Finset.prod_ite_mem, univ_inter, prod_const, ← pow_add, add_comm, card_add_card_compl]

/-- price: 233 < 1/Pr[Bin(42,1/8) >= 12] < 236 (2^7.87); arithmetic only. -/
theorem nonce_count_price :
    233 * ∑ j ∈ Finset.Icc 12 42, Nat.choose 42 j * 7 ^ (42 - j) < 8 ^ 42 ∧
    8 ^ 42 < 236 * ∑ j ∈ Finset.Icc 12 42, Nat.choose 42 j * 7 ^ (42 - j) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
end ZK

/-! ## Composition top + skip; padded halving; la round; Q nonces -/
section Comp
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem two_round {X Y : Type*} [Fintype X] [Fintype Y] (bad : X → Prop) [DecidablePred bad]
    (acc : X × Y → Prop) [DecidablePred acc] (d1 d2 : ℕ)
    (h1 : (univ.filter bad).card * Fintype.card Y ≤ d1 * Fintype.card X)
    (h2 : ∀ x, ¬ bad x → (univ.filter fun y => acc (x, y)).card ≤ d2) :
    (univ.filter acc).card ≤ (d1 + d2) * Fintype.card X := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc _ ≤ ∑ x : X, (d2 + if bad x then Fintype.card Y else 0) := by
        apply Finset.sum_le_sum; intro x _
        rw [← Finset.card_filter]
        split_ifs with h
        · exact le_trans (Finset.card_filter_le _ _) (by simp)
        · exact h2 x h
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [Finset.sum_const, card_univ, smul_eq_mul]
        rw [add_mul, mul_comm d2, add_comm]; exact Nat.add_le_add_right h1 _

/-- Top + skip, width 2, k copies.  Gate (r,p) of copy j is true iff
x q1 + l1 = 0 and x q2 + l2 = 0 (char 2: x q_i = l_i).  If a gate is false or Gam ≠ 0, then for any
sent values depending on the top coins c, the folded claim is true for at most
(5 + 2k - 1) |K|^n of the |K|^(n+1) pairs (c, r). -/
theorem top_skip {R P τ J : Type*} [Fintype R] [Fintype P] [Fintype τ] [Fintype J]
    [DecidableEq R] [DecidableEq τ] [DecidableEq J] [Nonempty J]
    (h h' : J → K) (hi : Function.Injective (Sum.elim h h'))
    (b : P → τ) (be : τ) (hb : Function.Injective b) (hbe : ∀ p, b p ≠ be)
    (x q1 q2 l1 l2 : R × P → J → K)
    (Gam : MvPolynomial τ K) (h0 : MvPolynomial.constantCoeff Gam = 0)
    (h5 : Gam.totalDegree ≤ 5) (e0 : K)
    (hf : (∃ j g, x g j * q1 g j + l1 g j ≠ 0 ∨ x g j * q2 g j + l2 g j ≠ 0) ∨ Gam ≠ 0)
    (msg : (R ⊕ τ → K) → J → K) :
    (univ.filter fun z : (R ⊕ τ → K) × K => (Csent h h' (msg z.1)).eval z.2
      = ∑ g : R × P, (z.1 (.inl g.1) * z.1 (.inr (b g.2))) *
          (foldL h z.2 (x g) * foldL h z.2 (fun j => q1 g j + z.1 (.inr be) * q2 g j)
            + foldL h z.2 (fun j => l1 g j + z.1 (.inr be) * l2 g j))
        + (MvPolynomial.eval (z.1 ∘ Sum.inr) Gam + e0)).card
      ≤ (5 + (2 * Fintype.card J - 1)) * Fintype.card K ^ Fintype.card (R ⊕ τ) := by
  have t := top_round b be hb hbe (fun j r p => x (r, p) j * q1 (r, p) j + l1 (r, p) j)
    (fun j r p => x (r, p) j * q2 (r, p) j + l2 (r, p) j) Gam h0 h5 e0
    (hf.imp (fun ⟨j, g, hg⟩ => ⟨j, g.1, g.2, hg⟩) id)
  rw [← Fintype.card_fun] at t ⊢
  refine two_round _ _ 5 _ t fun c hc => ?_
  obtain ⟨j, hj⟩ := not_forall.1 hc
  refine skip_sound h h' hi (fun g : R × P => c (.inl g.1) * c (.inr (b g.2))) x
    (fun g j => q1 g j + c (.inr be) * q2 g j) (fun g j => l1 g j + c (.inr be) * l2 g j)
    (MvPolynomial.eval (c ∘ Sum.inr) Gam + e0) (msg c) j fun e => hj ?_
  rw [← e, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring

/-- halving with a linear part L and committed pads p0, p2 (L' = p0 + r L + r^2 p2). -/
theorem halve_round_padded {ι : Type*} [Fintype ι] (Alo Ahi Blo Bhi : ι → K)
    (v L m0 m2 p0 p2 : K) (hv : v ≠ ip Alo Blo + ip Ahi Bhi + L) :
    (univ.filter fun r => m0 + r * v + r ^ 2 * m2
        = ip (fun i => Alo i + r * Ahi i) (fun i => r * Blo i + Bhi i)
          + (p0 + r * L + r ^ 2 * p2)).card ≤ 2 := by
  refine le_trans (le_of_eq ?_) (halve_round Alo Ahi Blo Bhi (v - L) (m0 - p0) (m2 - p2)
    (fun e => hv (by linear_combination e)))
  congr 1; ext r; simp only [mem_filter, mem_univ, true_and]
  constructor <;> intro h <;> linear_combination h

/-- merging two claims by one coin -/
theorem merge_round (e1 e2 : K) (h : e1 ≠ 0 ∨ e2 ≠ 0) :
    (univ.filter fun la => e1 + la * e2 = 0).card ≤ 1 := by
  rw [Finset.card_le_one]; intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  by_cases h2 : e2 = 0
  · exact absurd (by simpa [h2] using ha) (h.resolve_right (not_not.2 h2))
  · apply mul_right_cancel₀ h2; linear_combination ha - hb

/-- Nonce count, Q fresh uniform answers; the passing set of query i may depend on all earlier
answers; each has density <= 1/D.  Some query passes with probability <= Q/D. -/
theorem nonce_count_queries {X : Type*} [Fintype X] [DecidableEq X] (D : ℕ) (Q : ℕ)
    (S : List X → Finset X) (hS : ∀ l, (S l).card * D ≤ Fintype.card X) :
    (univ.filter fun a : Fin Q → X => ∃ i : Fin Q, a i ∈ S ((List.ofFn a).take i.val)).card * D
      ≤ Q * Fintype.card X ^ Q := by
  induction Q generalizing S with
  | zero => simp
  | succ Q ih =>
    rw [Finset.card_filter, sum_cons, Finset.sum_mul]
    calc _ ≤ ∑ x : X, (Q * Fintype.card X ^ Q + if x ∈ S [] then Fintype.card X ^ Q * D else 0) := by
          apply Finset.sum_le_sum; intro x _
          rw [← Finset.card_filter]
          split_ifs with h
          · refine le_trans ?_ (Nat.le_add_left _ _)
            apply Nat.mul_le_mul_right
            exact le_trans (Finset.card_filter_le _ _) (by simp)
          · refine le_trans (le_of_eq ?_) (ih (fun l => S (x :: l)) fun l => hS _)
            congr 2; ext a
            simp [Fin.exists_fin_succ, h, List.ofFn_succ]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [Finset.sum_const, card_univ, smul_eq_mul, filter_mem_eq_inter, univ_inter]
          have := Nat.mul_le_mul_right (Fintype.card X ^ Q) (hS [])
          calc _ = Fintype.card X * (Q * Fintype.card X ^ Q)
                + (S []).card * D * Fintype.card X ^ Q := by ring
            _ ≤ Fintype.card X * (Q * Fintype.card X ^ Q)
                + Fintype.card X * Fintype.card X ^ Q := by omega
            _ = _ := by ring
end Comp

/-! ## Cache hash a^T T b -/
section CacheHash
/-- T ≠ T' collide under a^T T b for at most a 2/|K| fraction of (a,b). -/
theorem cache_hash {K I J : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (T T' : I → J → K) (h : T ≠ T') :
    (univ.filter fun x : I ⊕ J → K => ∑ i, ∑ j, x (.inl i) * T i j * x (.inr j)
        = ∑ i, ∑ j, x (.inl i) * T' i j * x (.inr j)).card * Fintype.card K
      ≤ 2 * Fintype.card K ^ Fintype.card (I ⊕ J) := by
  let p : MvPolynomial (I ⊕ J) K := ∑ i, ∑ j,
    MvPolynomial.C (T i j - T' i j) * (MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j))
  have ev : ∀ x, MvPolynomial.eval x p = ∑ i, ∑ j, (T i j - T' i j) * (x (.inl i) * x (.inr j)) := by
    intro x; simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hp : p ≠ 0 := by
    intro e; apply h; funext i j
    have := ev (Sum.elim (fun s => if s = i then 1 else 0) (fun s => if s = j then 1 else 0))
    rw [e] at this
    simp at this
    exact sub_eq_zero.1 this.symm
  have hd : p.totalDegree ≤ 2 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
      MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  refine le_trans (le_of_eq ?_) (sz p hp 2 hd)
  congr 2; ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [ev, ← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib]
  have : ∀ i j, x (.inl i) * T i j * x (.inr j) - x (.inl i) * T' i j * x (.inr j)
      = (T i j - T' i j) * (x (.inl i) * x (.inr j)) := fun i j => by ring
  simp only [this]
end CacheHash

/-! ## The glue polynomial -/
section Glue
open MvPolynomial (rename totalDegree)
variable {K : Type*} [Field K] {W A E : Type*} [Fintype E]

/-- Gam = sum_e (lane weight mu_e, a monomial in the lane coins W) * (p_e, a polynomial in the
inner coins A: al, gam; shared freely between lanes). -/
noncomputable def GamP (μ : E → W →₀ ℕ) (p : E → MvPolynomial A K) : MvPolynomial (W ⊕ A) K :=
  ∑ e, rename Sum.inl (MvPolynomial.monomial (μ e) (1 : K)) * rename Sum.inr (p e)

theorem GamP_const (μ : E → W →₀ ℕ) (h0 : ∀ e, μ e ≠ 0) (p : E → MvPolynomial A K) :
    MvPolynomial.constantCoeff (GamP μ p) = 0 := by
  classical
  simp only [GamP, map_sum, map_mul, MvPolynomial.constantCoeff_rename,
    MvPolynomial.constantCoeff_monomial, h0, ite_false, zero_mul, sum_const_zero]

theorem GamP_ne (μ : E → W →₀ ℕ) (hμ : Function.Injective μ) (p : E → MvPolynomial A K)
    (e : E) (he : p e ≠ 0) : GamP μ p ≠ 0 := by
  classical
  intro h
  let φ : MvPolynomial (W ⊕ A) K →+* MvPolynomial W (MvPolynomial A K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (Sum.elim MvPolynomial.X fun a => MvPolynomial.C (MvPolynomial.X a))
  have h1 : ∀ q : MvPolynomial A K, φ (rename Sum.inr q) = MvPolynomial.C q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | mul_X a i ha => rw [map_mul, map_mul, ha, map_mul]; simp [φ]
  have h2 : ∀ m : W →₀ ℕ, φ (rename Sum.inl (MvPolynomial.monomial m (1 : K))) = MvPolynomial.monomial m 1 := by
    intro m
    simp only [MvPolynomial.monomial_eq, Finsupp.prod, map_one, one_mul, map_prod, map_pow,
      MvPolynomial.rename_X]
    simp [φ]
  have h3 := congrArg φ h
  simp only [GamP, map_sum, map_mul, h1, h2, map_zero] at h3
  have h4 : ∀ e, (MvPolynomial.monomial (μ e) (1 : MvPolynomial A K)) * MvPolynomial.C (p e)
      = MvPolynomial.monomial (μ e) (p e) := fun e => by
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  simp only [h4] at h3
  have := congrArg (fun q : MvPolynomial W (MvPolynomial A K) => q.coeff (μ e)) h3
  simp [MvPolynomial.coeff_monomial, hμ.eq_iff] at this
  exact he this

theorem GamP_deg (μ : E → W →₀ ℕ) (p : E → MvPolynomial A K) (d : ℕ)
    (hd : ∀ e, ((μ e).sum fun _ n => n) + (p e).totalDegree ≤ d) : (GamP μ p).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans (le_trans (add_le_add ?_ ?_) (hd e))
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans
      (le_of_eq (MvPolynomial.totalDegree_monomial _ one_ne_zero))
  · exact MvPolynomial.totalDegree_rename_le _ _

/-- distinct lane weights are needed: in characteristic 2 two equal errors under one weight cancel -/
theorem shared_weight_cancels [CharP K 2] (m : W →₀ ℕ) (l : MvPolynomial A K) :
    (GamP (fun _ : Bool => m) fun _ => l) = 0 := by
  simp only [GamP, Fintype.sum_bool]
  exact CharTwo.add_self_eq_zero _
end Glue

/-! ## Compositions: onto mask maps, nonce counts, padded halving -/
section MaskNonceCompositions
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Onto mask map composed: whatever the unmasked parts (cy, cz), every value of the messages
(cy + <u_i,M>, cz + <last rows,M>) has the same number of M. -/
theorem mask_map_uniform {I Col : Type*} [Fintype I] [DecidableEq I] [Fintype Col] [DecidableEq Col]
    (u : I → Bool ⊕ Col → K) (sel : I → Col)
    (hdet : (Matrix.of fun i j => u i (.inr (sel j))).det ≠ 0)
    (s : Bool → K) (hs : ∀ t, s t ≠ 0) (a : Bool → I → K)
    (cy cy' y y' : I → K) (cz cz' z z' : Bool → K) :
    (univ.filter fun M : Bool ⊕ Col → K => (∀ i, cy i + ip (u i) M = y i) ∧
      ∀ t, cz t + ip (fun c => (if c = .inl t then s t else 0) + ∑ i, a t i * u i c) M = z t).card
    = (univ.filter fun M : Bool ⊕ Col → K => (∀ i, cy' i + ip (u i) M = y' i) ∧
      ∀ t, cz' t + ip (fun c => (if c = .inl t then s t else 0) + ∑ i, a t i * u i c) M = z' t).card := by
  have add : ∀ w M N : Bool ⊕ Col → K, ip w (M + N) = ip w M + ip w N := fun w M N => by
    simp [ip, mul_add, Finset.sum_add_distrib]
  let f : (Bool ⊕ Col → K) →+ (I → K) × (Bool → K) := AddMonoidHom.mk'
    (fun M => (fun i => ip (u i) M,
      fun t => ip (fun c => (if c = .inl t then s t else 0) + ∑ i, a t i * u i c) M))
    (fun M N => Prod.ext (funext fun i => add _ _ _) (funext fun t => add _ _ _))
  have hf : Function.Surjective f := fun ⟨p, q⟩ => by
    obtain ⟨M, h1, h2⟩ := mask_map_onto u sel hdet s hs a p q
    exact ⟨M, Prod.ext (funext h1) (funext h2)⟩
  have key : ∀ (cy y : I → K) (cz z : Bool → K) (M : Bool ⊕ Col → K),
      ((∀ i, cy i + ip (u i) M = y i) ∧
      ∀ t, cz t + ip (fun c => (if c = .inl t then s t else 0) + ∑ i, a t i * u i c) M = z t)
      ↔ f M = (y - cy, z - cz) := by
    intro cy y cz z M
    simp only [f, AddMonoidHom.mk'_apply, Prod.mk.injEq, funext_iff, Pi.add_apply, eq_sub_iff_add_eq']
  simp only [key]
  convert onto_uniform f hf (y - cy, z - cz) (y' - cy', z' - cz')

/-- Nonce count composed: Q nonces; Bad, val and the accept set may depend on all earlier answers;
accept => Delta = val on Bad, |Bad| >= d.  Some nonce is accepted w.p. <= Q N^-d. -/
theorem nonce_count_full {Pos V : Type*} [Fintype Pos] [DecidableEq Pos] [Fintype V] [DecidableEq V]
    [Nonempty V] (d Q : ℕ) (Acc : List (Pos → V) → Finset (Pos → V))
    (Bad : List (Pos → V) → Finset Pos) (val : List (Pos → V) → Pos → V)
    (hd : ∀ l, d ≤ (Bad l).card) (hA : ∀ l, ∀ Δ ∈ Acc l, ∀ i ∈ Bad l, Δ i = val l i) :
    (univ.filter fun a : Fin Q → Pos → V =>
        ∃ i : Fin Q, a i ∈ Acc ((List.ofFn a).take i.val)).card * Fintype.card V ^ d
      ≤ Q * Fintype.card (Pos → V) ^ Q := by
  refine nonce_count_queries _ Q Acc fun l => ?_
  rw [Fintype.card_fun]
  refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right Fintype.card_pos (hd l)))
    (nonce_count_one (Bad l) (val l) (fun _ => True))
  exact card_le_card fun Δ h => by simpa using hA l Δ h

def Strat.sub : {n : ℕ} → Strat K n → Strat K n → Strat K n
  | _, .done, .done => .done
  | _, .step a b nx, .step c d ny => .step (a - c) (b - d) fun r => (nx r).sub (ny r)

theorem claimN_sub {n : ℕ} (S P : Strat K n) (r : Fin n → K) (v L : K) :
    claimN (S.sub P) r (v - L) = claimN S r v - claimN P r L := by
  induction S generalizing v L with
  | done => cases P; rfl
  | step a b nx ih =>
    cases P with
    | step c d ny =>
      simp only [Strat.sub, claimN]
      rw [← ih]; congr 1; ring

/-- n padded rounds: sent messages S, pad values Pd, linear part L folded as L' = p0 + r L + r^2 p2. -/
theorem halve_sound_padded {ι : Type*} [Fintype ι] {n : ℕ} (S Pd : Strat K n)
    (A B : Tm n → ι → K) (v L : K) (hv : v ≠ ipT A B + L) :
    (univ.filter fun r : Fin n → K =>
        claimN S r v = ip (foldAN r A) (foldBN r B) + claimN Pd r L).card
      * Fintype.card K ≤ 2 * n * Fintype.card K ^ n := by
  have := halve_sound (S.sub Pd) A B (v - L) fun e => hv (by linear_combination e)
  simpa only [claimN_sub, sub_eq_iff_eq_add] using this

/-- padded skip messages: the pads' interpolant moves to the linear part. -/
theorem Csent_pad {J : Type*} [Fintype J] [DecidableEq J] (h h' msg pad : J → K) :
    Csent h h' (msg + pad) = Csent h h' msg + Csent h h' pad := by
  simp only [Csent]
  rw [← map_add]; congr 1; funext j; cases j <;> simp
end MaskNonceCompositions

/-! ## The rounds chained up to the weighted bit-sum reduction -/
section Chain
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem chain {X Y : Type*} [Fintype X] [Fintype Y] (q d1 d2 : ℕ) (bad : X → Prop) [DecidablePred bad]
    (acc : X × Y → Prop) [DecidablePred acc]
    (h1 : (univ.filter bad).card * q ≤ d1 * Fintype.card X)
    (h2 : ∀ x, ¬ bad x → (univ.filter fun y => acc (x, y)).card * q ≤ d2 * Fintype.card Y) :
    (univ.filter acc).card * q ≤ (d1 + d2) * Fintype.card (X × Y) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul, Fintype.card_prod]
  calc _ ≤ ∑ x : X, (d2 * Fintype.card Y + if bad x then q * Fintype.card Y else 0) := by
        apply Finset.sum_le_sum; intro x _
        rw [← Finset.card_filter]
        split_ifs with h
        · refine le_trans ?_ (Nat.le_add_left _ _)
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ (le_trans (Finset.card_filter_le _ _) (by simp))
        · exact h2 x h
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [Finset.sum_const, card_univ, smul_eq_mul]
        have := Nat.mul_le_mul_right (Fintype.card Y) h1
        calc _ = d2 * (Fintype.card X * Fintype.card Y)
              + (univ.filter bad).card * q * Fintype.card Y := by ring
          _ ≤ d2 * (Fintype.card X * Fintype.card Y) + d1 * Fintype.card X * Fintype.card Y := by omega
          _ = _ := by ring

/-- The later rounds, after any earlier coins z : X.  The claim v z = <A,B> + L is true for at
most a d/|K| fraction of z (top_skip: d = 5+2k-1).  Every message depends on all earlier coins.
hM: the linear claim left by the second of these rounds is a public constant + a 2^m-term bit form + a linear part.
The claim left for the final opening is true w.p. <= (d + 2n + 1 + 1 + 2m)/|K|. -/
theorem later_rounds_chain {X ι Cell Bit : Type*} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype Cell]
    [Fintype Bit] {n m : ℕ} (d : ℕ) (v L : X → K) (A B : X → Tm n → ι → K)
    (h0 : (univ.filter fun z => v z = ipT (A z) (B z) + L z).card * Fintype.card K
      ≤ d * Fintype.card X)
    (S : X → Strat K n) (Pd : Strat K n) (P : ι → K) (pad : K)
    (p : X × (Fin n → K) → K) (A' : (X × (Fin n → K)) × K → ι → K)
    (bit : Cell → Bit → K)
    (c LM : ((X × (Fin n → K)) × K) × (ι → K) → K)
    (om : ((X × (Fin n → K)) × K) × (ι → K) → Tm m → Cell → K)
    (g : ((X × (Fin n → K)) × K) × (ι → K) → Tm m → Bit → K)
    (hM : ∀ z r rEta ρ, ip (A' ((z, r), rEta)) (foldBN r (B z))
        + ip (A' ((z, r), rEta) - fun i => foldAN r (A z) i + rEta * P i) ρ
        + (claimN Pd r (L z) + rEta * pad)
      = c (((z, r), rEta), ρ) + (∑ x, ∑ b, (∑ t, om (((z, r), rEta), ρ) t x * g (((z, r), rEta), ρ) t b) * bit x b
        + LM (((z, r), rEta), ρ)))
    (SM : ((X × (Fin n → K)) × K) × (ι → K) → Strat K m) (PM : Strat K m) :
    (univ.filter fun w : (((X × (Fin n → K)) × K) × (ι → K)) × (Fin m → K) =>
        claimN (SM w.1) w.2
          (claimN (S w.1.1.1.1) w.1.1.1.2 (v w.1.1.1.1) + w.1.1.2 * p w.1.1.1 - c w.1)
        = ip (Zv bit (foldAN w.2 (om w.1))) (foldBN w.2 (g w.1)) + claimN PM w.2 (LM w.1)).card
      * Fintype.card K
      ≤ (d + 2 * n + 1 + 1 + 2 * m)
        * Fintype.card ((((X × (Fin n → K)) × K) × (ι → K)) × (Fin m → K)) := by
  have s1 := chain (Fintype.card K) d (2 * n) _
    (fun w : X × (Fin n → K) => claimN (S w.1) w.2 (v w.1)
      = ip (foldAN w.2 (A w.1)) (foldBN w.2 (B w.1)) + claimN Pd w.2 (L w.1)) h0
    (fun z hz => by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        halve_sound_padded (S z) Pd (A z) (B z) (v z) (L z) hz)
  have s2 := chain (Fintype.card K) _ 1 _
    (fun w : (X × (Fin n → K)) × K => claimN (S w.1.1) w.1.2 (v w.1.1) + w.2 * p w.1
      - (claimN Pd w.1.2 (L w.1.1) + w.2 * pad)
      = ip (fun i => foldAN w.1.2 (A w.1.1) i + w.2 * P i) (foldBN w.1.2 (B w.1.1))) s1
    (fun w hw => by
      refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_)
        (eta_round (foldAN w.2 (A w.1)) (foldBN w.2 (B w.1)) P
          (claimN (S w.1) w.2 (v w.1) - claimN Pd w.2 (L w.1)) (p w - pad)
          fun e => hw (by linear_combination e)))
      congr 1; ext r; simp only [mem_filter, mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h)
  have s3 := chain (Fintype.card K) _ 1 _
    (fun w : ((X × (Fin n → K)) × K) × (ι → K) =>
      claimN (S w.1.1.1) w.1.1.2 (v w.1.1.1) + w.1.2 * p w.1.1
      - (claimN Pd w.1.1.2 (L w.1.1.1) + w.1.2 * pad)
      = ip (A' w.1) (foldBN w.1.1.2 (B w.1.1.1))
        + ip (A' w.1 - fun i => foldAN w.1.1.2 (A w.1.1.1) i + w.1.2 * P i) w.2) s2
    (fun w hw => by
      simpa only [Fintype.card_fun, one_mul] using rho_round _ (A' w) _ _ hw)
  refine chain (Fintype.card K) _ (2 * m) _ _ s3 fun w hw => ?_
  obtain ⟨⟨⟨z, r⟩, rEta⟩, ρ⟩ := w
  have e := hM z r rEta ρ
  rw [bitsum_claim] at e
  have := halve_sound_padded (SM (((z, r), rEta), ρ)) PM (fun t => Zv bit (om (((z, r), rEta), ρ) t))
    (g (((z, r), rEta), ρ)) (claimN (S z) r (v z) + rEta * p (z, r) - c (((z, r), rEta), ρ))
    (LM (((z, r), rEta), ρ)) (fun e' => hw (by
      simp only [ipT] at e' ⊢
      linear_combination e' - e))
  simpa only [bitsum_foldN, Fintype.card_fun, Fintype.card_fin] using this

/-- top_skip's count in the shape of later_rounds_chain's h0 -/
theorem count_shape {σ : Type*} [Fintype σ] [DecidableEq σ] (s d : ℕ)
    (h : s ≤ d * Fintype.card K ^ Fintype.card σ) :
    s * Fintype.card K ≤ d * Fintype.card ((σ → K) × K) := by
  rw [Fintype.card_prod, Fintype.card_fun, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
end Chain

/-! ## Step 5: the transposition -/
section Transpose
variable {F K n : Type*} [Field F] [Field K] [Algebra F K] [Fintype n] [DecidableEq n]

/-- Coordinate i of entry c of the transpose is coordinate c of entry i. -/
noncomputable def tr (b : Module.Basis n F K) (u : n → K) : n → K :=
  fun c => ∑ i, b.repr (u i) c • b i

theorem tr_repr (b : Module.Basis n F K) (u : n → K) (c i : n) :
    b.repr (tr b u c) i = b.repr (u i) c := by
  simp [tr, Finsupp.single_apply, Finsupp.finset_sum_apply]

theorem tr_tr (b : Module.Basis n F K) (u : n → K) : tr b (tr b u) = u := by
  funext c
  apply b.repr.injective
  ext i
  rw [tr_repr, tr_repr]

theorem tr_add (b : Module.Basis n F K) (u v : n → K) : tr b (u + v) = tr b u + tr b v := by
  funext c
  apply b.repr.injective
  ext i
  simp [tr_repr]

/-- The prescribed message of step 5. -/
noncomputable def sStar (b : Module.Basis n F K) (mu Z : n → K) (la : K) : n → K :=
  tr b (tr b mu + fun c => la * Z c)

/-- Lemma 5(c): the weighted sum of the prescribed message is linear in whole cells. -/
theorem transpose_linear {Cell : Type*} [Fintype Cell] (b : Module.Basis n F K)
    (w om : Cell → K) (mu th : n → K) (la : K) :
    ip th (sStar b mu (Zv (fun x c => algebraMap F K (b.repr (w x) c)) om) la)
      = ip th mu + ∑ x, (∑ i, th i * algebraMap F K (b.repr (la * om x) i)) * w x := by
  have key : ∀ i, tr b (fun c => la * Zv (fun x c => algebraMap F K (b.repr (w x) c)) om c) i
      = ∑ x, algebraMap F K (b.repr (la * om x) i) * w x := by
    intro i
    apply b.repr.injective
    ext c
    rw [tr_repr]
    have e : la * Zv (fun x c => algebraMap F K (b.repr (w x) c)) om c
        = ∑ x, b.repr (w x) c • (la * om x) := by
      simp only [Zv, Finset.mul_sum, Algebra.smul_def]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    simp only [← Algebra.smul_def, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [sStar, tr_add, tr_tr]
  simp only [ip, Pi.add_apply, key, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

variable [Fintype K] [DecidableEq K]

/-- The challenge lambda: a false claim v = <Z,g> + L becomes true for at most one value, whatever c is sent. -/
theorem lambda_round (b : Module.Basis n F K) (mu Z g : n → K) (v L c pad : K)
    (hv : v ≠ ip Z g + L) :
    (univ.filter fun la => la * v + c = ip (tr b (sStar b mu Z la)) g + (la * L + pad)).card ≤ 1 := by
  have := merge_round (c - ip (tr b mu) g - pad) (v - (ip Z g + L)) (.inr (sub_ne_zero.2 hv))
  refine le_trans (le_of_eq ?_) this
  congr 1; ext la
  have e : ip (tr b (sStar b mu Z la)) g = ip (tr b mu) g + la * ip Z g := by
    rw [sStar, tr_tr]
    simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simp only [mem_filter, mem_univ, true_and, e]
  constructor <;> intro h <;> linear_combination h

/-- The challenge theta: a false claim v = <s*^T,g> + L becomes true for at most a 1/|K| fraction,
whatever s is sent. -/
theorem theta_round (b : Module.Basis n F K) (sS s g : n → K) (v L : K)
    (hv : v ≠ ip (tr b sS) g + L) :
    (univ.filter fun th : n → K => v - ip (tr b s) g + ip s th = L + ip sS th).card * Fintype.card K
      ≤ Fintype.card K ^ Fintype.card n := by
  have := affine_count (v - ip (tr b s) g - L) (s - sS) (by
    by_cases e : s = sS
    · left; rw [e]; intro h; apply hv; linear_combination h
    · right; exact sub_ne_zero.2 e)
  refine le_trans (le_of_eq ?_) this
  congr 2; ext th
  have e : ip (s - sS) th = ip s th - ip sS th := by
    simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [mem_filter, mem_univ, true_and, e]
  constructor <;> intro h <;> linear_combination h
end Transpose

end GateProtocolRounds

#print axioms GateProtocolRounds.halve_err
#print axioms GateProtocolRounds.roots_count
#print axioms GateProtocolRounds.quad_count
#print axioms GateProtocolRounds.halve_round
#print axioms GateProtocolRounds.sum_cons
#print axioms GateProtocolRounds.ipT_eq
#print axioms GateProtocolRounds.ipT_split
#print axioms GateProtocolRounds.ipT_zero
#print axioms GateProtocolRounds.halve_sound
#print axioms GateProtocolRounds.bitsum_claim
#print axioms GateProtocolRounds.bitsum_fold
#print axioms GateProtocolRounds.bitsum_foldN
#print axioms GateProtocolRounds.bitsum_reduction_sound
#print axioms GateProtocolRounds.bitsum_terms_le_bits
#print axioms GateProtocolRounds.skip_abstract
#print axioms GateProtocolRounds.ext_eval
#print axioms GateProtocolRounds.ext_node
#print axioms GateProtocolRounds.ext_deg
#print axioms GateProtocolRounds.Ctrue_eval
#print axioms GateProtocolRounds.Ctrue_node
#print axioms GateProtocolRounds.Ctrue_deg
#print axioms GateProtocolRounds.inj_left
#print axioms GateProtocolRounds.skip_sound
#print axioms GateProtocolRounds.skip_complete
#print axioms GateProtocolRounds.eta_round
#print axioms GateProtocolRounds.affine_count
#print axioms GateProtocolRounds.rho_round
#print axioms GateProtocolRounds.sz
#print axioms GateProtocolRounds.Dpoly_eval
#print axioms GateProtocolRounds.Dpoly_deg
#print axioms GateProtocolRounds.top_ne_zero
#print axioms GateProtocolRounds.top_round
#print axioms GateProtocolRounds.mask_map_onto
#print axioms GateProtocolRounds.onto_uniform
#print axioms GateProtocolRounds.nonce_count_one
#print axioms GateProtocolRounds.nonce_count_price
#print axioms GateProtocolRounds.two_round
#print axioms GateProtocolRounds.top_skip
#print axioms GateProtocolRounds.halve_round_padded
#print axioms GateProtocolRounds.merge_round
#print axioms GateProtocolRounds.nonce_count_queries
#print axioms GateProtocolRounds.cache_hash
#print axioms GateProtocolRounds.GamP_const
#print axioms GateProtocolRounds.GamP_ne
#print axioms GateProtocolRounds.GamP_deg
#print axioms GateProtocolRounds.shared_weight_cancels
#print axioms GateProtocolRounds.mask_map_uniform
#print axioms GateProtocolRounds.nonce_count_full
#print axioms GateProtocolRounds.claimN_sub
#print axioms GateProtocolRounds.halve_sound_padded
#print axioms GateProtocolRounds.Csent_pad
#print axioms GateProtocolRounds.chain
#print axioms GateProtocolRounds.later_rounds_chain
#print axioms GateProtocolRounds.count_shape
#print axioms GateProtocolRounds.tr_tr
#print axioms GateProtocolRounds.tr_add
#print axioms GateProtocolRounds.transpose_linear
#print axioms GateProtocolRounds.lambda_round
#print axioms GateProtocolRounds.theta_round
