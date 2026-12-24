import Proofs.CubicExtension
import LedgerSpec.SetNames
import Proofs.ByteSwap
/-! The product test: for unequal multisets few coins pass. -/
open Polynomial Classical
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace PrimeDesign
section alg
variable {K : Type} [Field K]
/-- The product as a polynomial in the second coin over polynomials in the first. -/
noncomputable def bi (l : List (K × K)) : K[X][X] := (l.map fun x => C (1 + X * C x.1) + X * C (C x.2)).prod
def pv (a b : K) (l : List (K × K)) : K := (l.map fun x => 1 + a * x.1 + b * x.2).prod
theorem bi_eval (a b : K) (l : List (K × K)) : ((bi l).map (evalRingHom a)).eval b = pv a b l := by
  induction l with
  | nil => simp [bi, pv]
  | cons x l ih =>
    simp only [bi, pv, List.map_cons, List.prod_cons, Polynomial.map_mul, eval_mul] at ih ⊢
    rw [ih]; simp; left; ring
theorem bi_deg (l : List (K × K)) : (bi l).natDegree ≤ l.length ∧ ∀ i, ((bi l).coeff i).natDegree ≤ l.length := by
  induction l with
  | nil => simp [bi, coeff_one]; intro i; split <;> simp
  | cons x l ih =>
    have e : bi (x :: l) = C (1 + X * C x.1) * bi l + X * (C (C x.2) * bi l) := by simp only [bi, List.map_cons, List.prod_cons]; ring
    have d1 : (1 + X * C x.1 : K[X]).natDegree ≤ 1 := by compute_degree
    rw [e, List.length_cons]
    refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega)) (natDegree_mul_le.trans ?_)), fun i => ?_⟩
    · have := natDegree_C_mul_le (C x.2) (bi l); have := natDegree_X_le (R := K[X]); omega
    · rw [coeff_add, coeff_C_mul]
      refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by have := ih.2 i; omega)) ?_)
      cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul, coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (by have := ih.2 i; omega)
theorem uni_inj {L : Type} [Field L] {l r : List L} (hl : 0 ∉ l) (hr : 0 ∉ r)
    (e : (l.map fun c => 1 + X * C c).prod = (r.map fun c => 1 + X * C c).prod) : l.Perm r := by
  have rt : ∀ l : List L, 0 ∉ l → (l.map fun c => 1 + X * C c).prod ≠ 0 ∧ (l.map fun c => 1 + X * C c).prod.roots = (l : Multiset L).map fun c => -c⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro h0
      have hc : c ≠ 0 := fun e => h0 (e ▸ List.mem_cons_self)
      obtain ⟨h1, h2⟩ := ih fun m => h0 (List.mem_cons_of_mem _ m)
      have f : (1 + X * C c : L[X]) = C c * (X - C (-c⁻¹)) := by
        rw [mul_sub, ← C_mul, mul_neg, mul_inv_cancel₀ hc]; simp; ring
      have n0 : (1 + X * C c : L[X]) ≠ 0 := by rw [f]; exact mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero _)
      rw [List.map_cons, List.prod_cons]
      refine ⟨mul_ne_zero n0 h1, ?_⟩
      rw [roots_mul (mul_ne_zero n0 h1), h2, f, roots_C_mul _ hc, roots_X_sub_C]; simp
  have := (rt l hl).2.symm.trans (e ▸ (rt r hr).2)
  exact Multiset.coe_eq_coe.mp (Multiset.map_injective (fun a b h => by simpa using h) this)
theorem bi_inj {l r : List (K × K)} (hl : (0, 0) ∉ l) (hr : (0, 0) ∉ r) (e : bi l = bi r) : l.Perm r := by
  let ι : K × K → RatFunc K := fun x => algebraMap K[X] _ (C x.1 + X * C x.2)
  have inj : Function.Injective ι := fun x y h => by
    have := RatFunc.algebraMap_injective K h
    have h0 := congrArg (coeff · 0) this
    have h1 := congrArg (coeff · 1) this
    simp [coeff_C, coeff_X] at h0 h1
    exact Prod.ext h0 h1
  let φ : K[X][X] →+* (RatFunc K)[X] := eval₂RingHom (mapRingHom ((algebraMap K[X] (RatFunc K)).comp C)) (X * C (algebraMap K[X] _ X))
  have key : ∀ l : List (K × K), φ (bi l) = ((l.map ι).map fun c => 1 + X * C c).prod := fun l => by
    rw [bi, map_list_prod, List.map_map, List.map_map]
    congr 2; funext x
    simp only [φ, ι, Function.comp, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_one, map_X, map_C, RingHom.comp_apply, map_add, map_mul]
    ring
  have z : ∀ l : List (K × K), (0, 0) ∉ l → 0 ∉ l.map ι := fun l h m => by
    obtain ⟨x, hx, h1⟩ := List.mem_map.mp m
    exact h (inj (a₁ := x) (a₂ := (0, 0)) (by rw [h1]; simp [ι]) ▸ hx)
  have := uni_inj (z l hl) (z r hr) ((key l).symm.trans (e ▸ key r))
  exact (List.map_perm_map_iff inj).mp this
theorem few [Fintype K] {l r : List (K × K)} {N : ℕ} (hl : (0, 0) ∉ l) (hr : (0, 0) ∉ r) (np : ¬ l.Perm r) (h1 : l.length ≤ N) (h2 : r.length ≤ N) :
    (Finset.univ.filter fun a : K => N < (Finset.univ.filter fun b : K => pv a b l = pv a b r).card).card ≤ N := by
  have n0 : bi l - bi r ≠ 0 := fun e => np (bi_inj hl hr (sub_eq_zero.mp e))
  have lc := leadingCoeff_ne_zero.mpr n0
  have dl : (bi l - bi r).leadingCoeff.natDegree ≤ N := by
    rw [leadingCoeff, coeff_sub]
    exact (natDegree_sub_le _ _).trans (max_le (((bi_deg l).2 _).trans h1) (((bi_deg r).2 _).trans h2))
  refine le_trans (card_le_degree_of_subset_roots (p := (bi l - bi r).leadingCoeff) fun a ha => ?_) dl
  rw [mem_roots lc]
  by_contra hn
  have m0 : (bi l - bi r).map (evalRingHom a) ≠ 0 := fun e => hn (by
    have := congrArg (coeff · (bi l - bi r).natDegree) e
    simp only [coeff_map, coeff_zero] at this; exact this)
  have : (Finset.univ.filter fun b : K => pv a b l = pv a b r).card ≤ N := by
    refine le_trans (card_le_degree_of_subset_roots (p := (bi l - bi r).map (evalRingHom a)) fun b hb => ?_)
      (natDegree_map_le.trans ((natDegree_sub_le _ _).trans (max_le ((bi_deg l).1.trans h1) ((bi_deg r).1.trans h2))))
    rw [mem_roots m0, IsRoot, Polynomial.map_sub, eval_sub, bi_eval, bi_eval, sub_eq_zero]
    simpa using hb
  have ha : N < _ := (Finset.mem_filter.mp ha).2
  omega
end alg
open F192
noncomputable def cnt (P : W → Prop) : ℕ := ((Finset.range (2 ^ 256)).filter fun i => P (num i)).card
def cut (a : W) : G := ⟨a.setWidth 192⟩
theorem cnt_cut0 (P : G → Prop) : cnt (fun a => P (cut a)) = (Finset.univ.filter P).card * 2 ^ 64 := by
  rw [cnt, ← Finset.card_range (2 ^ 64), ← Finset.card_product]
  have tn : ∀ i, (cut (num i)).w.toNat = i % 2 ^ 192 := fun i => by
    simp only [cut, num, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; exact Nat.mod_mod_of_dvd _ (by decide)
  refine Finset.card_bij' (fun i _ => (cut (num i), i / 2 ^ 192)) (fun x _ => x.1.w.toNat + 2 ^ 192 * x.2) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, by omega⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
    have := x.1.w.isLt
    refine ⟨by omega, ?_⟩
    rw [show cut (num _) = x.1 from G.ext (BitVec.eq_of_toNat_eq (by rw [tn]; omega))]; exact hx.1
  · intro i _; simp only [tn]; omega
  · intro x _
    have := x.1.w.isLt
    exact Prod.ext (G.ext (BitVec.eq_of_toNat_eq (by rw [tn]; omega))) (by simp only; omega)
theorem num_toNat (x : W) : num x.toNat = x := by simp [num]
theorem cnt_swap (P : W → Prop) : cnt (fun a => P (swap a)) = cnt P := by
  have tn : ∀ i, i < 2 ^ 256 → (num i).toNat = i := fun i hi => by rw [num, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  unfold cnt
  refine Finset.card_bij' (fun i _ => (swap (num i)).toNat) (fun i _ => (swap (num i)).toNat) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨BitVec.isLt _, by rw [num_toNat]; exact hi.2⟩
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨BitVec.isLt _, by rw [num_toNat]; show P (swap (swap _)); rw [swap_swap]; exact hi.2⟩
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [num_toNat, swap_swap, tn i hi.1]
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [num_toNat, swap_swap, tn i hi.1]
theorem cnt_cut (P : G → Prop) : cnt (fun a => P (cut (swap a))) = (Finset.univ.filter P).card * 2 ^ 64 :=
  (cnt_swap fun a => P (cut a)).trans (cnt_cut0 P)
theorem lift2 {N : ℕ} (R : G → G → Prop) (h1 : (Finset.univ.filter fun a => N < (Finset.univ.filter (R a)).card).card ≤ N) :
    cnt (fun a => N * 2 ^ 64 < cnt fun b => R (cut (swap a)) (cut (swap b))) ≤ N * 2 ^ 64 := by
  have e : (fun a => N * 2 ^ 64 < cnt fun b => R (cut (swap a)) (cut (swap b))) = fun a => (fun a => N < (Finset.univ.filter (R a)).card) (cut (swap a)) := by
    funext a; rw [cnt_cut (R (cut (swap a))), Nat.mul_lt_mul_right (Nat.two_pow_pos 64)]
  rw [e]
  exact (cnt_cut fun a => N < (Finset.univ.filter (R a)).card).trans_le (Nat.mul_le_mul_right _ (by convert h1))
def half1 (x : W) : G × G := (⟨x.setWidth 192⟩, ⟨(x >>> 192).setWidth 192⟩)
theorem half1_inj : Function.Injective half1 := fun x y e => by
  have h1 := congrArg (·.1.w.toNat) e; have h2 := congrArg (·.2.w.toNat) e
  simp only [half1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1 h2
  have := x.isLt; have := y.isLt
  exact BitVec.eq_of_toNat_eq (by omega)
def half (x : W) : G × G := half1 (swap x)
theorem half_inj : Function.Injective half := fun _ _ e => swap_inj (half1_inj e)
theorem prod_pv (a b : W) (l : List W) : (⟨prod a b l⟩ : G) = pv (cut (swap a)) (cut (swap b)) (l.map half) := by
  have : ∀ (a b : W) (l : List W) (r : G), (⟨l.foldl (fun (r : V) (x : W) => fmul r ((1 : V) ^^^ fmul (a.setWidth 192) (x.setWidth 192) ^^^
      fmul (b.setWidth 192) ((x >>> 192).setWidth 192))) r.w⟩ : G) = r * pv (cut a) (cut b) (l.map half1) := fun a b l => by
    induction l with
    | nil => intro r; simp only [List.foldl_nil, pv, List.map_nil, List.prod_nil, mul_one]
    | cons x l ih =>
      intro r
      rw [List.foldl_cons]
      refine (ih (r * (1 + cut a * (half1 x).1 + cut b * (half1 x).2))).trans ?_
      simp only [pv, List.map_cons, List.prod_cons, mul_assoc]
  exact (this _ _ (l.map swap) 1).trans (by rw [one_mul, List.map_map]; rfl)
theorem prod_iff (a b : W) (l r : List W) : prod a b l = prod a b r ↔
    pv (cut (swap a)) (cut (swap b)) (l.map half) = pv (cut (swap a)) (cut (swap b)) (r.map half) := by
  rw [← prod_pv, ← prod_pv]; exact ⟨fun e => by rw [e], congrArg G.w⟩
theorem half0 {l : List W} (h0 : 0 ∉ l) : (0, 0) ∉ l.map half := fun m => by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp m
  exact h0 (half_inj (a₁ := x) (a₂ := 0) (e.trans (by rw [half, swap_zero]; rfl)) ▸ hx)
variable {l r : List W} {N : ℕ} (hl : 0 ∉ l) (hr : 0 ∉ r) (np : ¬ l.Perm r) (h1 : l.length ≤ N) (h2 : r.length ≤ N)
include hl hr np h1 h2
theorem coinA : cnt (fun a => N * 2 ^ 64 < cnt fun b => prod a b l = prod a b r) ≤ N * 2 ^ 64 := by
  have := few (half0 hl) (half0 hr) (fun p => np ((List.map_perm_map_iff half_inj).mp p)) (N := N) (by simpa using h1) (by simpa using h2)
  simp only [prod_iff]
  exact lift2 (fun a b => pv a b (l.map half) = pv a b (r.map half)) (by convert this)
end PrimeDesign
