import TowerProofs.ClosedStatement
/-! The TOP of the short tower (no mask): fingerprint of the public list, product tree, one merged claim on rows and special slots. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K)
open MvPolynomial in
/-- two different multisets of pairs have one fingerprint for few (gam, del) -/
theorem fp_pr {N} {a b : ℕ → K × K} (h : (range N).val.map a ≠ (range N).val.map b) :
    (pr fun c : Fin 2 → K => ∏ i ∈ range N, (c 0 + (a i).1 + c 1 * (a i).2) = ∏ i ∈ range N, (c 0 + (b i).1 + c 1 * (b i).2)) ≤ N / Fintype.card K := by
  let p : (ℕ → K × K) → MvPolynomial (Fin 2) K := fun a => ∏ i ∈ range N, (X 0 + C (a i).1 + X 1 * C (a i).2)
  have d : ∀ a, (p a).totalDegree ≤ N := fun a => (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (by simp))
    ((totalDegree_mul _ _).trans (by simp)))).trans (by simp))
  let r : K × K → Polynomial K := fun u => -(Polynomial.C u.1 + Polynomial.X * Polynomial.C u.2)
  have e : ∀ a, (aeval ![Polynomial.X, Polynomial.C Polynomial.X] (p a) : Polynomial (Polynomial K)).roots = ((range N).val.map a).map r := fun a => by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Multiset.map r _), Multiset.map_map, Multiset.map_map, map_prod]
    exact congrArg _ (prod_congr rfl fun i _ => by simp [r, Polynomial.algebraMap_apply]; ring)
  have := (NNRat.cast_le (K := ℝ)).mpr (schwartz_zippel_totalDegree (p := p a - p b) (fun z => h (Multiset.map_injective (f := r) (fun u v k => by
    have k := neg_injective k; exact Prod.ext (by simpa using congrArg (·.coeff 0) k) (by simpa using congrArg (·.coeff 1) k)) (by rw [← e, ← e, sub_eq_zero.mp z]))) univ)
  push_cast at this
  rw [Fintype.piFinset_univ, card_univ] at this
  refine le_trans (le_of_eq ?_) (this.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((totalDegree_sub _ _).trans (max_le (d a) (d b)))) (by positivity)))
  rw [pr, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; congr; funext c; simp [p, sub_eq_zero]
/-- the layer with n variables of the product tree over the leaves F, k layers above them -/
def pt (F : ℕ → K) : ℕ → ℕ → ℕ → K
  | 0, _, x => F x
  | k + 1, n, x => pt F k (n + 1) x * pt F k (n + 1) (x + 2 ^ n)
theorem pt_eq (F : ℕ → K) : ∀ k n x, pt F k n x = ∏ y ∈ range (2 ^ k), F (x + 2 ^ n * y)
  | 0, _, _ => by simp [pt]
  | k + 1, n, x => by
    rw [pt, pt_eq F k, pt_eq F k, ← prod_mul_distrib]
    refine Eq.trans (prod_congr rfl fun y _ => ?_) (sum_pow (M := Additive K) k fun y => F (x + 2 ^ n * y)).symm
    show _ = F _ * F _; congr 2 <;> ring
variable (s : Src K Cell)
noncomputable def ptree : ℕ → List K → K → IP Msg Cell (List K × K)
  | 0, c, v => .ret (c, v)
  | k + 1, c, v => (rounds (s.ch 1) 4 (fun rs v m r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1)) c.length [] v).bind fun r => send 4 fun m =>
      check (r.2 = dK m 0 * dK m 1) <| chal (s.ch 0) fun t => ptree k (r.1 ++ [t]) (dK m 0 + t * (dK m 0 + dK m 1))
/-- weights of the special slots, in round order: a zero bits, the slot bits, the word bit -/
def swT (a : ℕ) (c : List K) (de : K) : List (K × K) := eqP (List.replicate a 0) ++ (eqP c ++ [(1, de)])
theorem eqT_zero : ∀ a x, eqT (List.replicate a (0 : K)) x = if x = 0 then 1 else 0
  | 0, _ => rfl
  | a + 1, x => by rw [List.replicate_succ, eqT, eqT_zero a]; split_ifs <;> first | omega | simp
theorem sw_sum (a) {lb} {c : List K} (l : c.length = lb) (de) (G : ℕ → K) : ∑ p ∈ range (2 ^ (a + (lb + 1))), ten (swT a c de) p * G p = ∑ y ∈ range (2 ^ lb), eqT c y * (G (2 ^ a * y) + de * G (2 ^ a * (y + 2 ^ lb))) := by
  have : ∀ z, ∑ x ∈ range (2 ^ a), ten (swT a c de) (x + 2 ^ a * z) * G (x + 2 ^ a * z) = ten (eqP c ++ [(1, de)]) z * G (2 ^ a * z) := fun z => by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)) fun x m n => by rw [swT, ten_eq, List.length_replicate, (dm (mem_range.mp m) z).1, eqT_zero, if_neg n, zero_mul, zero_mul],
      swT, ten_eq, List.length_replicate, (dm (by positivity) z).1, (dm (by positivity) z).2, eqT_zero, if_pos rfl, one_mul, zero_add]
  rw [pow_add, sum_split, sum_congr rfl fun z _ => this z, pow_succ, sum_split, sum_range_succ, sum_range_one, ← sum_add_distrib]
  exact sum_congr rfl fun y m => by simp only [ten_eq, l, dm (mem_range.mp m)]; simp [ten]; ring
namespace Slot
variable (P : Slot K) (x : T3 K) (nJ : ℕ) (W : T2 K)
def G (g : ℕ → ℕ → K) (p : ℕ) : K := g 0 p * g 1 p + g 2 p
def Rg (om : ℕ → K) (g : ℕ → ℕ → K) : K := ∑ p ∈ range (2 ^ P.n), om p * (g 0 p * g 1 p + g 2 p)
/-- the tail with any weights om on the slots -/
noncomputable def tailG (om : ℕ → K) (rp : List K) (κ : ℕ → K) (v : K) : IP Msg Cell (Cl2 K) :=
  (rounds (s.ch 2) 48 (fun _ v m r => cub v (dK m) r) P.n [] v).bind fun r => send 64 fun m =>
  check (r.2 = mle r.1 om * (dK m 0 * dK m 1 + dK m 2) + mle r.1 κ * dK m 3) <| chal (s.chv 1 2) fun t =>
  (qrounds dK (s.ch 1) P.no (∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * dK m k)).bind fun c =>
  .ret ⟨c.2, fun u => mle c.1 fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r.1 fun p => P.F k p b u,
    push (range (2 ^ P.no) ×ˢ range (2 ^ P.ln)) (fun y => eqT c.1 y.1 * eqT rp y.2) fun y => P.pl y.2 y.1,
    fun u => mle c.1 fun b => mle rp fun j => x j b u⟩
variable (M : T2 K) (a lb : ℕ) (L : ℕ → K × K) (cf : Cell → Option (Fin 2 → K)) (cg : Cell → Option (K × (Fin P.n → K) × (Fin P.ln → K)))
/-- M q = the weights of test q on the slots; L = the list, filled with zeros -/
noncomputable def top : IP Msg Cell (Cl2 K) :=
  chal cf fun f => (ptree dK s (P.ln + lb) [] (∏ i ∈ range (2 ^ (P.ln + lb)), (f 0 + (L i).1 + f 1 * (L i).2))).bind fun t => chal cg fun c =>
  (rounds (s.ch 2) 48 (fun _ v m r => cub v (dK m) r) P.ln [] (c.1 * (t.2 + f 0))).bind fun r =>
  P.tailG dK s x (fun p => mle r.1 (eqT (List.ofFn c.2.2)) * ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn c.2.1) q * M q p + c.1 * mle r.1 (eqT (t.1.take P.ln)) * ten (swT a (t.1.drop P.ln) (f 1)) p) r.1 0 r.2
/-- the pair held by special slot J = client + 2^ln slot -/
def pair (J : ℕ) : K × K := (G (P.val (P.env x nJ W (J % 2 ^ P.ln))) (2 ^ a * (J / 2 ^ P.ln)), G (P.val (P.env x nJ W (J % 2 ^ P.ln))) (2 ^ a * (J / 2 ^ P.ln + 2 ^ lb)))
def Top : Prop := (∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, P.Rg (M q) (P.val (P.env x nJ W j)) = 0) ∧ (range (2 ^ (P.ln + lb))).val.map L = (range (2 ^ (P.ln + lb))).val.map (P.pair x nJ W a lb)
variable [Fintype Cell] {ε : ℝ} {s} (hs : s.OK ε)
theorem ptree_len : ∀ k c v, Safe 0 (fun o => o.1.length = c.length + k) (ptree dK s k c v)
  | 0, _, _ => rfl
  | k + 1, c, v => (safe_rounds0 le_rfl _ _ _).bind fun r l _ => safe_check fun _ => safe_chal0 le_rfl fun t => (ptree_len k _ _).mono fun o e => by rw [e]; simp [l]; omega
include hs
theorem ptree_safe (F : ℕ → K) : ∀ k c v, v ≠ mle c (pt F k c.length) → Safe ε (fun o => o.2 ≠ mle o.1 F) (ptree dK s k c v)
  | 0, _, _, h => h
  | k + 1, c, v, h => by
    let t : ℕ → ℕ → K := fun b y => pt F k (c.length + 1) (y + 2 ^ c.length * b)
    refine (safe_rounds (hs.d 1 (a := (2 : ℕ))) (fun n rs v => n + rs.length = c.length ∧ v ≠ eqv c (fun f : ℕ → K => f 0 * f 1) t n rs) (fun n rs v m i => ?_) _ [] _
      ⟨rfl, fun z => h (by rw [z, mle_eq]; simp [eqv, t, ip, pt])⟩).bind fun r w m => safe_check fun c1 => ?_
    · refine le_trans (pr_mono fun z e => ?_) (eq_step (d := 2) (h := fun r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1))
        (fun f hf => (hf _).mul (hf _)) (by omega) ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) ?_ i.2)
      · by_contra n; exact e ⟨by simp; omega, n⟩
      · linear_combination (c.getD rs.length 0 * (dK m 0 + dK m 1)) * two0 (K := K)
    have l : r.1.length = c.length := by simpa using w.2
    have u : ∀ b, folds r.1 (pt F k (c.length + 1)) b = mle r.1 (t b) := fun b => by rw [folds_eq, mle_eq, l]; rfl
    refine safe_chal (hs.d 0 (a := (1 : ℕ))) _ (Deg.pr (Deg.lin (dK m 0) (dK m 0 + dK m 1)) (fold_deg (folds r.1 (pt F k (c.length + 1))) 0) fun e => w.1.2 ?_) fun y n =>
      ptree_safe F k _ _ (by rwa [mle, folds_snoc, List.length_append, l])
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, u, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e0 e1
    rw [eqv_end _ _ l, c1]; beta_reduce; rw [← e0, ← e1]; linear_combination -(dK m 0 * dK m 0) * two0 (K := K)
theorem tailG_safe {om rp κ v} (hl : rp.length = P.ln) (h : v ≠ P.Rg om (P.val (P.fenv x nJ W rp)) + ip P.n κ (P.val (P.fenv x nJ W rp) 3)) :
    Safe ε (Cl2.False nJ W) (P.tailG dK s x om rp κ v) := by
  generalize hρ : P.fenv x nJ W rp = ρ at h
  refine (safe_rounds (hs.d 2 (a := (3 : ℕ))) (fun k rs v => v ≠ ∑ y ∈ range (2 ^ k), (folds rs om y *
    (folds rs (P.val ρ 0) y * folds rs (P.val ρ 1) y + folds rs (P.val ρ 2) y) + folds rs κ y * folds rs (P.val ρ 3) y)) (fun k rs v m i => ?_) P.n [] _
    (by simpa only [folds_nil, sum_add_distrib, Rg, ip] using h)).bind fun r w m => safe_check fun c1 => ?_
  · simp only [folds_snoc, not_not]
    refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _)))))
      (Deg.sum _ fun y _ => ((fold_deg _ y).mul (((fold_deg _ y).mul (fold_deg _ y)).add ((fold_deg _ y).le (by norm_num)))).add
        (((fold_deg _ y).mul (fold_deg _ y)).le (by norm_num))) fun e => i ?_
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, cub] at e0 e1
    rw [sum_pow, sum_add_distrib, ← e0, ← e1]
    linear_combination -(dK m 0 + dK m 1 + dK m 2) * two0 (K := K)
  refine safe_chal (hs.v 1 (by norm_num) (by norm_num)) _ (eq_nz (n := 2) (f := fun k => dK m k - mle r.1 (P.val ρ k)) ?_) fun t n => ?_
  · by_contra n; push Not at n
    simp only [sub_eq_zero] at n
    exact w.1 (by rw [c1, n 0 (by norm_num), n 1 (by norm_num), n 2 (by norm_num), n 3 (by norm_num)]; simp [mle])
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ u ∈ range (2 ^ 11), ip n (folds rs fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r.1 fun p => P.F k p b u)
    (folds rs fun b => ρ b u)) (fun n rs => Deg.sum _ fun u _ => by simpa using ip_deg _ _ _)
    (fun n rs => by simp only [folds_snoc, ip_succ n, sum_add_distrib]) fun e => n ?_).bind fun c z e => z.1 (e.trans ?_)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine e.trans ?_
    have : ∀ k, mle r.1 (P.val ρ k) = ∑ y ∈ range (2 ^ 11) ×ˢ range (2 ^ P.no), ρ y.2 y.1 * mle r.1 fun p => P.F k p y.2 y.1 := fun k => by
      simp only [mle, ← folds_sum, ← val_eq]
    simp only [this, sum_product, folds_nil, ip, mul_sum, sum_mul]
    rw [sum_comm (s := range (2 ^ 2))]; refine sum_congr rfl fun u _ => ?_
    rw [sum_comm (s := range (2 ^ 2))]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [ip, pow_zero, sum_range_one]
    refine sum_congr rfl fun u _ => congrArg _ ?_
    simp only [← hρ, fenv, env, Sf_push, sum_product, mle_eq, folds_eq, ip, z.2, hl, mul_sum, ← sum_add_distrib, mul_zero, add_zero]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable {cf cg}
theorem top_safe (n : P.n = a + (lb + 1)) (hf : Draw ε ((2 ^ (P.ln + lb) : ℕ) / Fintype.card K) cf) (hg : Draw ε ((P.n + P.ln) / Fintype.card K) cg) (h : ¬ P.Top x nJ W M a lb L) :
    Safe ε (Cl2.False nJ W) (P.top dK s x M a lb L cf cg) := by
  let V := fun j => P.val (P.env x nJ W j)
  have k0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  -- after the tree: the claim on the leaves is false, or a test fails
  have key : ∀ (f : Fin 2 → K) (t : List K × K), t.1.length = P.ln + lb → (t.2 ≠ mle t.1 (fun J => f 0 + (P.pair x nJ W a lb J).1 + f 1 * (P.pair x nJ W a lb J).2) ∨ ∃ j < 2 ^ P.ln, ∃ q < 2 ^ P.n, P.Rg (M q) (V j) ≠ 0) →
      Safe ε (Cl2.False nJ W) (chal cg fun c => (rounds (s.ch 2) 48 (fun _ v m r => cub v (dK m) r) P.ln [] (c.1 * (t.2 + f 0))).bind fun r =>
        P.tailG dK s x (fun p => mle r.1 (eqT (List.ofFn c.2.2)) * ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn c.2.1) q * M q p + c.1 * mle r.1 (eqT (t.1.take P.ln)) * ten (swT a (t.1.drop P.ln) (f 1)) p) r.1 0 r.2) := fun f t l y => by
    let om := fun (ν : Fin P.n → K) p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn ν) q * M q p
    let sw := ten (swT a (t.1.drop P.ln) (f 1))
    let B := ∑ j ∈ range (2 ^ P.ln), eqT (t.1.take P.ln) j * P.Rg sw (V j)
    have b : mle t.1 (fun J => f 0 + (P.pair x nJ W a lb J).1 + f 1 * (P.pair x nJ W a lb J).2) = f 0 + B := by
      have := sum_app (t.1.take P.ln) (t.1.drop P.ln) (m := P.ln) (n := lb) (by simp [l]) fun v J => v * ((P.pair x nJ W a lb J).1 + f 1 * (P.pair x nJ W a lb J).2)
      rw [List.take_append_drop, ← l, sum_comm] at this
      simp only [mle_eq, ip, add_assoc, mul_add (eqT _ _) (f 0), sum_add_distrib, ← sum_mul, sum_eq1, one_mul, this]
      refine congrArg _ (sum_congr rfl fun j m => ?_)
      rw [Rg, n]; refine Eq.trans ?_ (congrArg _ (sw_sum a (by simp [l]) (f 1) (G (V j))).symm)
      rw [mul_sum]; exact sum_congr rfl fun y _ => by simp only [pair, dm (mem_range.mp m), mul_assoc]; rfl
    refine safe_chal hg (fun c => c.1 * (t.2 + f 0) = ∑ j ∈ range (2 ^ P.ln), eqT (List.ofFn c.2.2) j * P.Rg (om c.2.1) (V j) + c.1 * B) ?_ fun c z => ?_
    · by_cases e : t.2 + f 0 = B
      · obtain ⟨j, hj, y⟩ := y.resolve_left fun y => y (by rw [b, ← e]; linear_combination -f 0 * two0 (K := K))
        refine pr_prod (by positivity) fun be => ?_
        rw [add_div]
        refine (pr_prod2 (by positivity) fun ν u => ?_).trans (add_le_add (eq_nz y) le_rfl)
        refine (pr_mono fun r z => by rw [e] at z; simpa using z).trans (eq_nz (f := fun j => P.Rg (om ν) (V j)) ⟨j, hj, fun z => u (Eq.trans ?_ z)⟩)
        simp only [Rg, om, sum_mul, mul_sum, mul_assoc]; exact sum_comm
      · rw [pr_swap]
        refine pr_prod (by positivity) fun c => (Deg.pr (Deg.id.mulc (t.2 + f 0)) (Deg.lin (∑ j ∈ range (2 ^ P.ln), eqT (List.ofFn c.2) j * P.Rg (om c.1) (V j)) B) fun z => e ?_).trans (by gcongr; exact_mod_cast (by omega : 1 ≤ P.n + P.ln))
        have e0 := congrFun z 0; have e1 := congrFun z 1; linear_combination e1 - e0
    have dg : ∀ (o : ℕ → K) (F : ℕ → ℕ → ℕ → K) j, Deg 2 fun r => P.Rg o fun k p => fold r (F k p) j := fun o F j => Deg.sum _ fun _ _ => Deg.cmul _ (((fold_deg _ _).mul (fold_deg _ _)).add ((fold_deg _ _).le (by norm_num)))
    refine (safe_rounds (hs.d 2 (a := (3 : ℕ))) (fun k rs v => v ≠ ∑ j ∈ range (2 ^ k), (folds rs (eqT (List.ofFn c.2.2)) j * P.Rg (om c.2.1) (fun k p => folds rs (V · k p) j) +
      c.1 * (folds rs (eqT (t.1.take P.ln)) j * P.Rg sw fun k p => folds rs (V · k p) j))) (fun k rs v m i => ?_) _ [] _ (by simpa only [folds_nil, sum_add_distrib, ← mul_sum] using z)).bind
      fun r w => P.tailG_safe dK x nJ W hs (by simpa using w.2) fun e => w.1 (e.trans ?_)
    · simp only [folds_snoc, not_not]
      refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))))) (Deg.sum _ fun y _ => ((fold_deg _ y).mul (dg _ _ _)).add (Deg.cmul _ ((fold_deg _ y).mul (dg _ _ _)))) fun e => i ?_
      have e0 := congrFun e 0; have e1 := congrFun e 1
      simp only [fold_zero, fold_one, cub] at e0 e1
      rw [sum_pow, sum_add_distrib, ← e0, ← e1]
      linear_combination -(dK m 0 + dK m 1 + dK m 2) * two0 (K := K)
    · simp only [pow_zero, sum_range_one, Rg, ← val_mle, mle, ip, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, mul_sum (range (2 ^ P.n)) _ (folds _ _ _), mul_sum (range (2 ^ P.n)) _ c.1, ← sum_add_distrib, om, sw, V]
      exact sum_congr rfl fun _ _ => by rw [← mul_sum]; ring
  by_cases e : (range (2 ^ (P.ln + lb))).val.map L = (range (2 ^ (P.ln + lb))).val.map (P.pair x nJ W a lb)
  · exact safe_chal0 hs.1 fun f => (Leafs.Safe.and (safe_true hs.1 _ fun _ => trivial) (ptree_len dK _ _ _)).bind fun t l => key f t (by simpa using l.2) (.inr (by by_contra y; push Not at y; exact h ⟨y, e⟩))
  · exact safe_chal hf _ (fp_pr e) fun f y => (Leafs.Safe.and (ptree_safe dK hs _ _ _ _ (by simpa [mle, pt_eq] using y)) (ptree_len dK _ _ _)).bind fun t l => key f t (by simpa using l.2) (.inl l.1)
end Slot
#print axioms Slot.top_safe
end TowerProofs
