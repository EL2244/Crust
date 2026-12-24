import TowerProofs.BatchRingSwitch
/-! Layer steps and the layered gate argument, for any depth and any 0/1 gate forms. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) (s : Src K Cell)
structure LC (K : Type) where (om RV TH : ℕ → K)
abbrev T3 (K : Type) := ℕ → ℕ → ℕ → K
def rev3 (j : ℕ) : ℕ := j % 2 * 4 + j / 2 % 2 * 2 + j / 4 % 2
def rev6 (j : ℕ) : ℕ := rev3 j * 8 + rev3 (j / 8)
theorem sum_rev3 (f : ℕ → K) : ∑ j ∈ range 8, f (rev3 j) = ∑ j ∈ range 8, f j := by simp [sum_range_succ, rev3]; ring
theorem rev6_inv : ∀ i < 64, rev6 i < 64 ∧ rev6 (rev6 i) = i := by decide
theorem sum_rev6 (f : ℕ → K) : ∑ j ∈ range 64, f (rev6 j) = ∑ j ∈ range 64, f j :=
  sum_nbij' rev6 rev6 (fun i h => by simpa using (rev6_inv i (by simpa using h)).1) (fun i h => by simpa using (rev6_inv i (by simpa using h)).1)
    (fun i h => (rev6_inv i (by simpa using h)).2) (fun i h => (rev6_inv i (by simpa using h)).2) fun _ _ => rfl
def cub (v : K) (m : ℕ → K) (r : K) : K := m 0 + r * (v + m 1 + m 2 + r * (m 1 + r * m 2))
theorem two0 : (2 : K) = 0 := CharTwo.two_eq_zero
namespace LC
variable (C : LC K)
def lag (m : ℕ) (z : K) (d : ℕ) : K := ∏ e ∈ (range (2 ^ m)).erase d, (z - C.om e)
structure OK : Prop where
  n7 : ∀ d < 128, C.lag 7 (C.om d) d = 1
  n8 : ∀ d < 256, C.lag 8 (C.om d) d = 1
  one : ∑ i ∈ range 4, C.RV i = 1
  tr : ∀ i < 4, ∀ k < 4, ∀ l < 4, ∑ j ∈ range 8, (C.TH i * (C.RV k * C.RV l)) ^ 2 ^ j = if k = i ∧ l = i then 1 else 0
def skip (z : K) (X : T3 K) (y : ℕ) : K := ∑ d ∈ range 128, C.lag 7 z d * ∑ i ∈ range 4, C.RV i * X i d y
def cj (ga : K) (τ o : ℕ → K) (j d : ℕ) : K := ga ^ j * ((∑ i ∈ range 4, τ i ^ 2 ^ j * C.TH i) * o d ^ 2 ^ j)
def bv (A : ℕ → K) (v : K) (m : ℕ → K) : ℕ → K
  | 0 => (v + ∑ d ∈ range 127, A (d + 1) * m d) / A 0
  | d + 1 => m d
/-- the layer steps; output z, the round coins, the three values -/
noncomputable def core (n : ℕ) (τ o Wt : ℕ → K) (v : K) : IP Msg Cell (K × List K × (ℕ → K)) :=
  send 112 fun m => chal (s.ch 3) fun ga =>
  (qrounds dK (s.ch 1) 3 (∑ j ∈ range 8, ga ^ j * if j < 7 then dK m j else v ^ 2 ^ 7 + ∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j))).bind fun c =>
  send 4064 fun m => let A := fun d => mle c.1 fun j => C.cj ga τ o (rev3 j) d
  check (A 0 ≠ 0) <| chal (s.ch 8) fun z =>
  (rounds (s.ch 2) 48 (fun _ v m r => cub v (dK m) r) n []
    (∑ d ∈ range 256, C.lag 8 z d * if d < 255 then bv A c.2 (dK m) d else ∑ e ∈ range 255, bv A c.2 (dK m) e)).bind fun r =>
  send 48 fun m => check (r.2 = mle r.1 (fun y => ∑ j ∈ range 8, eqT c.1 j * Wt y ^ 2 ^ rev3 j) * (dK m 0 * dK m 1 + dK m 2)) (.ret (z, r.1, dK m))
def CF (n : ℕ) (τ o Wt : ℕ → K) (X : T3 K) : K := ∑ d ∈ range 128, o d * ∑ i ∈ range 4, τ i * ip n Wt (X i d)
theorem lag_deg (m d) (h : d < 2 ^ m) : Deg (2 ^ m - 1) fun z => C.lag m z d := by
  have := Deg.prod ((range (2 ^ m)).erase d) (f := fun e z => z - C.om e) fun e _ => Deg.id.sub (Deg.const _)
  rwa [card_erase_of_mem (mem_range.mpr h), card_range] at this
theorem lag_sum {m d} (h : d < 2 ^ m) (n : C.lag m (C.om d) d = 1) (b : ℕ → K) : ∑ e ∈ range (2 ^ m), C.lag m (C.om d) e * b e = b d := by
  rw [sum_eq_single d, n, one_mul]
  · intro e _ ne; rw [lag, prod_eq_zero (i := d) (by simp [ne.symm, h]) (sub_self _), zero_mul]
  · simp [h]
theorem skip_deg (X y) : Deg 127 fun z => C.skip z X y := Deg.sum _ fun d h => (C.lag_deg 7 d (mem_range.mp h)).mulc _
variable {C} (hC : C.OK)
include hC
theorem skip_om {d} (h : d < 128) (X y) : C.skip (C.om d) X y = ∑ i ∈ range 4, C.RV i * X i d y := C.lag_sum (m := 7) h (hC.n7 d h) _
theorem trace {a b : ℕ → K} (ha : ∀ i, Bit (a i)) (hb : ∀ i, Bit (b i)) {i} (h : i < 4) :
    ∑ j ∈ range 8, (C.TH i * ((∑ k ∈ range 4, C.RV k * a k) * ∑ l ∈ range 4, C.RV l * b l)) ^ 2 ^ j = a i * b i := by
  have : ∀ j, (C.TH i * ((∑ k ∈ range 4, C.RV k * a k) * ∑ l ∈ range 4, C.RV l * b l)) ^ 2 ^ j
      = ∑ k ∈ range 4, ∑ l ∈ range 4, a k * b l * (C.TH i * (C.RV k * C.RV l)) ^ 2 ^ j := fun j => by
    rw [sum_mul_sum]; simp only [mul_sum, fr_sum, mul_pow, (ha _).pow, (hb _).pow]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [this]; rw [sum_comm]
  rw [sum_congr rfl fun k hk => by
    rw [sum_comm, sum_congr rfl fun l hl => by rw [← mul_sum, hC.tr i h k (mem_range.mp hk) l (mem_range.mp hl)]]]
  simp [ite_and, h]
theorem trace1 {a : ℕ → K} (ha : ∀ i, Bit (a i)) {i} (h : i < 4) : ∑ j ∈ range 8, (C.TH i * ∑ k ∈ range 4, C.RV k * a k) ^ 2 ^ j = a i := by
  simpa [hC.one] using trace hC ha (b := fun _ => 1) (fun _ => .inr rfl) h
variable [Fintype Cell] {ε : ℝ} {s} (hs : s.OK ε)
include hs
theorem core_safe {A B D : T3 K} (hA : ∀ i d y, Bit (A i d y)) (hB : ∀ i d y, Bit (B i d y)) (hD : ∀ i d y, Bit (D i d y)) {n τ o Wt v}
    (h : v ≠ CF n τ o Wt fun i d y => A i d y * B i d y + D i d y) :
    Safe ε (fun a => a.2.1.length = n ∧ ¬ (a.2.2 0 = mle a.2.1 (C.skip a.1 A) ∧ a.2.2 1 = mle a.2.1 (C.skip a.1 B) ∧ a.2.2 2 = mle a.2.1 (C.skip a.1 D)))
      (C.core dK s n τ o Wt v) := by
  let M := fun j z => ∑ y ∈ range (2 ^ n), Wt y ^ 2 ^ j * (C.skip z A y * C.skip z B y + C.skip z D y)
  let Y := fun j => ∑ d ∈ range 128, (∑ i ∈ range 4, τ i ^ 2 ^ j * C.TH i) * o d ^ 2 ^ j * M j (C.om d)
  have key : ∑ j ∈ range 8, Y j ^ 2 ^ (7 - j) = (CF n τ o Wt fun i d y => A i d y * B i d y + D i d y) ^ 2 ^ 7 := by
    simp only [Y, M, CF, ip, sum_mul, mul_sum, fr_sum]
    rw [sum_comm]; refine sum_congr rfl fun d hd => ?_
    rw [sum_comm, sum_comm (s := range 4)]; refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
    have hd := mem_range.mp hd; have hi := mem_range.mp hi
    rw [mul_pow, mul_pow, mul_pow, (((hA i d y).mul (hB i d y)).add (hD i d y)).pow, ← trace hC (hA · d y) (hB · d y) hi, ← trace1 hC (hD · d y) hi,
      ← sum_add_distrib, ← sum_range_reflect _ 8]
    simp only [skip_om hC hd, mul_sum (range 8)]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have p : ∀ x : K, (x ^ 2 ^ (8 - 1 - j)) ^ 2 ^ j = x ^ 2 ^ 7 := fun x => by rw [← pow_mul, ← pow_add]; congr 2; omega
    rw [show 7 - (8 - 1 - j) = j by omega, ← add_pow_char_pow, ← mul_add]
    simp only [mul_pow, p]; ring
  intro m
  refine safe_chal (hs.d 3) _ (pow_ne (n := 8) (a := fun j => if j < 7 then dK m j else v ^ 2 ^ 7 + ∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j)) (b := Y) (m := 7)
    (ex_ne (F := fun j x => x ^ 2 ^ (7 - j)) fun e => h (LeafProofGame.frob_inj 7 ?_)) (by norm_num)) fun ga x => ?_
  · rw [key, sum_range_succ, sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]] at e
    simp only [lt_irrefl, if_false, Nat.sub_self, pow_zero, pow_one] at e ⊢
    linear_combination e - (∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j)) * two0 (K := K)
  refine (qrounds_safe dK (hs.d 1) (fun k rs => ∑ d ∈ range 128, ip k (folds rs fun j => C.cj ga τ o (rev3 j) d) (folds rs fun j => M (rev3 j) (C.om d)))
    (fun k rs => Deg.sum _ fun d _ => by simpa using ip_deg _ _ _)
    (fun k rs => by simp only [folds_snoc, ip_succ k, sum_add_distrib]) (fun e => x (e.trans ?_))).bind fun c y m => safe_check fun a0 => ?_
  · simp only [ip, folds_nil, Y, mul_sum (range 128)]; rw [sum_comm (s := range 8)]
    exact sum_congr rfl fun d _ => (sum_rev3 fun j => C.cj ga τ o j d * M j (C.om d)).trans (sum_congr rfl fun j _ => by simp only [cj]; ring)
  set A' := fun d => mle c.1 fun j => C.cj ga τ o (rev3 j) d
  have d1 : Deg 255 fun z => ∑ d ∈ range 256, C.lag 8 z d * if d < 255 then bv A' c.2 (dK m) d else ∑ e ∈ range 255, bv A' c.2 (dK m) e :=
    Deg.sum _ fun d h => (C.lag_deg 8 d (mem_range.mp h)).mulc _
  have d2 : Deg 255 fun z => ∑ j ∈ range 8, eqT c.1 j * M (rev3 j) z := Deg.sum _ fun j _ => Deg.cmul _ (Deg.sum _ fun y _ =>
    Deg.cmul _ ((((C.skip_deg A y).mul (C.skip_deg B y)).le (by norm_num)).add ((C.skip_deg D y).le (by norm_num))))
  refine safe_chal (hs.d 8) _ (d1.pr d2 fun e => y.1 ?_) fun z x => ?_
  · have : ∀ d < 128, bv A' c.2 (dK m) d = mle c.1 fun j => M (rev3 j) (C.om d) := fun d hd => by
      have := (C.lag_sum (m := 8) (by omega) (hC.n8 d (by omega)) _).symm.trans (congrFun e (C.om d))
      rw [if_pos (by omega)] at this
      rw [this, mle_eq, y.2]; rfl
    simp only [ip, pow_zero, sum_range_one]
    rw [sum_congr rfl fun d hd => show _ = A' d * bv A' c.2 (dK m) d by rw [this d (mem_range.mp hd)]; rfl, sum_range_succ']
    simp only [bv]; rw [mul_div_cancel₀ _ a0]
    linear_combination -(∑ d ∈ range 127, A' (d + 1) * dK m d) * two0 (K := K)
  set G := fun y => ∑ j ∈ range 8, eqT c.1 j * Wt y ^ 2 ^ rev3 j
  refine (safe_rounds (hs.d 2 (a := (3 : ℕ))) (fun k rs v => v ≠ ∑ y ∈ range (2 ^ k), folds rs G y *
    (folds rs (C.skip z A) y * folds rs (C.skip z B) y + folds rs (C.skip z D) y)) (fun k rs v m i => ?_) n [] _ fun e => x (e.trans ?_)).bind
    fun r w m => safe_check fun c1 => ⟨by simpa using w.2, fun ⟨e0, e1, e2⟩ => w.1 ?_⟩
  · simp only [folds_snoc, not_not]
    refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _)))))
      (Deg.sum _ fun y _ => (fold_deg _ y).mul (((fold_deg _ y).mul (fold_deg _ y)).add ((fold_deg _ y).le (by norm_num)))) fun e => i ?_
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, cub] at e0 e1
    rw [sum_pow, sum_add_distrib, ← e0, ← e1]
    linear_combination -(dK m 0 + dK m 1 + dK m 2) * two0 (K := K)
  · simp only [folds_nil, G, M, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
  · simp only at e0 e1 e2
    rw [c1, e0, e1, e2]; simp [mle]
/-- a nonzero bit table survives the fold -/
theorem core_nz {R : T3 K} (hR : ∀ i d y, Bit (R i d y)) {n τ o Wt v} (h : ∃ i < 4, ∃ d < 128, ∃ y < 2 ^ n, R i d y ≠ 0) :
    Safe ε (fun a => a.2.1.length = n ∧ mle a.2.1 (C.skip a.1 R) ≠ 0) (C.core dK s n τ o Wt v) := by
  obtain ⟨i, hi, d, hd, y, hy, h⟩ := h
  refine fun m => safe_chal0 hs.1 fun ga => (safe_true hs.1 _ fun _ => trivial).bind fun c _ m => safe_check fun _ => ?_
  refine safe_chal (hs.d 8) _ ((C.skip_deg R y).pr (Deg.const 0) fun e => h ?_) fun z x => ?_
  · have := congrFun e (C.om d)
    simp only [skip_om hC hd] at this
    rw [← trace1 hC (hR · d y) hi, this]; simp
  refine (safe_rounds (hs.d 2 (a := 1)) (fun k rs _ => ∃ y < 2 ^ k, folds rs (C.skip z R) y ≠ 0) (fun k rs v m i => ?_) n [] _ ⟨y, hy, x⟩).bind
    fun r w m => safe_check fun _ => ⟨by simpa using w.2, by simpa [mle] using w.1⟩
  simp only [folds_snoc]; exact fold_nz (by rwa [pow_succ'] at i)
omit hC in
theorem core_len {n τ o Wt v} : Safe ε (fun a => a.2.1.length = n) (C.core dK s n τ o Wt v) :=
  fun _ => safe_chal0 hs.1 fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun _ _ _ => safe_check fun _ => safe_chal0 hs.1 fun _ =>
    (safe_rounds0 hs.1 n [] _).bind fun r w _ => safe_check fun _ => by simpa [Safe] using w
end LC
#print axioms LC.core_safe
#print axioms LC.core_nz
end TowerProofs
