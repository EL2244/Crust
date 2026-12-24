import WideSignerLink.ParameterInstance
/-! A uniform output passes the signer's test at type 4 (digit sum 84, digits inside the windows) with chance at least 2^-11. -/
open Classical Finset BigOperators
namespace WideSignerLink
open TowerField CompiledCircuits HashSigs WordSigSet
open Leaf hiding digit
/-- the signer's test on an output at type 4: digit sum 84, and digits inside the windows -/
def fits (o : Dg) : Bool := sumOk 84 (digits o) && win 77 84 (digits o) 0 0 77
def inWin (i j δ : ℕ) : Bool := δ == 0 || base 77 84 (j + δ - 1) ≤ i && i < base 77 84 (j + δ - 1) + 15
/-- the test on a list of digits, from chain i and row j; the slack digit is what the sum leaves -/
def fitsL : List ℕ → ℕ → ℕ → Bool
  | [], i, j => j ≤ 84 && 81 ≤ j && inWin i j (84 - j)
  | δ :: l, i, j => inWin i j δ && fitsL l (i + 1) (j + δ)
theorem win_of {y : Dg} {a : ℕ → ℕ} : ∀ n i j, (∀ k < i + n, digit y k = a k) → fitsL ((List.range' i n).map a) i j →
    let s := j + ∑ k ∈ range n, a (i + k); 81 ≤ s ∧ s ≤ 84 ∧ (digit y (i + n) = 84 - s → win 77 84 y i j (n + 1))
  | 0, i, j, _, h => by
    simp only [List.range'_zero, List.map_nil, fitsL, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by simpa using h.1.2, by simpa using h.1.1, fun e => ?_⟩
    simp only [range_zero, sum_empty, Nat.add_zero] at e
    simp only [win, e, Bool.and_eq_true, beq_iff_eq]; exact ⟨h.2, by omega⟩
  | n + 1, i, j, d, h => by
    simp only [List.range'_succ, List.map_cons, fitsL, Bool.and_eq_true] at h
    have r := win_of n (i + 1) _ (fun k m => d k (by omega)) h.2
    have s : ∑ k ∈ range (n + 1), a (i + k) = ∑ k ∈ range n, a (i + 1 + k) + a i := by
      rw [sum_range_succ']; exact congrArg (· + _) (sum_congr rfl fun k _ => congrArg a (by omega))
    rw [show i + 1 + n = i + (n + 1) by omega] at r; simp only [s] at r ⊢
    refine ⟨by omega, by omega, fun e => ?_⟩
    rw [win, d i (by omega), Bool.and_eq_true]; exact ⟨h.1, r.2.2 (by omega)⟩
theorem tot_low {n y} (l : Low (n + 1 - 65 + 1) y) (h : 64 ≤ n) (g : n < 128) : tot y = ∑ i ∈ range (n + 1), digit y i := by
  rw [sum_digit]; refine (sum_subset (range_subset_range.2 g) fun i _ m => ?_).symm
  have := l.digit (v := n + 1) (by omega) (show n + 1 ≤ i by simpa using m)
  rw [digit, this.1, this.2]; rfl
theorem digit_put {s t x k} (h : k < 76) : digit (put 77 s t x) k = digit x k := by
  have : ∀ (u v : K) (b : Bool), bt u (v ^^^ if b then .twoPow 64 (77 - 65) else 0) k = bt u v k := fun u v b => by
    unfold bt; split; rfl; cases b <;> simp [show 12 ≠ k - 64 by omega, show k - 64 ≠ 12 by omega]
  simp only [digit, put, this]
theorem fits_of {o : Dg} (h : fitsL ((List.range' 0 76).map (digit (cut 77 o))) 0 0) : fits o := by
  have r := win_of (y := digits o) 76 0 0 (fun k m => digit_put (by omega)) h
  have t : tot (cut 77 o) = ∑ i ∈ range 76, digit (cut 77 o) i := tot_low (n := 75) (cut_low 77 o) (by decide) (by decide)
  simp only [Nat.zero_add, ← t] at r
  have s := (slack_iff o).2 ⟨r.1, r.2.1⟩
  have u : tot (digits o) = ∑ i ∈ range 77, digit (digits o) i := tot_low (n := 76) (put_ok (by decide) (cut_low 77 o) _ _).1 (by decide) (by decide)
  rw [sum_range_succ, sum_congr (f := digit (digits o)) (g := digit (cut 77 o)) rfl fun k m => digit_put (mem_range.1 m), ← t, beq_iff_eq.1 s] at u
  exact Bool.and_eq_true_iff.2 ⟨s, r.2.2 (by omega)⟩
/-- how many lists of n digits pass -/
noncomputable def cnt (n i j : ℕ) : ℕ := #{a : Fin n → Fin 4 | fitsL (List.ofFn fun k => (a k).1) i j}
theorem cnt_succ (n i j) : cnt (n + 1) i j = ∑ δ : Fin 4, if inWin i j δ then cnt n (i + 1) (j + δ) else 0 := by
  rw [cnt, card_filter, ← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun δ _ => ?_
  rw [cnt, card_filter]
  by_cases h : inWin i j δ <;> simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, fitsL, h, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, sum_const_zero]
def force {α} (k : List ℕ → α) : List ℕ → α
  | [] => k []
  | x :: l => Nat.rec (force (fun l => k (0 :: l)) l) (fun m _ => force (fun l => k ((m + 1) :: l)) l) x
theorem force_eq {α} : ∀ l (k : List ℕ → α), force k l = k l
  | [], _ => rfl
  | x :: l, k => by cases x <;> exact force_eq l _
def row (i : ℕ) (t : List ℕ) : List ℕ := (List.range 85).map fun j => ∑ δ : Fin 4, if inWin i j δ then t.getD (j + δ) 0 else 0
/-- the table of counts by row, from the last chain back to the first -/
def back : ℕ → List ℕ → ℕ
  | 0, t => t.getD 0 0
  | i + 1, t => force (back i) (row i t)
theorem back_le : ∀ i n t, (∀ j, t.getD j 0 ≤ cnt n i j) → back i t ≤ cnt (n + i) 0 0
  | 0, _, _, h => h 0
  | i + 1, n, t, h => by
    rw [back, force_eq, ← Nat.add_assoc, Nat.add_right_comm]
    refine back_le i (n + 1) _ fun j => ?_
    rw [row, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases m : j < 85
    · rw [List.getElem?_range m, cnt_succ]; exact sum_le_sum fun δ _ => by split; exact h _; rfl
    · rw [List.getElem?_eq_none (by simpa using m)]; exact Nat.zero_le _
theorem cnt_ge : 2 ^ 141 ≤ cnt 76 0 0 := by
  refine le_trans (b := back 76 ((List.range 85).map fun j => (fitsL [] 76 j).toNat)) (by decide +kernel) (back_le 76 0 _ fun j => ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases m : j < 85
  · rw [List.getElem?_range m]; cases h : fitsL [] 76 j <;> simp [cnt, h]
  · rw [List.getElem?_eq_none (by simpa using m)]; exact Nat.zero_le _
theorem pr_via {Ω A : Type} [Fintype Ω] [Fintype A] (d : Ω → A) {G : A → Prop} [DecidablePred G] {E : Ω → Prop} {p : ℝ} {n : ℕ} (h : 0 ≤ p) (f : ∀ a, pr (d · = a) ≤ p)
    (s : ∀ o, G (d o) → E o) (c : n ≤ #{a | G a}) : pr (¬ E ·) ≤ (Fintype.card A - n) * p := by
  refine (pr_mono (F := fun o => ∃ a ∈ ({a | ¬ G a} : Finset A), d o = a) fun o h => ⟨_, mem_filter.2 ⟨mem_univ _, mt (s o) h⟩, rfl⟩).trans
    ((pr_exists_mem ..).trans ((sum_le_card_nsmul _ _ _ fun a _ => f a).trans ?_))
  have := card_filter_add_card_filter_not (s := (univ : Finset A)) G
  rw [nsmul_eq_mul, ← card_univ, ← this]; refine mul_le_mul_of_nonneg_right ?_ h
  have := (Nat.cast_le (α := ℝ)).2 c; push_cast; linarith
def dig (o : Dg) (k : Fin 76) : Fin 4 := ⟨digit (cut 77 o) k, Nat.lt_succ_of_le (digit3 ..)⟩
theorem dig_list (o) : (List.ofFn fun k => (dig o k).1) = (List.range' 0 76).map (digit (cut 77 o)) :=
  List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range']) fun i _ _ => by
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range', dig, Nat.zero_add, Nat.one_mul]
theorem dig_cut {o x} (h : dig o = dig x) : cut 77 o = cut 77 x := by
  have g : ∀ i < 76, digit (cut 77 o) i = digit (cut 77 x) i := fun i m => congrArg (·.1) (congrFun h ⟨i, m⟩)
  have t : ∀ o, tot (cut 77 o) = ∑ i ∈ range 76, digit (cut 77 o) i := fun o => tot_low (n := 75) (cut_low 77 o) (by decide) (by decide)
  exact digit_gt (v := 76) (d := tot (cut 77 o)) (by decide) (cut_low 77 o) (beq_iff_eq.2 rfl) (by rw [t, t, sum_congr rfl fun i m => g i (mem_range.1 m)])
    (List.any_eq_false.2 fun i m e => (g i (List.mem_range.1 m)).not_gt (of_decide_eq_true e))
theorem pr_dig (a) : pr (dig · = a) ≤ 1 / 2 ^ 152 := by
  by_cases e : ∃ o, dig o = a; swap
  · rw [pr_false (not_exists.1 e)]; positivity
  obtain ⟨x, rfl⟩ := e
  have := QuantumVerifier.pr_cut (S := Set.of realC Z std) (cut 77 x)
  rw [show (Set.of realC Z std).v = 77 from rfl, show 2 * (77 - 1) = 152 from rfl] at this
  exact (pr_mono fun o => dig_cut).trans this
/-- a uniform output fails the test at type 4 with chance at most 1 - 2^-11 -/
theorem pr_unfit : pr (fun o : Dg => ¬ fits o) ≤ 1 - 1 / 2 ^ 11 := by
  refine (pr_via dig (G := fun a => fitsL (List.ofFn fun k => (a k).1) 0 0) (by positivity) pr_dig (fun o h => fits_of ?_) cnt_ge).trans ?_
  · rw [← dig_list]; exact h
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
end WideSignerLink
#print axioms WideSignerLink.pr_unfit
