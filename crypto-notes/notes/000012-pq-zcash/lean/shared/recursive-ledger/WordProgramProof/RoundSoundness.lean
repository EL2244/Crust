import TowerProofs.SeededPin
/-! Three kinds of rounds: eq rounds, plain rounds, switch rounds. Each keeps a false claim false. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open IP
variable {K Msg Cell : Type} [Field K] (dK : Msg → ℕ → K)
def stE (ta rs : List K) (s : K) (m : Msg) (r : K) : K := s + (ta.getD rs.length 0 + r) * dK m 0 + (ta.getD rs.length 0 + r ^ 2) * dK m 1
def stP (_ : List K) (s : K) (m : Msg) (r : K) : K := dK m 0 + r * (s + dK m 1) + r ^ 2 * dK m 1
def stS (rs : List K) (s : K) (m : Msg) (x : K) : K := s + dK m 0 + x * dK m 0 ^ 2 ^ 2 ^ rs.length
/-- weights of the pads of eq rounds, of plain rounds -/
def ew (ta rs : List K) : List K := rs.zipIdx.flatMap fun x => [ta.getD x.2 0 + x.1, ta.getD x.2 0 + x.1 ^ 2]
def pw (rs : List K) : List K := rs.foldl (fun l r => l.map (r * ·) ++ [1, r + r ^ 2]) []
/-- term k after the switch rounds sg -/
def cs (sg : List K) (k : ℕ) (c : K) : K := sg.zipIdx.foldl (fun c x => if k.testBit x.2 then x.1 * c ^ 2 ^ 2 ^ x.2 else c) c
theorem pdot_add (a b : List K) (p : ℕ → K) : pdot (a ++ b) p = pdot a p + pdot b fun i => p (a.length + i) := by
  simp only [pdot, dot, List.length_append, sum_range_add]
  congr 1 <;> refine sum_congr rfl fun i m => ?_
  · rw [List.getD_append _ _ _ _ (mem_range.mp m)]
  · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
theorem pdot_map (x : K) (a : List K) (p : ℕ → K) : pdot (a.map (x * ·)) p = x * pdot a p := by
  simp only [pdot, dot, List.length_map, mul_sum]
  exact sum_congr rfl fun i m => by have := mem_range.mp m; simp [List.getD_eq_getElem?_getD, this, mul_assoc]
theorem pdot2 (a b : K) (p : ℕ → K) : pdot [a, b] p = a * p 0 + b * p 1 := by simp [pdot, dot, sum_range_succ]
theorem pw_snoc (rs : List K) (r) : pw (rs ++ [r]) = (pw rs).map (r * ·) ++ [1, r + r ^ 2] := by simp [pw]
theorem pw_len (rs : List K) : (pw rs).length = 2 * rs.length := by induction rs using List.reverseRecOn <;> simp [pw_snoc, *, mul_add]; rfl
theorem ew_snoc (ta rs : List K) (r) : ew ta (rs ++ [r]) = ew ta rs ++ [ta.getD rs.length 0 + r, ta.getD rs.length 0 + r ^ 2] := by simp [ew, List.zipIdx_append]
theorem ew_len (ta rs : List K) : (ew ta rs).length = 2 * rs.length := by induction rs using List.reverseRecOn <;> simp [ew_snoc, *, mul_add]; rfl
theorem cs_snoc (sg : List K) (x k c) : cs (sg ++ [x]) k c = if k.testBit sg.length then x * cs sg k c ^ 2 ^ 2 ^ sg.length else cs sg k c := by simp [cs, List.zipIdx_append]
theorem cs_mul (sg : List K) (k c x) : cs sg k (c * x) = cs sg k c * x ^ 2 ^ (k % 2 ^ sg.length) := by
  induction sg using List.reverseRecOn with
  | nil => simp [cs, Nat.mod_one]
  | append_singleton l y ih =>
    rw [cs_snoc, cs_snoc, ih, List.length_append, List.length_singleton, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases k.testBit l.length <;> simp [mul_pow, ← pow_mul, pow_add, mul_assoc]
variable [Fintype K] [CharP K 2] [Fintype Cell] {ε : ℝ} {ch : Cell → Option K} {dK} {len : ℕ}
theorem plain {ι : Type} (h : Draw ε ((2 : ℕ) / Fintype.card K) ch) (J : Finset ι) (a b : ι → ℕ → K) (p : ℕ → K) (R κ : K) {n s} (e : s ≠ ∑ j ∈ J, ip n (a j) (b j) + R + if n = 0 then κ else 0) :
    Safe ε (fun o => o.2 ≠ ∑ j ∈ J, mle o.1 (a j) * mle o.1 (b j) + (o.1.prod * R + pdot (pw o.1) p) + κ ∧ o.1.length = n) (rounds ch len (stP dK) n [] s) := by
  refine (safe_rounds h (fun n rs s => s ≠ ∑ j ∈ J, ip n (folds rs (a j)) (folds rs (b j)) + (rs.prod * R + pdot (pw rs) p) + if n = 0 then κ else 0) (fun n rs s m i => ?_) n [] s
    (by simpa [pw, pdot, dot] using e)).mono fun o x => ⟨by simpa [ip, mle] using x.1, by simpa using x.2⟩
  simp only [not_not, folds_snoc, pw_snoc, pdot_add, pdot_map, pdot2, List.prod_append, List.prod_singleton, List.length_map, stP]
  have d2 : ∀ c : K, Deg 2 fun r : K => r * c := fun c => (Deg.id.mulc c).le one_le_two
  refine Deg.pr (((Deg.const _).add (d2 _)).add ((Deg.pow 2).mulc _)) ((((Deg.sum _ fun j _ => Deg.sum _ fun x _ => (fold_deg _ x).mul (fold_deg _ x))).add
    ((((Deg.id.cmul _).mulc _).le one_le_two).add ((d2 _).add ((Deg.const _).add (((Deg.id.le one_le_two).add (Deg.pow 2)).mulc _))))).add (Deg.const _)) fun z => i ?_
  have := congrArg₂ (· + ·) (congrFun z 0) (congrFun z 1)
  simp only [ip, fold_zero, fold_one] at this
  simp only [ip, sum_pow, sum_add_distrib, Nat.succ_ne_zero, if_false]
  linear_combination this + (p ((pw rs).length + 0) + p ((pw rs).length + 1) + (if n = 0 then κ else 0) - dK m 0 - dK m 1) * CharTwo.two_eq_zero (R := K)
theorem eqr (h : Draw ε ((2 : ℕ) / Fintype.card K) ch) (x : ℕ → K) (A B C : ℕ → ℕ → K) (p : ℕ → K) {ta : List K} {N} (e : 0 ≠ mle ta fun c => ∑ l ∈ range N, x l * (A l c * B l c + C l c)) :
    Safe ε (fun o => o.2 ≠ ∑ l ∈ range N, x l * (mle o.1 (A l) * mle o.1 (B l) + mle o.1 (C l)) + pdot (ew ta o.1) p ∧ o.1.length = ta.length) (rounds ch len (stE dK ta) ta.length [] 0) := by
  refine (safe_rounds h (fun n rs s => rs.length + n = ta.length ∧ s ≠ ip n (eqT (ta.drop rs.length)) (fun c => ∑ l ∈ range N, x l * (folds rs (A l) c * folds rs (B l) c + folds rs (C l) c)) + pdot (ew ta rs) p)
    (fun n rs s m i => ?_) _ [] 0 ⟨by simp, by simpa [ew, pdot, dot, mle_eq] using e⟩).mono fun o y => ⟨by simpa [ip, mle, show o.1.length = ta.length from y.1.1, eqT] using y.1.2, y.1.1⟩
  obtain ⟨l, i⟩ := i
  have u : rs.length < ta.length := by omega
  rw [List.drop_eq_getElem_cons u] at i
  simp only [List.length_append, List.length_singleton, show rs.length + 1 + n = ta.length by omega, true_and, not_not, folds_snoc, ew_snoc, pdot_add, pdot2, stE, List.getD_eq_getElem _ _ u]
  have d1 : ∀ c : K, Deg 2 fun r : K => (ta[rs.length] + r) * c := fun c => (((Deg.const _).add Deg.id).mulc c).le one_le_two
  have d2 : ∀ c : K, Deg 2 fun r : K => (ta[rs.length] + r ^ 2) * c := fun c => ((Deg.const _).add (Deg.pow 2)).mulc c
  refine Deg.pr (((Deg.const _).add (d1 _)).add (d2 _)) ((Deg.sum _ fun c _ => (Deg.sum _ fun j _ => (((fold_deg _ c).mul (fold_deg _ c)).add ((fold_deg _ c).le one_le_two)).cmul _).cmul _).add
    ((Deg.const _).add ((d1 _).add (d2 _)))) fun z => i ?_
  have z0 := congrFun z 0; have z1 := congrFun z 1
  simp only [ip, fold_zero, fold_one] at z0 z1
  simp only [ip, sum_pow, sum_add_distrib, eqT, Nat.mul_mod_right, Nat.mul_add_mod, if_true, Nat.mul_div_cancel_left _ two_pos, show ∀ i, (2 * i + 1) / 2 = i from fun i => by omega, Nat.one_mod, one_ne_zero, if_false, mul_assoc, ← mul_sum]
  generalize ta[rs.length] = t at *
  linear_combination (1 - t) * z0 + t * z1 + (t * (p ((ew ta rs).length + 0) + p ((ew ta rs).length + 1) - dK m 0 - dK m 1)) * CharTwo.two_eq_zero (R := K)
/-- p, p' = the pads of round b; δ b = the root of what a p' that the verifier does not check adds -/
theorem swr (h : Draw ε ((1 : ℕ) / Fintype.card K) ch) (a p p' δ : ℕ → K) (R : K) {n N s} (hδ : ∀ b < n, δ b ^ 2 ^ 2 ^ b = p' b + p b ^ 2 ^ 2 ^ b) (e : s ≠ ∑ k ∈ range N, a k + R + ∑ b ∈ range n, δ b) :
    Safe ε (fun o => o.2 ≠ ∑ k ∈ range N, cs o.1 k (a k) + R + (∑ b ∈ range n, p b + pdot o.1 p') ∧ o.1.length = n) (rounds ch len (stS dK) n [] s) := by
  refine (safe_rounds h (fun j rs s => rs.length + j = n ∧ s ≠ ∑ k ∈ range N, cs rs k (a k) + R + (∑ b ∈ range rs.length, p b + pdot rs p') + ∑ b ∈ Ico rs.length n, δ b)
    (fun j rs s m i => ?_) _ [] s ⟨by simp, by simpa [cs, pdot, dot] using e⟩).mono fun o y => ⟨by simpa [show o.1.length = n from y.1.1] using y.1.2, y.1.1⟩
  obtain ⟨l, i⟩ := i
  have u : rs.length < n := by omega
  rw [sum_eq_sum_Ico_succ_bot u] at i
  have t : ∀ x, ∑ k ∈ range N, cs (rs ++ [x]) k (a k) = ∑ k ∈ range N, cs rs k (a k) + (∑ k ∈ range N, if k.testBit rs.length then cs rs k (a k) else 0) +
      x * (∑ k ∈ range N, if k.testBit rs.length then cs rs k (a k) else 0) ^ 2 ^ 2 ^ rs.length := fun x => by
    rw [sum_pow_char_pow, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [cs_snoc]; split <;> simp [CharTwo.add_self_eq_zero]
  simp only [List.length_append, List.length_singleton, show rs.length + 1 + j = n by omega, true_and, not_not, t, pdot_add, sum_range_succ, stS, show ∀ (x : K) q, pdot [x] q = x * q 0 from fun x q => by simp [pdot, dot]]
  generalize (∑ k ∈ range N, if k.testBit rs.length then cs rs k (a k) else 0) = y
  refine Deg.pr (Deg.lin _ _) ((((Deg.lin _ _).add (Deg.const _)).add ((Deg.const _).add (Deg.lin _ _))).add (Deg.const _)) fun z => i ?_
  have z0 := congrFun z 0; have z1 := congrFun z 1
  have : dK m 0 + y + p rs.length + δ rs.length = 0 := pow_eq_zero_iff (n := 2 ^ 2 ^ rs.length) (by positivity) |>.1 (by
    rw [add_pow_char_pow, add_pow_char_pow, add_pow_char_pow, hδ _ u]
    linear_combination z1 - z0 + (y ^ 2 ^ 2 ^ rs.length + p rs.length ^ 2 ^ 2 ^ rs.length + p' rs.length) * CharTwo.two_eq_zero (R := K))
  linear_combination z0 + this - (dK m 0 + δ rs.length) * CharTwo.two_eq_zero (R := K)
#print axioms plain
#print axioms eqr
#print axioms swr
end TowerProofs.SlotPrograms
