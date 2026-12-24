import Region.RegionTableWeights
import Region.MatrixRows
import Region.FoldTableDefs
import RecursiveGate.FastEvaluators
/-! The evaluators give the region's table. -/
open Finset Classical
namespace RegionReader
open TowerField CompiledCircuits TowerProofs RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveGate
open LedgerRules.BackendDecider hiding V om el ch add rd sq Out run sum prod
variable {d : ByteArray}
theorem nds_eq {f L} : ∀ n, (∀ i < n, 2 ^ 62 ≤ CompiledCircuits.wd d (5 + i) → L i = nd d 0 (· + ·) f i) → (nds d L n).size = n ∧ ∀ i < n, (nds d L n)[i]! = nd d 0 (· + ·) f i
  | 0, _ => ⟨rfl, nofun⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := nds_eq n fun i l => h i (by omega); rw [nds, Nat.fold_succ, ← nds]; refine ⟨by rw [Array.size_push, a], fun i l => ?_⟩
    rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push]; split
    · rw [← b i (by omega), getElem!_pos]
    obtain rfl : i = n := by omega
    rw [wn_eq]; split; exact h i l ‹_›
    rw [nd, if_neg (show ¬ 2 ^ 63 ≤ _ by omega), if_neg ‹¬ 2 ^ 62 ≤ _›]; split; swap; rfl
    next y => rw [b _ y.1, b _ y.2]
theorem tab_get {α} [Inhabited α] (f : ℕ → α) {n i} (l : i < n) : ((Array.range n).map f)[i]! = f i := by rw [getElem!_pos _ i (by simpa)]; simp
theorem pget_eq (f) {n i} (l : i < n) : pget (ptab n f) i = f i := by rw [pget, ptab, par_eq, tab_get _ (by omega), tab_get _ (by omega), Nat.mod_add_div, if_pos l]
theorem φ_msk (T o) (m : K) : ∀ n ≤ 64, φ (msk T o ⟨m⟩ n) = ∑ l ∈ range n, if m.getLsbD l then φ T[o + l]! else 0
  | 0, _ => φ_0
  | n + 1, h => by
    have e : (((⟨m⟩ : U) >>> n.toUInt64) &&& 1 = 1) = (m.getLsbD n = true) := by
      rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show n < 64 by omega)]
    rw [msk, Nat.fold_succ, ← msk, sum_range_succ, ← φ_msk T o m n (by omega)]; simp only [e]; split; exacts [φ_add .., (add_zero _).symm]
theorem φ_fm (a b) : φ (fm a b) = φ a * φ b := by rw [fm_eq, φ_mul]
theorem φ_fz (a b) : φ (fz a b) = φ a * φ b := by unfold fz; split; simp [*, φ_0]; exact φ_fm ..
variable (h : wf d = true) (cf lr xt lc cw : Fs) {g : ℕ} (z : xt.size ≤ 2 ^ g)
local notation "G" => fun (y c : ℕ) => φ cw[y]! * φ lc[c]!
include z
theorem pick (a : ℕ) (v : FF) : ∑ x ∈ range (2 ^ g), φ xt[x]! * (if a = x then v else 0) = φ xt[a]! * v := by
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_range]; split; rfl; rw [φ_hi (by omega), zero_mul]
include h in
theorem valB_eq : φ (valB d cf lr xt lc cw) = ∑ u ∈ range 3, φ cf[u]! * ∑ l ∈ range 64, φ lr[l]! * ∑ x ∈ range (2 ^ g), φ xt[x]! * form d G u l x := by
  rw [sum_congr rfl fun u m => by simp only [form, if_pos (mem_range.1 m)]; rw [sum_congr rfl fun l _ => by rw [sum_congr rfl fun x _ => mul_sum .., sum_comm, sum_congr rfl fun r _ => pick xt z .., mul_sum], sum_comm, mul_sum], sum_comm, valB, ProductDecider.φ_sum]
  refine sum_congr rfl fun r m => ?_; rw [pget_eq _ (mem_range.1 m), φ_fm, ProductDecider.φ_sum, mul_sum]; refine sum_congr rfl fun u y => ?_
  rw [φ_fz, (nds_eq _ fun i l x => by rw [pget_eq _ l, wn_eq, if_neg (by omega)]).2 _ (((wf_sp h).2.2 r (mem_range.1 m)).1 u (mem_range.1 y)), mul_left_comm, sum_congr rfl fun l _ => mul_left_comm .., ← mul_sum, nd_sum]; congr 2
  apply nd_rel fun a b => φ a = b; exact φ_0; rintro _ _ _ _ rfl rfl; exact φ_add ..
  intro _ _ t _; dsimp only; rw [tab_get _ (by omega), ite_eq_right_iff.2 fun e => by rw [e]]; simp only [φ_fm, φ_msk _ _ _ _ le_rfl, lf, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun l x => ?_; have := mem_range.1 x
  by_cases b : t.2.1.getLsbD l <;> simp only [b, true_and, false_and, Bool.false_eq_true, if_true, if_false, φ_0, mul_zero, sum_const_zero]
  rw [sum_eq_single_of_mem ((l + t.2.2) % 64) (mem_range.2 (by omega)) fun j _ n => by rw [if_neg n.symm, mul_zero], if_pos rfl, φ_tab, trunc, if_pos (by omega), φ_fm,
    show (64 * (t.2.2 % 64) + l) % 64 = l by omega, show (l + (64 * (t.2.2 % 64) + l) / 64) % 64 = (l + t.2.2) % 64 by omega]; ring
include h
theorem val2_eq {ew eb : Fs} (a : lc.size ≤ 64) (b : eb.size ≤ 2 ^ s d) : φ (val2 d cf lr xt lc ew eb) =
    ip (12 + (g + s d + 8 + 2)) (RecursiveVerifier.t6 g (s d) fun l c x y w u => φ lr[l]! * φ lc[c]! * (φ xt[x]! * φ eb[y]! * φ ew[w]! * φ cf[u]!)) (Mz g (s d) (M2 d)) := by
  let cw := (Array.range (256 * eb.size)).map fun y => fm eb[y / 256]! ew[y % 256]!
  have c : ∀ y, φ cw[y]! = φ eb[y / 256]! * φ ew[y % 256]! := fun y => by rw [φ_tab, trunc]; split; exact φ_fm ..; rw [φ_hi (by omega), zero_mul]
  have f : ∀ u l x, form d (fun y c => φ cw[y]! * φ lc[c]!) u l x = ∑ k ∈ range 64, ∑ y ∈ range (2 ^ s d), ∑ w ∈ range (2 ^ 8), M2 d u l x k (w + 256 * y) * (φ eb[y]! * φ ew[w]! * φ lc[k]!) := fun u l x => by
    rw [show (fun y c => φ cw[y]! * φ lc[c]!) = fun y c => if y < 2 ^ (8 + s d) ∧ c < 64 then φ cw[y]! * φ lc[c]! else 0 from funext₂ fun y k => by
      split; rfl; by_cases n : k < 64; rw [c, φ_hi (by rw [pow_add] at *; omega), zero_mul, zero_mul]; rw [φ_hi (t := lc) (by omega), mul_zero], ← F_eq]
    simp only [F, ip, pow_add, sum_split]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun w m => by rw [c]; congr <;> have := mem_range.1 m <;> omega
  rw [show φ (val2 d cf lr xt lc ew eb) = ∑ u ∈ range 4, φ cf[u]! * ∑ l ∈ range 64, φ lr[l]! * ∑ x ∈ range (2 ^ g), φ xt[x]! * form d (fun y c => φ cw[y]! * φ lc[c]!) u l x by
    rw [sum_range_succ, ← valB_eq h cf lr xt lc cw z]; simp only [form, lt_irrefl, if_false, mul_zero, sum_const_zero, add_zero]; rfl,
    ip, show 12 + (g + s d + 8 + 2) = 6 + (6 + (g + s d + 8 + 2)) by omega, pow_add, pow_add 2 6, sum_split, sum_split, sum_comm (s := range (2 ^ (g + _ + 8 + 2))), sum_congr rfl fun k m => sum_comm.trans (sum_congr rfl fun l n => (sum_congr rfl fun i _ => by
      simp only [Mz, RecursiveVerifier.t6, dm (mem_range.1 m), dm (mem_range.1 n)]; rfl).trans (t4_sum g (s d) 2 fun x y w u => φ lr[l]! * φ lc[k]! * (φ xt[x]! * φ eb[y]! * φ ew[w]! * φ cf[u]!) * M2 d u l x k (w + 256 * y)))]
  simp only [f, mul_sum]; rw [sum_comm, sum_comm (s := range (2 ^ 6))]; refine sum_congr rfl fun l _ => ?_
  rw [sum_comm (s := range (2 ^ 6))]; refine sum_congr rfl fun u _ => ?_; rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, sum_comm (s := range (2 ^ 8))]; refine sum_congr rfl fun y _ => sum_comm.trans (sum_congr rfl fun w _ => sum_congr rfl fun x _ => by ring)
omit z
/-- If wf d holds and A has at least n2 d entries, φ of valZ is the multilinear extension of the table Mz at the point given by the first n2 d entries of A -/
theorem valZ_eq {A : Fs} (l : n2 d ≤ A.size) : φ (valZ d A) = mle ((List.range (n2 d)).map fun i => φ A[i]!) (Mz (nw d) (s d) (M2 d)) := by
  have n : n2 d = 12 + (nw d + s d + 8 + 2) := by unfold n2; omega
  have k : ∀ a n, (eqF (A.extract a (a + n))).size ≤ 2 ^ n := fun a n => by rw [eqF_eq, eq_size]; exact Nat.pow_le_pow_right two_pos (by simp; omega)
  rw [show (List.range (n2 d)).map (fun i => φ A[i]!) = (ls A).take (n2 d) from List.ext_getElem (by simp [ls_len, l]) fun i a _ => by simp at a; simp [ls, getElem!_pos A i (by omega)],
    valZ, val2_eq h (g := nw d) (z := k ..) (a := k 6 6) (b := k ..), mle_eq, List.length_take, ls_len, min_eq_left l, n]
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  simp only [RecursiveVerifier.t6, t4, eqF_eq, φ_eq, ls_ext, Nat.add_sub_cancel_left]; rw [← ls_len, n] at l; generalize ls A = r, nw d = g, s d = b at l ⊢
  have k : ∀ a n m i, a + n ≤ r.length → eqT ((r.drop a).take (n + m)) i = eqT ((r.drop a).take n) (i % 2 ^ n) * eqT ((r.drop (a + n)).take m) (i / 2 ^ n) := fun a n m i y => by
    rw [List.take_add, eqT_app, List.drop_drop, List.length_take_of_le (by simp; omega)]
  rw [show r.take (12 + (g + b + 8 + 2)) = (r.drop 0).take (6 + (6 + (g + (b + (8 + 2))))) by congr 1; omega, k _ _ _ _ (by omega), k _ _ _ _ (by omega), k _ _ _ _ (by omega), k _ _ _ _ (by omega), k _ 8 2 _ (by omega)]; ring
#print axioms val2_eq
#print axioms valZ_eq
end RegionReader
