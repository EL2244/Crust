import CommitFirst.CoefficientAgreement
import CommitFirst.LevelRoutineRefinement
import CommitFirst.CheckerTreeWalk
/-! Level 1: the checker's tests give the tree's. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances Fold
open TerminalVerifier.FieldLiftQuotients (pmap_get nall)
lemma ten_two (w : ℕ → F) {k n g} (h : 2 * n + 1 < 2 ^ k) (hg : g < 2) : (ten (fun _ => 1) w k)[2 * n + g]! = (ten (fun _ => 1) w k)[g]! * (ten (fun _ => 1) w k)[2 * n]! := by
  rw [(ten_ok _ w k).2 _ (by omega), (ten_ok _ w k).2 _ (by omega), (ten_ok _ w k).2 _ (by omega), ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  cases b
  · simp
  · simp [Nat.testBit_succ, show (2 * n + g) / 2 = n by omega, show g / 2 = 0 by omega]
lemma fold_sq (f : ℕ → F) (y : F) : ∀ n, Nat.fold n (fun k _ (p : F × F) => (p.1 + f k * p.2, p.2 * p.2)) (0, y) = (∑ k ∈ Finset.range n, f k * y ^ 2 ^ k, y ^ 2 ^ n)
  | 0 => by simp
  | n + 1 => by rw [Nat.fold_succ, fold_sq f y n, sum_range_succ, pow_succ, pow_mul, sq]
lemma rep_sq (a : A) : ∀ n, let p := Nat.repeat (fun p : Array A × A => (p.1.push p.2, p.2.map fun a => a * a)) n (#[], a)
    p.1.size = n ∧ p.2 = a.map (· ^ 2 ^ n) ∧ ∀ j < n, p.1[j]! = a.map (· ^ 2 ^ j)
  | 0 => by simp [Nat.repeat]
  | n + 1 => by
    obtain ⟨x, y, z⟩ := rep_sq a n
    simp only [Nat.repeat]
    generalize Nat.repeat _ n _ = p at *
    refine ⟨by simp [x], by simp [y, pow_succ, pow_mul], fun j h => ?_⟩
    rw [getElem!_pos _ _ (by simp [x, h]), Array.getElem_push]; split
    · rw [← getElem!_pos, z j (by omega)]
    · rw [y, show j = n by omega]
lemma t4_eq {l} (g : ℕ → F) (u : Fin l → Fin 4) : (ten (fun _ => 1) (fun b => fr (b % 2) (g (b / 2))) (2 * l))[num4 u]! = SampledLists.t4 (fun b => g b.rev) u := by
  have k : ∀ i n, (∏ b ∈ Finset.range (2 * n), if Nat.testBit i b then fr (b % 2) (g (b / 2)) else 1) = ∏ j ∈ Finset.range n, g j ^ (i / 4 ^ j % 4) := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [mul_add, prod_range_succ, prod_range_succ, prod_range_succ, ih, mul_assoc, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ,
        ← Nat.div_div_eq_div_mul, pow_mul, fr_pow, fr_pow, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]
      generalize i / (2 ^ 2) ^ n = y; rw [show y % 4 = y % 2 + 2 * (y / 2 % 2) by omega]
      rcases Nat.mod_two_eq_zero_or_one y with a | a <;> rcases Nat.mod_two_eq_zero_or_one (y / 2) with b | b <;> simp [a, b, pow_succ, mul_assoc]
  rw [(ten_ok ..).2 _ (by rw [pow_mul]; exact Fin.is_lt _), k, prod_range, SampledLists.t4, ← Equiv.prod_comp Fin.revPerm]
  exact prod_congr rfl fun b _ => by rw [num4, ← finFunctionFinEquiv_symm_apply_val]; simp
lemma sum4 {l} (h : ℕ → F) : ∑ u : Fin l → Fin 4, h (num4 u) = ∑ i ∈ Finset.range (4 ^ l), h i :=
  (((Equiv.arrowCongr Fin.revPerm (.refl _)).trans finFunctionFinEquiv).sum_comp fun i => h i).trans (sum_range h).symm
lemma ga_1 (s : Sh) (t : Tx) {u} (h : u < s.q) : (ga s t)[u]! = t.c s.iS 0 ^ (u + 1) := by
  have z : (pows (t.c s.iS 0) (s.q + 1)).size = s.q + 1 := (TerminalVerifier.FieldLiftQuotients.iter_get (gf.mul · (t.c s.iS 0)) _ _ _).1
  rw [← pows_eq _ (n := s.q + 1) (by omega), ga, getElem!_pos _ _ (by simp [z, h]), getElem!_pos _ _ (by omega)]; simp [Nat.add_comm]
variable [Fact (cOk = true)] {s : Sh} {N : Env E F (Fin 128) s} (I : IsV s N) (t : Tx) (o : Fo)
lemma fr1 (a : F) : bit1.fr a = a ^ 2 ^ 1 := by simpa using bit1.hfr a
include I
lemma ckh1 (hJ : 1 ≤ s.J) (h : (Lv.init s.m s.J).la (t.sy s.iZ (8 * s.J)) = v3c s t o) : N.L1.ckh (hp (t.sy s.iZ (8 * s.J)) 0 (8 * s.J))
    (o.v + ∑ b : Fin 7, (- (N.L1.B.fr ^ 2 ^ (b.rev : ℕ)) (t.m (s.iF + b) 0) + t.c (s.iF + b) 0 * t.m (s.iF + b) 0)) := by
  refine ⟨by rw [N.h1.2.2]; exact natDegree_le_iff_coeff_eq_zero.2 fun i h => coeff_eq_zero_of_degree_lt ((hp_deg ..).trans_le (by exact_mod_cast (by omega : 8 * s.J ≤ i))), ?_⟩
  rw [← I.s1.la_eq t _ le_rfl, h, v3c, sum_eq, sum_range, I.b1]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  rw [CharTwo.neg_eq, fpow fr1, fr_pow, one_mul, (by decide : ∀ b : Fin 7, 64 >>> b.1 = 2 ^ b.rev.1)]
variable {W : Pl (Fin s.RD) s.mu s.J → Fin 128 → F} (hc : s.Cn ≤ 2 ^ s.CBn)
  (hW : ∀ p u, W p u = o.Ap[p.1.1]! * (t.hx s.iC s.CBn)[2 * (s.mu * p.2.2 + p.2.1) + u / 64]! * o.ee[u.1 % 64]!)
include hc hW
lemma B1_eq (i : Fin s.RD) (c : Fin s.mu) : ((B1 s t (.init s.m s.J) o)[i.1]!)[c.1]! =
    aeval (ze s t) (N.L1.BF (fun p => N.L1.B.wt (fun b => t.c (s.iF + b) 0) (W p)) i c) := by
  rw [B1]
  refine I.s1.bh_eq _ _ i i.2 _ (fun c k => ?_) c
  have fs := fun g : A => fold_sq fun k => g[(128 - k) % 128]!
  simp only [fs]
  rw [lin_eq fun a b => by simp only [add_pow_char_pow, mul_add, sum_add_distrib, br_add]]
  refine congrArg _ ?_
  have l : 2 * (s.mu * k + c) + 1 < 2 ^ s.CBn := by
    have := Nat.mul_le_mul_left s.mu (Nat.succ_le_of_lt k.2); have := c.2; rw [Sh.Cn, mul_assoc] at hc; rw [Nat.mul_succ] at *; omega
  rw [I.b1, BitD.wt]
  refine sum_nbij' (fun k => (128 - k) % 128) (fun k => (128 - k) % 128) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) fun j hj => ?_
  have hj := mem_range.1 hj
  have e : (128 - j) % 128 < 128 := by omega
  rw [← show (128 - (128 - j) % 128) % 128 = j by omega, ← fr_eq, show (128 - (128 - (128 - j) % 128) % 128) % 128 = (128 - j) % 128 by omega]
  generalize (128 - j) % 128 = j at e
  rw [pmap_get _ e, (cof_eq fr1 t 7 _ (by norm_num)).2 _ e, finv fr1 (by omega), fr_pow, fr_pow, mul_assoc, ← mul_pow, one_mul, sum_eq, sum_range, sum_mul, BitD.ga]
  refine congrArg (fun y => _ * y ^ _) (sum_congr rfl fun u _ => ?_)
  rw [hW, (rep_sq DU 128).2.2 j e, TerminalVerifier.FieldLiftQuotients.map_get _ _ (by rw [cs.2.2.2.2.1.2.2]; exact u.2), fpow fr1, one_mul, Tx.hx, ten_two _ l (by omega), Nat.add_comm c.1]
  show _ = _ * DU[u.1]! ^ 2 ^ j
  ring
omit hc hW
variable {X S0 : Type} {front : X → Pt S0} {ck val Wf} (T : T3.C1 E F (Fin s.RD) (Fin s.p) (Fin s.p → F × F) (Fin s.n1) s.mu s.J) {Bh col : Array A} {oq : Fin s.q → Fin s.n1}
theorem final_eq (hT : T.ω = dPin _ t.C[0]! ∧ T.ζ = ze s t ∧ T.c = dGam _ (·.1) s.p _ 8 t.C[s.iZ]!) (hB : ∀ (i : Fin s.RD) (c : Fin s.mu), (Bh[i.1]!)[c.1]! = aeval (ze s t) (N.L1.BF T.Bw i c))
    (ho : ∀ u, (oq u).1 = x1 s t u) (hv : ∀ u i, algebraMap E F (T.tb.1 (oq u) i) = (col[u.1]!)[i.1]!)
    (h : final s t (Cs s t (.init s.m s.J) Bh (D1 s t (.init s.m s.J)) (gx s t)) col = true) :
    ∑ u : Fin s.q, t.c s.iS 0 ^ ((u : ℕ) + 1) * t.m s.iS u + ∑ b : Fin s.nh, w6 (t.c (s.iS + 1 + b) 0) (t.m (s.iS + 1 + b) ·) =
      (N.t3 front ck val Wf).endv T oq (t.c s.iS 0) fun b => t.c (s.iS + 1 + b) 0 := by
  obtain ⟨tb, ω, Bw, hh, ζ, c⟩ := T; obtain ⟨rfl, rfl, rfl⟩ := hT
  have e : ∀ (f : F → F) u, (t4 s t f)[num4 u]! = SampledLists.t4 (fun b : Fin s.nh => f (t.c (s.iS + 1 + b) 0)) u := fun f u =>
    (t4_eq (fun j => f (t.c (s.iP - 1 - j) 0)) u).trans (congrArg (SampledLists.t4 · u) (funext fun b => by rw [Fin.val_rev, Sh.iP]; congr 2; omega))
  have h := of_decide_eq_true h
  simp only [sum_eq] at h
  rw [sum_range, sum_range, sum_range] at h
  refine Eq.trans (congrArg₂ _ (sum_congr rfl fun u _ => by rw [ga_1 s t u.2]) (sum_congr rfl fun b _ => by simp only [w6, div_eq_mul_inv, ← inv_pow]; simp; ring))
    (h.trans (sum_congr rfl fun u _ => congrArg₂ _ ((sum_range _).trans (sum_congr rfl fun i _ => by rw [← hv]; exact congrArg (· * _) ((congrArg _ (N.r4.num i).symm).trans (e id _)))) ?_))
  rw [← inter_eq_right.2 (range_mono N.hr.2), ← sum_ite_mem, ← sum4]
  refine sum_congr rfl fun v _ => ?_
  have x : algebraMap E F ((N.t3 front ck val Wf).p1.x (oq u)) = om (x1 s t u) := ho u ▸ I.om _
  have z : ¬ num4 v < s.RD → ∀ a x, N.L1.ev (ze s t) (a * Function.extend N.r4.dig (N.L1.psi Bw (ze s t)) 0 v) x = 0 := fun n a x => by
    rw [Function.extend_apply' _ _ _ fun ⟨i, y⟩ => n (by rw [← y, N.r4.num]; exact i.2)]; simp [CommitFirst.Lv.ev]
  have n4 : s.nr % 4 = 0 := by unfold Sh.nr Sh.nh; split <;> split <;> rfl
  rw [T3.Bx, x]; simp only [mem_range]
  show _ = _ * (_ * (∑ j, _ * ((if num4 v < s.nr then _ else 0) / _) + N.L1.ev (ze s t) (N.L1.el (ze s t) _ * Function.extend N.r4.dig (N.L1.psi Bw (ze s t)) 0 v) _ / _))
  split <;> rename_i y; swap
  · rw [z fun k => y (k.trans_le N.hr.1)]; simp
  rw [e, ga_1 s t u.2, Cs, pmap_get _ u.2, tab_get _ y, tab_get _ (by omega), sum_eq, sum_range, mul_sum]
  refine congrArg (fun a => _ * (_ * a)) (congrArg₂ _ (sum_congr rfl fun j _ => ?_) ?_)
  · rw [pmap_get _ j.2, pows_eq _ (by omega), gx, pmap_get _ u.2, tab_get _ j.2, pk4, I.b2, e2, sub_eq, div_eq_mul_inv]
    simp only [Tx.c, dPin, dGam, Env.t3, raw]; ring
  · split <;> rename_i w; swap
    · rw [z w, zero_div]
    rw [show Function.extend _ _ _ v = _ from (congrArg _ (show v = N.r4.dig ⟨_, w⟩ from funext fun b => ((congrFun (finFunctionFinEquiv.symm_apply_apply fun b => v b.rev) b.rev).trans (by rw [Fin.rev_rev])).symm)).trans (N.r4.inj.extend_apply ..), sum_eq, sum_range, ← x]
    simp only [hB ⟨_, w⟩, D1]
    exact I.s1.kxs (ze s t) (fun c => t.c s.iZ (8 + s.p + c)) _ fun c => aeval (ze s t) (N.L1.BF Bw ⟨_, w⟩ c)
end CommitFirst.ByteVerifier
