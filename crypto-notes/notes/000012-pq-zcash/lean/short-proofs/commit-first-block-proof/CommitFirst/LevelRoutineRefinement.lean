import CommitFirst.SubfieldEmbedding

/-! The checker's level routines are the tree's maps. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F pmap)
open SampledLists SampledLists.BuiltInstances SampledLists.FlatHiding Fold
noncomputable def toP (n : ℕ) : E[X] := ∑ i ∈ range n, if n.testBit i then X ^ i else 0
lemma toP_co (n i : ℕ) : (toP n).coeff i = if n.testBit i then 1 else 0 := by
  simp only [toP, finsetSum_coeff, apply_ite (coeff · i), coeff_X_pow, coeff_zero]
  rw [sum_eq_single i (fun j _ e => by simp [e.symm]) fun h => by
    rw [Nat.testBit_lt_two_pow (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by simpa using h)))]; rfl]
  simp
lemma toP_xor (a b : ℕ) : toP (a ^^^ b) = toP a + toP b := Polynomial.ext fun i => by
  rw [coeff_add, toP_co, toP_co, toP_co, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]
lemma toP_0 : toP 0 = 0 := by simp [toP]
lemma toP_1 : toP 1 = 1 := by simp [toP]
lemma toP_sh (b i : ℕ) : toP (b <<< i) = toP b * X ^ i := Polynomial.ext fun j => by
  rw [coeff_mul_X_pow', toP_co, toP_co, Nat.testBit_shiftLeft]
  by_cases h : i ≤ j <;> simp [h]
lemma toP_sum {A : Type} [CommRing A] [Algebra E A] (θ : A) {p N : ℕ} (h : (toP p).natDegree < N) :
    aeval θ (toP p) = ∑ i ∈ range N, if p.testBit i then θ ^ i else 0 := by
  rw [aeval_eq_sum_range' h]; simp only [toP_co, ite_smul, one_smul, zero_smul]
lemma fold_xor (c : ℕ → Bool) (f : ℕ → ℕ) (n : ℕ) : toP (n.fold (fun i _ r => if c i then r ^^^ f i else r) 0) =
    ∑ i ∈ range n, if c i then toP (f i) else 0 := by
  induction n with
  | zero => exact toP_0
  | succ n ih => rw [Nat.fold_succ, sum_range_succ, ← ih]; split <;> simp [toP_xor]
lemma toP_cm (a b : ℕ) : toP (cm a b) = toP a * toP b := by
  have := toP_sum (X : E[X]) (p := a) (N := a.log2 + 1) (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun i h => by
    rw [toP_co, Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos h))]; rfl))
  rw [cm, fold_xor, show toP a = _ from (aeval_X_left_apply _).symm.trans this, sum_mul]
  exact sum_congr rfl fun i _ => by split <;> simp [toP_sh, mul_comm]
lemma toP_sN (k : ℕ) : toP (sN k) = sb E k := by
  induction k with
  | zero => exact (toP_sh 1 1).trans (by simp [toP_1, sb])
  | succ k ih => rw [sb, ← ih, sq, ← toP_cm, ← toP_xor]; rfl
lemma fold_cm (c : ℕ → Bool) (f : ℕ → ℕ) (n : ℕ) : toP (n.fold (fun i _ r => if c i then cm (f i) r else r) 1) =
    ∏ i ∈ range n, if c i then toP (f i) else 1 := by
  induction n with
  | zero => exact toP_1
  | succ n ih => rw [Nat.fold_succ, prod_range_succ, ← ih]; split <;> simp [toP_cm, mul_comm]
lemma toP_xN (e : ℕ) : toP (xN e) = XX E e := by
  rw [xN, fold_cm, ← Xn_XX Nat.lt_log2_self]; simp only [toP_sN, Xn]
lemma toP_xS (m c : ℕ) : toP (xS m c) = Xd E m c := by
  have := fold_cm (fun b => !c.testBit b) (fun b => sN b ^^^ 1) m
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, ite_not, toP_xor, toP_sN, toP_1, add_comm _ (1 : E[X])] at this
  exact this

section Rt
variable {T : E[X]} {n t : ℕ} (hT : Blk T n) (ht : toP t = T) (z : F)
noncomputable def rA (T : E[X]) (n : ℕ) (z : F) (a : A) : Rt T z := ∑ i ∈ range n, a[i]! • th T z ^ i
lemma co_rA (a : A) {c} (h : c < n) : Fold.co hT z c (rA T n z a) = a[c]! := by
  rw [rA, map_sum, sum_eq_single c (fun d hd e => by rw [map_smul, co_pow hT z c d (mem_range.1 hd)]; simp [e.symm])
    (by simp [h]), map_smul, co_pow hT z c c h]; simp
lemma ev_rA (a : A) (x : F) : (rep hT z (rA T n z a)).eval x = ∑ i ∈ range n, a[i]! * x ^ i := by
  rw [eval_eq_sum_range' (rep_deg hT z _)]
  exact sum_congr rfl fun i h => by rw [← co_rep, co_rA hT z a (mem_range.1 h)]
include hT ht
lemma mulX_eq (a : A) : rA T n z (mulX t n z a) = th T z * rA T n z a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hT.pos; omega⟩
  have e := toP_sum (th T z) (p := t) (N := k + 1 + 1) (by rw [ht, hT.deg]; omega)
  have b : t.testBit (k + 1) = true := by
    have := hT.mon.coeff_natDegree
    rw [hT.deg, ← ht, toP_co] at this
    simpa using this
  have two : (1 : Rt T z) + 1 = 0 := by rw [← map_one (algebraMap F _), ← map_add, CharTwo.add_self_eq_zero, map_zero]
  rw [ht, aeval_T, sum_range_succ, if_pos b] at e
  have l : rA T (k + 1) z (mulX t (k + 1) z a) = ∑ i ∈ range (k + 1), ((if i = 0 then a[k]! * z else a[i - 1]!) • th T z ^ i +
      a[k]! • if t.testBit i then th T z ^ i else 0) := sum_congr rfl fun i h => by
    rw [mulX, tab_get _ (mem_range.1 h), add_smul]; split_ifs <;> simp
  rw [l, sum_add_distrib, ← smul_sum, sum_range_succ', rA, sum_range_succ (fun i => a[i]! • th T z ^ i), mul_add, mul_sum]
  simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.add_sub_cancel, mul_smul_comm, ← pow_succ', pow_zero]
  simp only [Algebra.smul_def, map_mul, e]
  linear_combination (algebraMap F _ a[k]! * ∑ i ∈ range (k + 1), if t.testBit i then th T z ^ i else 0) * two
lemma shifts_eq (a : A) (k) : (shifts t n z a k).size = k ∧ ∀ e < k, rA T n z (shifts t n z a k)[e]! = th T z ^ e * rA T n z a := by
  have : ∀ k, let r := Nat.repeat (fun p : Array A × A => (p.1.push p.2, mulX t n z p.2)) k (#[], a)
      r.1.size = k ∧ rA T n z r.2 = th T z ^ k * rA T n z a ∧ ∀ j < k, rA T n z r.1[j]! = th T z ^ j * rA T n z a := fun k => by
    induction k with
    | zero => simp [Nat.repeat]
    | succ k ih =>
      obtain ⟨a1, a2, a3⟩ := ih
      refine ⟨by simp [Nat.repeat, a1], by rw [Nat.repeat, mulX_eq hT ht, a2]; ring, fun j l => ?_⟩
      rw [Nat.repeat, getElem!_pos _ _ (by simp [a1]; omega), Array.getElem_push]
      split
      · rw [← getElem!_pos, a3 j (by omega)]
      · rw [a2]; congr 2; omega
  exact ⟨(this k).1, (this k).2.2⟩
omit hT ht
lemma mono_eq (P : Array ℕ) (a : ℕ → F) (h : ∀ c < n, (toP P[c]!).natDegree < n) :
    rA T n z (mono n P a) = ∑ c ∈ range n, a c • aeval (th T z) (toP P[c]!) := by
  rw [sum_congr rfl fun c hc => by rw [toP_sum _ (h c (mem_range.1 hc)), smul_sum], sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [mono, tab_get _ (mem_range.1 he), sum_eq, sum_smul]
  exact sum_congr rfl fun c _ => by split <;> simp
lemma rA_one (h : 0 < n) {a : A} (ha : ∀ i < n, a[i]! = if i = 0 then 1 else 0) : rA T n z a = 1 := by
  rw [rA, sum_eq_single 0 (fun i l e => by simp [ha i (mem_range.1 l), e]) (by simp; omega), ha 0 h]; simp
end Rt

lemma laN_eq {J p : ℕ} (hJ : 1 ≤ J) (h : (toP p).natDegree < 8 * J) :
    laN J p = Fold.co (blkX hJ) et (J - 1) (aeval (th (XX E J) et) (toP p)) := by
  obtain ⟨s1, s2⟩ := shifts_eq (blkX hJ) (toP_xN J) et (tab J fun i => if i = 0 then 1 else 0) (8 * J)
  rw [toP_sum _ h, map_sum]
  refine (bitsum_eq _ _ _).trans (sum_congr rfl fun i hi => ?_)
  split
  · have l := mem_range.1 hi
    rw [← mul_one (_ ^ i), ← rA_one (T := XX E J) et hJ fun _ l => tab_get _ l, ← s2 i l, co_rA _ _ _ (by omega),
      getElem!_pos (Array.map _ _) i (by rw [Array.size_map]; exact s1.symm ▸ l), Array.getElem_map, ← getElem!_pos]
    rfl
  · simp
lemma xd_eq (L : Lv) (j) : toP (L.xd j) = ∑ i ∈ range L.J, if L.GI[j]!.bit i then XX E i else 0 := by
  rw [Lv.xd, fold_xor]; simp only [toP_xN]
lemma xd_deg (L : Lv) (j) (h : 1 ≤ L.J) : (toP (L.xd j)).natDegree < L.J := by
  rw [xd_eq]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_) (Nat.sub_lt h one_pos)
  have := mem_range.1 hi
  split
  · rw [(XX_deg i).2]; omega
  · simp

variable [c : Fact (cOk = true)] {F0 U : Type} [Field F0] [Algebra F0 F] [Fintype U] [DecidableEq U] {l m J : ℕ}
/-- [B] -/
noncomputable def brP (B : F) : E[X] := ∑ a : Fin 4, C (bit2.e.repr B a) * XX E a
/-- the level (mu = 2^m, J) -/
noncomputable def mkL (B : BitD F0 F F U l) (h : lvOk m J = true) (hJ : 1 ≤ J) (dh : ℕ) : CommitFirst.Lv F0 E F U (2 ^ m) J l where
  T := sb E m
  hT := sb_blk m
  Xc c := Xn E m c
  hX := (spec_dual m).1
  Xs c := Xd E m c
  hS := (spec_dual m).2
  B := B
  sg := XX E J
  hsg := blkX hJ
  et := et
  Xj j := XX E j
  Xd j := toP ((Lv.init m J).xd j)
  dual S _ _ _ ζ i j := by
    have d : (toP ((Lv.init m J).xd i) * XX E j).natDegree + 2 ≤ 2 * J := by
      have := natDegree_mul_le (p := toP ((Lv.init m J).xd i)) (q := XX E j)
      have : _ < J := xd_deg (Lv.init m J) i hJ
      have := (XX_deg (F := E) j).2; omega
    simp only [lvOk, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq] at h
    have := h i j
    rw [laN_eq hJ (by rw [toP_cm, toP_xN]; omega), toP_cm, toP_xN, co_free _ _ _ d] at this
    rw [← map_mul, co_free _ _ _ d, (algebraMap E F).injective (a₂ := if i = j then 1 else 0) (this.trans (by
      simp [dl, Fin.ext_iff, apply_ite (algebraMap E F)]))]
    simp
  hXd j := xd_deg (Lv.init m J) j hJ
  br := brP
  hbr z := by
    conv_rhs => rw [← bit2.e.sum_repr z]
    simp only [brP, map_sum, map_mul, aeval_C, e2, Algebra.smul_def]
    exact sum_congr rfl fun a _ => by rw [cs.2.2.2.2.1.2.1, nov_eq _ a.2]
  db := 3
  hdb z := natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans (by rw [(XX_deg _).2]; omega)
  dh := dh

/-- the polynomial with the n symbols of a from o on (= dPol toE) -/
noncomputable def hp (a : A) (o n : ℕ) : E[X] := ∑ e ∈ range n, toE a[o + e]! • XX E e
lemma hp_deg (a o n) : (hp a o n).degree < n :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e he =>
    (degree_smul_le _ _).trans_lt (by rw [XX_degree]; exact_mod_cast mem_range.1 he))
lemma sy_mem (t : Tx) (r) {n i} (h : i < n) : (t.sy r n)[i]! ∈ S32 := by rw [Tx.sy, tab_get _ h]; exact sv_mem _
lemma hp_ev {a : A} {o n k} (h : ∀ i < n, a[o + i]! ∈ S32) (hk : n ≤ 2 ^ k) (z : F) :
    aeval z (hp a o n) = sum n fun e => a[o + e]! * (nov z k)[e]! := by
  rw [hp, map_sum, sum_eq]
  exact sum_congr rfl fun e he => by
    have := mem_range.1 he
    rw [map_smul, Algebra.smul_def, toE_eq (h e this), nov_eq _ (by omega)]
lemma hz_eq (t : Tx) (r) {n} (hn : n ≤ 1024) (z) : Lv.hz z (t.sy r n) = aeval z (hp (t.sy r n) 0 n) := by
  rw [hp_ev (k := 10) (fun i h => sy_mem t r (by omega)) hn]; simp [Lv.hz, Tx.sy]
/-- L is the level that Lv.init m J computes with -/
structure Std {b : ℕ} (L : CommitFirst.Lv F0 E F U b J l) (m : ℕ) : Prop where
  hb : b = 2 ^ m
  hJ : J < 1024
  T : toP (sN m) = L.T
  Xc : ∀ c, L.Xc c = XX E c
  Xs : ∀ c, L.Xs c = Xd E m c
  sg : L.sg = XX E J
  la : ∀ p, (toP p).natDegree < 8 * J → laN J p = L.la0 (aeval L.t0 (toP p))
  Xd : ∀ j, L.Xd j = toP ((Lv.init m J).xd j)
  br : L.br = brP
lemma std_mk (B : BitD F0 F F U l) (h : lvOk m J = true) (hJ : 1 ≤ J) (j : J < 1024) (dh : ℕ) : Std (mkL B h hJ dh) m :=
  ⟨rfl, j, toP_sN m, fun c => Xn_XX c.2, fun _ => rfl, rfl, fun _ => laN_eq hJ, fun _ => rfl, rfl⟩
lemma br_eq (j : J < 1024) (z b : F) : (Lv.init m J).br z b = aeval z ((brP b).comp (XX E J)) := by
  rw [aeval_comp, brP, map_sum]
  exact (sum_eq _ _).trans ((Finset.sum_range _).trans (sum_congr rfl fun a _ => by
    rw [map_mul, aeval_C, repr2, trE, nov_eq _ (n := 2) a.2, show (Lv.init m J).J = J from rfl, nov_eq z (n := 10) j]))
lemma br_add (L : Lv) (z a b : F) : L.br z (a + b) = L.br z a + L.br z b := by
  simp only [Lv.br, sum_eq, ← trE, mul_add, map_add, add_mul, sum_add_distrib]
lemma Xc_eq {c} (l : c < 2 ^ m) : toP (Lv.init m J).Xc[c]! = XX E c := by
  rw [show (Lv.init m J).Xc[c]! = xN c from tab_get _ l, toP_xN]
lemma Xs_eq {c} (l : c < 2 ^ m) : toP (Lv.init m J).Xs[c]! = Xd E m c := by
  rw [show (Lv.init m J).Xs[c]! = xS m c from tab_get _ l, toP_xS]
namespace Std
variable {b : ℕ} {L : CommitFirst.Lv F0 E F U b J l} (S : Std L m) (z : F)
include S
lemma la_eq (t : Tx) (r) {n} (hn : n ≤ 8 * J) : (Lv.init m J).la (t.sy r n) = L.la0 (aeval L.t0 (hp (t.sy r n) 0 n)) := by
  rw [hp, map_sum, map_sum, Lv.la, sum_eq, show (t.sy r n).size = n from tab_size _ _]
  refine sum_congr rfl fun e he => ?_
  have l := mem_range.1 he
  rw [map_smul, LinearMap.map_smul_of_tower, Algebra.smul_def, zero_add, toE_eq (sy_mem t r l),
    show (Lv.init m J).LA[e]! = laN J (xN e) from tab_get _ (by omega),
    S.la _ (by rw [toP_xN, (XX_deg _).2]; omega), toP_xN]
lemma bh_eq {R : Type} [Fintype R] (Bw : Pl R b J → F) (i' : R) {r i} (hi : i < r) (f : ℕ → ℕ → F)
    (hf : ∀ (c : Fin b) (k : Fin J), f i (c + b * k) = (Lv.init m J).br z (Bw (i', c, k))) (c : Fin b) :
    (((Lv.init m J).bh z r f)[i]!)[c.1]! = aeval z (L.BF Bw i' c) := by
  obtain rfl := S.hb
  rw [Lv.bh, TerminalVerifier.FieldLiftQuotients.pmap_get _ hi, CommitFirst.Lv.BF, map_sum]
  refine (tab_get _ c.2).trans ((sum_eq _ _).trans ((Finset.sum_range _).trans (sum_congr rfl fun (k : Fin J) _ => ?_)))
  rw [map_mul, S.br, S.sg, S.Xd, xd_eq, map_sum]
  refine congrArg₂ _ ((hf c k).trans (br_eq S.hJ z _)) ((tab_get _ k.2).trans ((sum_eq _ _).trans ?_))
  exact sum_congr rfl fun e he => by
    rw [apply_ite (aeval z), map_zero, nov_eq z (n := 10) ((mem_range.1 he).trans S.hJ)]
lemma dx_eq (de : ℕ → F) {e} (l : e < b) : rA L.T b z ((Lv.init m J).dx z de)[e]! =
    th L.T z ^ e * L.el z fun c => de c := by
  obtain rfl := S.hb
  refine ((shifts_eq L.hT S.T z _ _).2 e l).trans (congrArg _ ((mono_eq z _ _ fun c l => ?_).trans ?_))
  · rw [Xc_eq l, (XX_deg c).2]; exact l
  · exact (Finset.sum_range _).trans (sum_congr rfl fun c _ => by rw [Xc_eq c.2, S.Xc])
lemma kx_eq (de : ℕ → F) (P : Array ℕ) (x : E) {c} (l : c < b) (d : (toP P[c]!).natDegree < b) :
    ((Lv.init m J).kx z ((Lv.init m J).dx z de) P (algebraMap E F x))[c]! =
      L.ev z (L.el z (fun c => de c) * aeval (th L.T z) (toP P[c]!)) x / (algebraMap E F (L.T.eval x) - z) := by
  obtain rfl := S.hb
  rw [toP_sum _ d, CommitFirst.Lv.ev, mul_sum, map_sum, eval_finsetSum, sum_div]
  refine (tab_get _ l).trans ((bitsum_eq _ _ _).trans (sum_congr rfl fun e he => ?_))
  have he := mem_range.1 he
  split
  · rw [mul_comm _ (_ ^ e), ← S.dx_eq z de he, ev_rA, sub_eq, div_eq_mul_inv, ← S.T, toP_sN,
      ← aeval_algebraMap_apply_eq_algebraMap_eval, ← sk_eq]
    exact (tab_get _ he).trans (congrArg₂ _ ((sum_eq _ _).trans
      (sum_congr rfl fun i hi => congrArg _ (pows_eq _ (mem_range.1 hi)))) rfl)
  · simp
lemma kxs (de : ℕ → F) (x : E) (β : Fin b → F) :
    ∑ c : Fin b, β c * ((Lv.init m J).kx z ((Lv.init m J).dx z de) (Lv.init m J).Xs (algebraMap E F x))[c.1]! =
      L.ev z (L.el z (fun c => de c) * ∑ c, β c • aeval (th L.T z) (L.Xs c)) x / (algebraMap E F (L.T.eval x) - z) := by
  simp only [CommitFirst.Lv.ev, mul_sum, mul_smul_comm, map_sum, map_smul, eval_finsetSum, eval_smul, sum_div, smul_eq_mul,
    mul_div_assoc]
  exact sum_congr rfl fun c _ => by
    have l := c.2.trans_eq S.hb
    rw [S.kx_eq z de _ x c.2 (by rw [Xs_eq l]; exact (Xd_deg m c).trans_eq S.hb.symm), Xs_eq l, S.Xs]; rfl
lemma kxc (de : ℕ → F) (x : E) (β : Fin b → F) :
    ∑ c : Fin b, ((Lv.init m J).kx z ((Lv.init m J).dx z de) (Lv.init m J).Xc (algebraMap E F x))[c.1]! * β c =
      L.ev z (L.el z (fun c => de c) * L.el z β) x / (algebraMap E F (L.T.eval x) - z) := by
  rw [CommitFirst.Lv.el.eq_1 L z β]
  simp only [CommitFirst.Lv.ev, mul_sum, mul_smul_comm, map_sum, map_smul, eval_finsetSum, eval_smul, sum_div, smul_eq_mul,
    mul_div_assoc]
  exact sum_congr rfl fun c _ => by
    have l := c.2.trans_eq S.hb
    rw [S.kx_eq z de _ x c.2 (by rw [Xc_eq l, (XX_deg _).2]; exact c.2), Xc_eq l, S.Xc, mul_comm]; rfl
lemma unit_eq (de eh : ℕ → F) (u : (Lv.init m J).unit ((Lv.init m J).dx z de) eh = true) :
    (∑ c : Fin b, eh c • aeval (th L.T z) (L.Xs c)) * L.el z (fun c => de c) = 1 := by
  obtain rfl := S.hb
  simp only [Lv.unit, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq,
    Fin.forall_iff] at u
  have e := mono_eq (T := L.T) (n := 2 ^ m) z (Lv.init m J).Xs eh fun c l => by rw [Xs_eq l]; exact Xd_deg m c
  rw [Finset.sum_range, sum_congr rfl fun c _ => by rw [Xs_eq c.2, ← S.Xs]] at e
  rw [← e, ← rA_one (T := L.T) z (Nat.two_pow_pos m) fun i l => (tab_get _ l).trans (u i l), rA, rA, sum_mul,
    sum_congr rfl fun e he => by rw [smul_mul_assoc, ← S.dx_eq z de (mem_range.1 he), rA, smul_sum], sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [tab_get _ (mem_range.1 hi), sum_eq, sum_smul]
  simp only [mul_smul]; rfl
end Std

variable {s : Sh} (h : s.fit = true)
include h
lemma fits : (lvOk s.m s.J = true ∧ lvOk s.m2 s.J2 = true) ∧ 1 ≤ s.J ∧ s.J ≤ 64 ∧ 1 ≤ s.J2 ∧ s.G2 ≤ 64 ∧ s.Kmid ≤ 8192 ∧ s.RD ≤ 1024 ∧
    1 ≤ s.mt ∧ s.mt * 2 ^ s.d ≤ 2 ^ 28 ∧ 1 ≤ s.mt2 ∧ s.mt2 * 2 ^ s.d2 ≤ 2 ^ 28 ∧ s.Cn ≤ 2 ^ s.CBn := by
  simpa only [Sh.fit, Bool.and_eq_true, decide_eq_true_eq] using h
/-- the checker's fields, bases and points -/
noncomputable def envV : Env E F (Fin 128) s :=
  have f := fits h
  have i : ∀ n ≤ 2 ^ 28, Set.InjOn (fun x => toE (om x)) (Set.Iio n) := fun n l x a y b e =>
    om_inj (lt_of_lt_of_le a l) (lt_of_lt_of_le b l) (by
      rw [← toE_eq (om_mem x), ← toE_eq (om_mem y)]; exact congrArg _ e)
  { hF := rk32
    hK := rk4
    L1 := mkL bit1 f.1.1 f.2.1 (8 * s.J - 1)
    L2 := mkL bit2 f.1.2 f.2.2.2.1 (8 * s.J2 - 2)
    h1 := ⟨(deg4_iff _).1 cs.2.2.2.2.2, rfl, rfl⟩
    h2 := ⟨(deg4_iff _).1 cs.2.2.2.2.2, rfl, rfl⟩
    om x := toE (om x)
    o1 := ⟨Nat.mul_pos (by omega) (Nat.two_pow_pos _), i _ (by unfold Sh.n1; omega)⟩
    o2 := ⟨Nat.mul_pos (by omega) (Nat.two_pow_pos _), i _ (by unfold Sh.n2; omega)⟩
    hr := by unfold Sh.nr Sh.nh; split_ifs <;> omega }
/-- what the refinement uses of an environment -/
structure IsV (s : Sh) (N : Env E F (Fin 128) s) : Prop where
  s1 : Std N.L1 s.m
  s2 : Std N.L2 s.m2
  b1 : N.L1.B = bit1
  b2 : N.L2.B = bit2
  om : ∀ x, algebraMap E F (N.om x) = om x
theorem isV : IsV s (envV h) :=
  have f := fits h
  ⟨std_mk bit1 f.1.1 f.2.1 (by omega) _, std_mk bit2 f.1.2 f.2.2.2.1 (by
    have := Nat.le_mul_of_pos_left s.J2 (Nat.two_pow_pos s.m2); unfold Sh.G2 Sh.M2 at f; omega) _, rfl, rfl,
    fun x => toE_eq (om_mem x)⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.isV
