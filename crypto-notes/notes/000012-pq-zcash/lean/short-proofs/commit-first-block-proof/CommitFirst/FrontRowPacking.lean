import CommitFirst.FrontTransposition
/-! The start of the protocol's front on the dump, on numbers: bit rows packed by X^z, glue rows in E[Y]. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks Finset Polynomial
variable {E : Type} [Field E] [Algebra (ZMod 2) E] (b : ByteArray) (B : DB) (Cn : ℕ) (v : ℕ → K) (th : E) (bX : ℕ → E)
lemma e2 : (2 : E) = 0 := by rw [← map_ofNat (algebraMap (ZMod 2) E) 2]; exact map_zero _
def mu (I q : ℕ) : E := if unB b B I q then 0 else 1
def EN (I q : ℕ) : E := ∑ z ∈ range 64, bX z * tE (isRow (64 * q + z) && rowF b B.d (WF B Cn v I) (64 * q + z))
noncomputable def pT (t : T) : E[X] := C (io th t.c0) + X * C (io th t.c1) + X * X * C (io th t.c2)
noncomputable def GlN (I j : ℕ) : E[X] :=
  (∑ t ∈ range 8, if 8 + t / 3 = j then C (mu b B I (176 + t) * io th (outF b B.d (WF B Cn v I) t)) * X ^ (t % 3) else 0) +
  ∑ s ∈ range 44, if slotRow s = j then (if s < 38 then pT th (lcv v (G B.d 0 s I)) * pT th (lcv v (G B.d 1 s I)) else 0) +
    pT th (lcv v (G B.d 2 s I)) else 0
lemma pT_deg (t) : (pT th t).natDegree ≤ 2 := by unfold pT; compute_degree
lemma pT_ev (t η) : (pT th t).eval η = ev th η t := by simp only [pT, ev, eval_add, eval_mul, eval_C, eval_X]
lemma GlN_deg (I j) : (GlN b B Cn v th I j).natDegree ≤ 4 := by
  have := pT_deg th
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;> refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
  · split_ifs; exacts [(natDegree_C_mul_X_pow_le _ _).trans (by omega), by simp]
  · split_ifs
    exacts [(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add (this _) (this _))) ((this _).trans (by omega))),
      by rw [zero_add]; exact (this _).trans (by omega), by simp]
lemma io_out (W t) : io th (outF b B.d W t) = ∑ z ∈ range 64, th ^ z * tE (rowF b B.d W (OPF t z)) := by
  rw [io_dot, dotB_eq]
  refine sum_congr rfl fun z m => ?_
  rw [outF, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_map, List.getElem?_range (mem_range.1 m), Option.map_some, Option.getD_some]
/-- the clauses of gwF that the front uses -/
lemma gw_of (g : gwF b B.d = true) : (∀ p < 12224, ∀ k < 4, dg b B.d 0 k p ≤ 21248 + nN b B) ∧
    ∀ p W, p / 256 = 44 → frm b B.d W 0 p = false := by
  simp only [gwF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at g
  refine ⟨fun p a k c => (g.2 p (by omega) k c).2, fun p W a => ?_⟩
  have := (g.1.1.1.1 p (by omega)).1 (.inl a)
  rw [frm, this.1, this.2.2, Bool.xor_self]
theorem start (g : ∀ p W, p / 256 = 44 → frm b B.d W 0 p = false) (kap : ℕ → E) (zz c' η : E) (I) :
    ∑ p ∈ range 12288, Upos kap (η ^ ·) bX (th ^ ·) zz c' p * (tab b B Cn th η v 0 I p * tab b B Cn th η v 1 I p +
      mu b B I (p / 64) * tab b B Cn th η v 2 I p) =
    ∑ q ∈ range 256, kap q * (c' * EN b B Cn v bX I q + zz * (GlN b B Cn v th I q).eval η) := by
  have e : ∀ k, ∀ z ∈ range 64, (64 * k + z) / 64 = k ∧ (64 * k + z) % 64 = z := fun k z m => by
    have := mem_range.1 m; omega
  have m1 : ∀ q, q / 4 ≠ 44 → (mu b B I q : E) = 1 := fun q a => if_neg (by simp [unB]; omega)
  have r : ∀ p < 12224, tab b B Cn th η v 0 I p * tab b B Cn th η v 1 I p + mu b B I (p / 64) * tab b B Cn th η v 2 I p =
      mu b B I (p / 64) * tE (rowF b B.d (WF B Cn v I) p) := fun p a => by
    simp only [tab, if_pos a, rowF, tE_xor e2, tE_and]
    by_cases c : p / 256 = 44
    · simp [g p _ c, tE]
    · rw [m1 _ (by omega), one_mul, one_mul]
  simp only [GlN, eval_add, eval_finsetSum, mul_add (kap _), mul_add zz, sum_add_distrib, mul_sum (range 8), mul_sum (range 44)]
  rw [sum_comm (t := range 8), sum_comm (t := range 44), ← add_assoc, show 12288 = 64 * 191 + (44 + 20) from rfl, sum_range_add, sum_range_add,
    sum_eq_zero (s := range 20) fun s _ => by
      rw [Upos, if_neg (by simp [isRow]; omega), if_neg (by omega), if_neg (by omega), zero_mul], add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_blk, show 256 = 191 + 65 from rfl, sum_range_add (n := 191), sum_eq_zero (s := range 65) fun q _ => by
      rw [EN, sum_eq_zero fun z _ => by rw [show isRow _ = false by simp [isRow]; omega]; simp [tE], mul_zero, mul_zero], add_zero,
      sum_congr rfl (s₁ := range 8) (g := fun t => ∑ q ∈ range 191, if (if t < 4 then 176 + t else 164 + t) = q then kap (8 + t / 3) * zz *
        η ^ (t % 3) * (mu b B I (176 + t) * io th (outF b B.d (WF B Cn v I) t)) else 0) fun t m => by
        have := mem_range.1 m
        rw [sum_ite_eq, if_pos (mem_range.2 (by split <;> omega)), sum_eq_single_of_mem (8 + t / 3) (mem_range.2 (by omega))
          fun _ _ n => by rw [if_neg n.symm]; simp, if_pos rfl]
        simp only [eval_mul, eval_C, eval_pow, eval_X]; ring, sum_comm (s := range 8), ← sum_add_distrib]
    refine sum_congr rfl fun q m => ?_
    have := mem_range.1 m
    rw [sum_congr rfl fun z n => by rw [r _ (by have := mem_range.1 n; omega), (e q z n).1]]
    by_cases c : q / 4 = 42 ∨ q / 4 = 44
    · obtain ⟨t, t8, rfl⟩ : ∃ t < 8, q = if t < 4 then 176 + t else 164 + t :=
        ⟨if q / 4 = 44 then q - 176 else q - 164, by split <;> omega, by split_ifs <;> omega⟩
      rw [sum_eq_single_of_mem t (mem_range.2 t8) fun s n _ => if_neg (by have := mem_range.1 n; split_ifs <;> omega), if_pos rfl,
        EN, sum_eq_zero (f := fun z => bX z * _) fun z n => by
          rw [show isRow _ = false by have := mem_range.1 n; simp [isRow, -mul_ite]; omega]; simp [tE], mul_zero, mul_zero, zero_add, io_out, mul_sum, mul_sum]
      refine sum_congr rfl fun z n => ?_
      have := mem_range.1 n
      rw [Upos, if_neg (by simp [isRow, -mul_ite]; omega), if_pos (by omega), (e _ z n).1, (e _ z n).2]
      dsimp only
      rw [show (if ((64 * if t < 4 then 176 + t else 164 + t) + z) / 256 = 44 then (if t < 4 then 176 + t else 164 + t) - 176
        else (if t < 4 then 176 + t else 164 + t) - 164) = t by split_ifs <;> omega, show mu b B I (if t < 4 then 176 + t else 164 + t) = (mu b B I (176 + t) : E) by
        split_ifs; exacts [rfl, by rw [m1 _ (by omega), m1 _ (by omega)]], OPF]
      ring
    · rw [sum_eq_zero (s := range 8) fun s n => if_neg (by have := mem_range.1 n; split_ifs <;> omega), add_zero, EN, mul_sum, mul_sum,
        m1 _ (by omega)]
      refine sum_congr rfl fun z n => ?_
      have := mem_range.1 n
      rw [Upos, (e _ z n).1, (e _ z n).2]
      cases k : isRow (64 * q + z)
      · rw [if_neg (by simp), if_neg (by simp [isRow] at k; omega), if_neg (by omega)]; simp [tE]
      · simp [mul_assoc]
  · refine sum_congr rfl fun s m => ?_
    have := mem_range.1 m
    rw [sum_eq_single_of_mem (slotRow s) (mem_range.2 (by unfold slotRow; split <;> omega)) fun _ _ n => by rw [if_neg n.symm]; simp,
      if_pos rfl, Upos, if_neg (by simp [isRow]; omega), if_neg (by omega), if_pos (by omega), m1 _ (by omega)]
    simp only [tab, show 64 * 191 + s - 12224 = s by omega, if_neg (show ¬ 64 * 191 + s < 12224 by omega), eval_add, pT_ev]
    by_cases c : s < 38 <;> simp [c, pT_ev, mul_assoc, show s < 64 by omega]

lemma EN_zero (ind : LinearIndependent (ZMod 2) fun z : Fin 64 => bX z) (I) :
    (∀ q < 256, EN b B Cn v bX I q = 0) ↔ GatesF b B.d (WF B Cn v I) := by
  refine ⟨fun h p a => ?_, fun h q _ => sum_eq_zero fun z _ => ?_⟩
  · have l : p < 11584 := (of_decide_eq_true a).1
    have := h (p / 64) (by omega)
    rw [EN, ← Fin.sum_univ_eq_sum_range fun z => bX z * _] at this
    have := Fintype.linearIndependent_iff.1 ind (fun z => tE (isRow (64 * (p / 64) + z) && rowF b B.d (WF B Cn v I) (64 * (p / 64) + z)))
      (by rw [← this]; exact sum_congr rfl fun z _ => by generalize (_ && _) = y; cases y <;> simp [tE]) ⟨p % 64, by omega⟩
    simpa [Nat.div_add_mod, a, tE] using this
  · cases k : isRow (64 * q + z) <;> simp [tE, h _, k]

variable {th} (hth : th ^ 64 = th ^ 4 + th ^ 3 + th + 1)
include hth
lemma io_inj {v w : K} (h : io th v = io th w) : v = w := by
  let f : KK →+* E := AdjoinRoot.lift (algebraMap (ZMod 2) E) th (by
    simp only [fK, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]; rw [hth]; linear_combination (th ^ 4 + th ^ 3 + th + 1) * e2 (E := E))
  have : ∀ w, f (iK w) = io th w := fun w => by simp [f, iK, io, apply_ite f]
  exact iK_inj (f.injective (by rwa [this, this]))
set_option hygiene false in
local notation "y" => AdjoinRoot.root (X ^ 3 + X + 1 : E[X])
set_option hygiene false in
local notation "oF" => AdjoinRoot.of (X ^ 3 + X + 1 : E[X])
noncomputable def ps3 (th : E) (t : T) := AdjoinRoot.mk (X ^ 3 + X + 1 : E[X]) (pT th t)
omit hth
lemma r2 : (2 : AdjoinRoot (X ^ 3 + X + 1 : E[X])) = 0 := by rw [← map_ofNat oF 2, e2, map_zero]
lemma ps3_eq (t) : ps3 th t = oF (io th t.c0) + oF (io th t.c1) * y + oF (io th t.c2) * y ^ 2 := by
  simp only [ps3, pT, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; ring
lemma ps3_add (s t) : ps3 th (fadd s t) = ps3 th s + ps3 th t := by
  simp only [ps3_eq, fadd, io_xor _ e2, map_add]; ring
lemma ps3_k (w) : ps3 th (kT w) = oF (io th w) ∧ ps3 th one = 1 ∧ ps3 th yT = y ∧ ps3 th y2T = y ^ 2 ∧ ps3 th T.zero = 0 := by
  simp [ps3_eq, kT, one, yT, y2T, io_zero, io_one, T.zero]
include hth
lemma ps3_mul (s t) : ps3 th (fmul s t) = ps3 th s * ps3 th t := by
  have h : y ^ 3 + y + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := (X ^ 3 + X + 1 : E[X]))
    rwa [map_add, map_add, map_pow, map_one] at this
  simp only [ps3_eq, fmul, io_mul _ e2 hth, io_xor _ e2, map_add, map_mul]
  linear_combination (oF (io th s.c1) * oF (io th t.c2) + oF (io th s.c2) * oF (io th t.c1) + oF (io th s.c2) * oF (io th t.c2) * y) *
    (y ^ 3 * r2 (E := E) - h) * (-1)
lemma ps3_iff (s t) : s = t ↔ ps3 th s + ps3 th t = 0 := by
  refine ⟨fun h => by rw [h, ← two_mul, r2, zero_mul], fun h => (fadd_eq s t).1 ?_⟩
  rw [← ps3_add, ps3, AdjoinRoot.mk_eq_zero] at h
  have d : (X ^ 3 + X + 1 : E[X]).natDegree = 3 := by compute_degree!
  have z := eq_zero_of_dvd_of_natDegree_lt h ((Nat.lt_succ_of_le (pT_deg _ _)).trans_eq d.symm)
  have c := fun n => congrArg (coeff · n) z
  simp only [pT, ← sq, coeff_add, coeff_mul_C, coeff_C, coeff_X, coeff_X_pow] at c
  ext1 <;> refine io_inj hth ((io_zero _).trans (Eq.symm ?_))
  exacts [by simpa using c 0, by simpa using c 1, by simpa using c 2]
variable {B Cn} (w : Wf B Cn)
include w
lemma Gl_iff (I) : (∀ j < 256, X ^ 3 + X + 1 ∣ GlN b B Cn v th I j) ↔
    ∀ r ∈ instB b B (G B.d) I, dotv (extF b B Cn v) r.ps = lcv (extF b B Cn v) r.c := by
  have lo : ∀ k s, lcv (extF b B Cn v) (G B.d k s I) = lcv v (G B.d k s I) := fun k s => by
    have : ∀ l : Lc, (∀ e ∈ l, e.1 < 2 ^ 30) → lcv (extF b B Cn v) l = lcv v l := fun l => by
      induction l with
      | nil => exact fun _ => rfl
      | cons e l ih => intro h; rw [lcv, lcv, ih fun x m => h x (by simp [m]), extF, if_pos (h e (by simp))]
    refine this _ fun e m => ?_
    obtain ⟨q, mq, n⟩ := List.mem_flatMap.1 m
    rw [atF0 w] at n
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 n).2
    exact (w.lo q mq z m').1
  have o : ∀ t < 8, outF b B.d (WF B Cn v I) t = extF b B Cn v (OB I t) := fun t a => by
    rw [extF, OB, if_neg (by omega), show (2 ^ 30 + 8 * I + t - 2 ^ 30) / 8 = I by omega, show (2 ^ 30 + 8 * I + t - 2 ^ 30) % 8 = t by omega]
  have sp : ∀ P : ℕ → Prop, (∀ j, 16 ≤ j → P j) → ((∀ j < 256, P j) ↔ (∀ j ∈ List.range 4, P j) ∧ ∀ s ∈ List.range' 32 12, P (s - 28)) := fun P h =>
    ⟨fun k => ⟨fun j m => k j (by have := List.mem_range.1 m; omega), fun j m => k _ (by have := List.mem_range'_1.1 m; omega)⟩, fun k j _ => by
      by_cases p : j < 4; · exact k.1 j (List.mem_range.2 p)
      by_cases q : j < 16; · exact k.2 (j + 28) (List.mem_range'_1.2 (by omega))
      exact h j (by omega)⟩
  rw [sp _ fun j h => by
    rw [GlN, sum_eq_zero, sum_eq_zero, add_zero]; exact dvd_zero _
    all_goals intro s m; have := mem_range.1 m; refine if_neg ?_
    exacts [by unfold slotRow; split <;> omega, by omega]]
  simp only [instB, List.forall_mem_append, List.forall_mem_map, ps3_iff hth, ← AdjoinRoot.mk_eq_zero, GlN, map_add, map_sum,
    apply_ite (AdjoinRoot.mk _), map_mul, map_zero, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← ps3.eq_1, ← lo]
  refine and_congr (forall₂_congr fun j m => Eq.congr_left ?_) (forall₂_congr fun j m => Eq.congr_left ?_)
  · have := List.mem_range.1 m
    interval_cases j <;> simp [sum_range_succ, slotRow, List.range', dotv, lcv_append, ps3_add, ps3_mul hth] <;> ring
  · obtain ⟨p, q⟩ := List.mem_range'_1.1 m
    have : ∀ s, slotRow s = j - 28 ↔ s = j := fun s => by unfold slotRow; split <;> omega
    simp only [this, sum_ite_eq', mem_range]
    cases u0 : (if I < B.d.NB then wd b (B.un + I) else 0).testBit 0 <;>
      cases u1 : (if I < B.d.NB then wd b (B.un + I) else 0).testBit 1 <;> interval_cases j <;>
      simp [oB, mu, unB, u0, u1, sum_range_succ, dotv, lcv_append, lcv_cons, ps3_add, ps3_mul hth, (ps3_k _).1, ps3_k 0, o] <;> ring
lemma pub_iff (x : K) (i) : io th (lcv v (G B.d 3 i 0)).c0 = io th x ↔ lcv v (G B.d 3 i 0) = kT x := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  have : ∀ l : Lc, (∀ e ∈ l, e.2.c1 = 0#64 ∧ e.2.c2 = 0#64) → (lcv v l).c1 = 0#64 ∧ (lcv v l).c2 = 0#64 := fun l => by
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons e l ih => intro h; simp [lcv, fadd, fmul, h e (by simp), ih fun x m => h x (by simp [m])]
  have := this (G B.d 3 i 0) fun e m => by
    obtain ⟨q, mq, n⟩ := List.mem_flatMap.1 m
    rw [atF0 w, List.mem_ite_nil_right] at n
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 n.2
    have := (w.lo q mq z m').2 n.1.1
    have k : ∀ n, z.2.2.2.getD (n + 1) 0 = [0, 0].getD n 0 := fun n => by rw [← this]; simp
    exact ⟨congrArg (BitVec.ofNat 64) (k 0), congrArg (BitVec.ofNat 64) (k 1)⟩
  exact T.ext (io_inj hth h) this.1 this.2
end CommitFirst
#print axioms CommitFirst.start
#print axioms CommitFirst.Gl_iff
