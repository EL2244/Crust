import LayoutCheckers.DumpTableReading
/-! Glue rows in K[Y]/(Y^3+Y+1). -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits SampledLists SampledLists.BuiltInstances SampledLists.MaskedFront SampledLists.FlatSoundness Module Finset Polynomial
variable {E Pp : Type} [Field E] [Fintype E] [Algebra Z2 E] [Fintype Pp] [DecidableEq Pp] {sel : Bool} {hc : ℕ}
  {b : ByteArray} {d : Dp} (a : Aux E Pp sel d.NI hc) {Cn : ℕ}
lemma e2 : (2 : E) = 0 := by rw [← map_ofNat (algebraMap Z2 E) 2]; exact map_zero _
lemma io_eq (w : K) : io a.th w = ∑ z ∈ range 64, a.th ^ z * algebraMap Z2 E (tz (w.getLsbD z)) :=
  sum_congr rfl fun z _ => by cases w.getLsbD z <;> simp [tz]
lemma io_inj {v w : K} (h : io a.th v = io a.th w) : v = w := by
  let f : KK →+* E := AdjoinRoot.lift (algebraMap Z2 E) a.th (by
    simp only [fK, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]; rw [a.hth]; linear_combination (a.th ^ 4 + a.th ^ 3 + a.th + 1) * e2 (E := E))
  have : ∀ w, f (iK w) = io a.th w := fun w => by simp [f, iK, io, apply_ite f]
  exact iK_inj (f.injective (by rwa [this, this]))
abbrev RR (E : Type) [Field E] := AdjoinRoot (X ^ 3 + X + 1 : E[X])
noncomputable def pT (t : T) : E[X] := ∑ s : Fin 3, monomial s (io a.th (coL t s))
noncomputable def psRoot (t : T) : RR E := AdjoinRoot.mk _ (pT a t)
noncomputable def io' (w : K) : RR E := AdjoinRoot.of _ (io a.th w)
set_option hygiene false in
local notation "y" => AdjoinRoot.root (X ^ 3 + X + 1 : E[X])
lemma r2 : (2 : RR E) = 0 := by rw [← map_ofNat (AdjoinRoot.of _) 2, e2, map_zero]
lemma psRoot_eq (t) : psRoot a t = io' a t.c0 + io' a t.c1 * y + io' a t.c2 * y ^ 2 := by
  simp [psRoot, pT, io', coL, Fin.sum_univ_three, ← C_mul_X_pow_eq_monomial]
lemma psRoot_add (s t) : psRoot a (fadd s t) = psRoot a s + psRoot a t := by
  simp only [psRoot_eq, io', fadd, io_xor _ e2, map_add]; ring
lemma psRoot_mul (s t) : psRoot a (fmul s t) = psRoot a s * psRoot a t := by
  have h : y ^ 3 + y + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := (X ^ 3 + X + 1 : E[X]))
    rwa [map_add, map_add, map_pow, map_one] at this
  have m : ∀ v w, io' a (kmul v w) = io' a v * io' a w := fun v w => by rw [io', io_mul _ e2 a.hth, map_mul]; rfl
  have x : ∀ v w, io' a (v ^^^ w) = io' a v + io' a w := fun v w => by rw [io', io_xor _ e2, map_add]; rfl
  simp only [psRoot_eq, fmul, m, x]
  linear_combination (io' a s.c1 * io' a t.c2 + io' a s.c2 * io' a t.c1 + io' a s.c2 * io' a t.c2 * y) * (h - y ^ 3 * r2 (E := E))
lemma psRoot_zero : psRoot a T.zero = 0 := by simp [psRoot_eq, io', T.zero, io_zero]
lemma psRoot_iff (s t) : s = t ↔ psRoot a s + psRoot a t = 0 := by
  refine ⟨fun h => by rw [h, ← two_mul, r2, zero_mul], fun h => (fadd_eq s t).1 ?_⟩
  rw [← psRoot_add, psRoot, AdjoinRoot.mk_eq_zero] at h
  have d : (X ^ 3 + X + 1 : E[X]).natDegree = 3 := by compute_degree!
  have z := eq_zero_of_dvd_of_natDegree_lt h ((Nat.lt_succ_of_le (n := (pT a _).natDegree) (m := 2)
    (natDegree_sum_le_of_forall_le _ _ fun s _ => (natDegree_monomial_le _).trans (by omega))).trans_eq d.symm)
  have c := fun n => congrArg (coeff · n) z
  simp only [pT, Fin.sum_univ_three, coeff_add, coeff_monomial, coL] at c
  ext1 <;> refine io_inj a ((io_zero _).trans (Eq.symm ?_))
  exacts [by simpa using c 0, by simpa using c 1, by simpa using c 2]
lemma psRoot_k (w) : psRoot a (kT w) = io' a w ∧ psRoot a one = 1 ∧ psRoot a yT = y ∧ psRoot a y2T = y ^ 2 := by
  simp [psRoot_eq, io', kT, one, yT, y2T, io_zero, io_one]

variable (x : ℕ → K) (β : Cube hc × Fin d.RD → Fin 64 → Z2) (pad : Pp → E)
lemma fm_ok (s) : ∀ l, fm d a Cn l s ((tabOf b d a Cn x).om β pad) = io a.th (coL (lcv (cells d a Cn β) l) s)
  | [] => by fin_cases s <;> exact (io_zero _).symm
  | e :: l => by
    have c : cellD d a Cn e.1 ((tabOf b d a Cn x).om β pad) = io a.th (cells d a Cn β e.1) := by
      unfold cellD cells; split_ifs
      · exact (io_one _).symm
      · rw [io_eq, ← Fin.sum_univ_eq_sum_range (fun z => a.th ^ z * _)]
        simp only [mk64_bit, mul_comm (a.th ^ _)]; rfl
      · exact (io_zero _).symm
    rw [fm, List.map_cons, List.sum_cons, LinearMap.add_apply, ← fm, fm_ok s l, LinearMap.smul_apply, c, smul_eq_mul,
      ← io_mul _ e2 a.hth, ← io_xor _ e2]
    fin_cases s <;> simp [coL, lcv, fadd, fmul]
lemma pv_fm (l) : AdjoinRoot.mk _ (pv (fm d a Cn l) ((tabOf b d a Cn x).om β pad)) = psRoot a (lcv (cells d a Cn β) l) := by
  simp only [pv, fm_ok]; rfl
lemma gl_eq (l c v j) : AdjoinRoot.mk _ ((layOf b d a Cn x l).gl ((tabOf b d a Cn x).om β pad) c v j) =
    (∑ t ∈ range 8, if (a.n6 j : ℕ) = 8 + t / 3 then AdjoinRoot.of _ (∑ z ∈ range 64, a.th ^ z *
      algebraMap Z2 E (od b d sel l t z ((layOf b d a Cn x l).ev v))) * y ^ (t % 3) else 0) +
    if l = 3 then (∑ s ∈ range 38, if rowOf s = a.n6 j then psRoot a (lcv (cells d a Cn β) (G d 0 s (a.nI c))) * psRoot a (lcv (cells d a Cn β) (G d 1 s (a.nI c))) else 0) +
      ∑ s ∈ range 44, if rowOf s = a.n6 j then psRoot a (lcv (cells d a Cn β) (G d 2 s (a.nI c))) else 0 else 0 := by
  rw [TL.gl, map_add, map_add, add_assoc (AdjoinRoot.mk _ _), ← add_zero (0 : RR E), ← ite_add_ite, add_zero]
  generalize (layOf b d a Cn x l).ev v = v
  dsimp only [layOf]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · simp only [smul_sum]
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [smul_monomial, ← map_sum]
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      congr 2
      simp only [smul_eq_mul, mul_sum, ← lft_up (b := v), lft, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, upb]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp
  · simp only [map_sum]
    refine (sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_).trans ((sum_ps d a fun q => ∑ s ∈ range 38, if 3968 + s = q then
      (if l = 3 ∧ rowOf s = a.n6 j then psRoot a (lcv (cells d a Cn β) (G d 0 s (a.nI c))) * psRoot a (lcv (cells d a Cn β) (G d 1 s (a.nI c))) else 0) else 0).trans ?_)
    · by_cases k : isG l (ps d a u i)
      · have := k.2
        rw [sum_eq_single_of_mem (ps d a u i - 3968) (mem_range.2 (by omega)) fun _ _ _ => if_neg (by omega),
          if_pos (Nat.add_sub_cancel' this.1)]
        simp only [k, true_and, if_true, eq_true k.1, decide_eq_true_eq, not_lt.2 this.1, if_false]
        split_ifs
        · rw [one_smul, map_mul, pv_fm, pv_fm]
        · simp
      · rw [sum_eq_zero]; · simp [k]
        intro s m
        have := mem_range.1 m
        split_ifs with p r; exacts [absurd ⟨r.1, by omega, by omega⟩ k, rfl, rfl]
    · have k : ∀ s < 38, pinv (3968 + s) < 3072 ∧ ppos (pinv (3968 + s)) = 3968 + s := by decide +kernel
      rw [sum_comm, sum_congr rfl fun s m => sum_one (by have := mem_range.1 m; omega) (k s (mem_range.1 m)).1 (k s (mem_range.1 m)).2 _]
      by_cases h : l = 3 <;> simp only [h, true_and, false_and, if_true, if_false, sum_const_zero]
  · by_cases h : l = 3 <;> simp only [h, true_and, false_and, if_true, if_false, sum_const_zero]
    · simp only [pv, Finset.sum_apply, LinearMap.sum_apply, map_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      split_ifs
      · rw [← pv_fm a x β pad, pv, map_sum]
      · simp
    · simp [pv]
/-- the 16 rows, as sums over slots -/
lemma inst_iff (Gs : ℕ → ℕ → ℕ → Lc) (I v) : (∀ r ∈ instF Gs I, dotv v r.ps = lcv v r.c) ↔ ∀ j < 64,
    (∑ t ∈ range 8, if j = 8 + t / 3 then io' a (v (OV I t)) * y ^ (t % 3) else 0) +
    ((∑ s ∈ range 38, if rowOf s = j then psRoot a (lcv v (Gs 0 s I)) * psRoot a (lcv v (Gs 1 s I)) else 0) +
      ∑ s ∈ range 44, if rowOf s = j then psRoot a (lcv v (Gs 2 s I)) else 0) = 0 := by
  have n : lcv v [] = T.zero := rfl
  have sp : ∀ P : ℕ → Prop, (∀ j, 16 ≤ j → P j) → ((∀ j < 64, P j) ↔ (∀ j ∈ List.range 4, P j) ∧ ∀ s ∈ List.range' 32 12, P (s - 28)) := fun P h =>
    ⟨fun k => ⟨fun j m => k j (by have := List.mem_range.1 m; omega), fun j m => k _ (by have := List.mem_range'_1.1 m; omega)⟩, fun k j _ => by
      by_cases p : j < 4; · exact k.1 j (List.mem_range.2 p)
      by_cases q : j < 16; · exact k.2 (j + 28) (List.mem_range'_1.2 (by omega))
      exact h j (by omega)⟩
  rw [sp _ fun j h => by
    rw [sum_eq_zero, sum_eq_zero, sum_eq_zero, add_zero, add_zero] <;> intro s m <;> have := mem_range.1 m <;> refine if_neg ?_
    exacts [by unfold rowOf; split <;> omega, by unfold rowOf; split <;> omega, by omega]]
  simp only [instF, List.forall_mem_append, List.forall_mem_map, psRoot_iff a]
  refine and_congr (forall₂_congr fun j m => Eq.congr_left ?_) (forall₂_congr fun j m => Eq.congr_left ?_)
  · have := List.mem_range.1 m
    interval_cases j <;> simp [sum_range_succ, rowOf, List.range', dotv, lcv_append, psRoot_add, psRoot_mul, add_assoc]
  · obtain ⟨p, q⟩ := List.mem_range'_1.1 m
    have : ∀ s, rowOf s = j - 28 ↔ s = j := fun s => by unfold rowOf; split <;> omega
    simp only [this, sum_ite_eq', mem_range]
    interval_cases j <;> simp [sum_range_succ, dotv, lcv_append, lcv_cons, n, oL, psRoot_add, psRoot_mul, psRoot_zero, (psRoot_k a _).1, psRoot_k a 0] <;> ring

end LayoutChecks
#print axioms LayoutChecks.gl_eq
