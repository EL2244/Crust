import Authority.AuthorityProofs.ApprovalKnowledge
import Authority.AuthorityProofs.ApprovalPlaces
import Validator.ValidatorProofs.LeafDecode
/-! Coins, messages and columns as read; rows on words give the tests. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs LoggedLedger.ApprovalProof
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.ApprovalWords
open _root_.ByteValidator.Core
attribute [local irreducible] tab ByteValidator.sum wts des rhos lk vk KA nvP ApTab.words apPlaces unit
def sB (s : Str) (o : ℕ) : B16 := syB (val (sl s o 2))
def k1 (co : Str) : (Fin (26 + 151 - 1) → B16) × (Fin 4 → F) := (fun i => sB co (2 * i), fun s => ckw co (22 + s))
def k2 (s : Str) (i : Fin 51) : F := ckw s i
theorem draws0 {ι : Type} [Fintype ι] {σ : ι → ℕ} (h : Function.Injective σ) (l : ∀ x, σ x < 32768) : Draws 0 (fun _ => True) fun a x => byN a (σ x) := fun E => by
  have inj : Function.Injective fun x => ((Fin.ofNat 512 (σ x / 64), Fin.ofNat 64 (σ x)) : Fin 512 × Fin 64) := fun x y e => by
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    exact h (by have := l x; have := l y; omega)
  rw [P_unif, pow_zero, div_one, one_mul]
  exact (PolyMultLevels.Pr_mono fun a x => x.2).trans_eq ((Pr_inst _ _ _).trans (Pr_slice inj E))
theorem law1 : Draws 0 (fun _ => True) fun a => k1 (acoin 0 a) :=
  (draws0 (σ := Sum.elim (fun z : Fin (26 + 151 - 1) × Fin 2 => 64 * 1 + 2 * z.1 + z.2) fun z : Fin 4 × Fin 16 => 64 * 1 + 16 * (22 + z.1) + z.2) (by
    rintro (⟨x, t⟩ | ⟨x, t⟩) (⟨y, u⟩ | ⟨y, u⟩) e <;> simp [Fin.ext_iff] at e ⊢ <;> omega) (by rintro (x | x) <;> simp <;> omega)).then
    (.equiv ((Equiv.sumArrowEquivProdArrow _ _ _).trans (.prodCongr ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => Tables.syE))
      ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => kwE))))) fun a _ => ⟨trivial, trivial, Prod.ext
      (funext fun i => congrArg (fun s => syB (val s)) (sl_out a (n := 416) 1 (by omega))) (funext fun j => congrArg phi (word_out a (n := 416) 1 (by omega)))⟩
theorem law2 : Draws 0 (fun _ => True) fun a => k2 (acoin 1 a) :=
  (draws0 (σ := fun z : Fin 51 × Fin 16 => 64 * 1 + 16 * z.1 + z.2) (by rintro ⟨x, t⟩ ⟨y, u⟩ e; simp [Fin.ext_iff] at e ⊢; omega) (fun x => by omega)).then
    (.equiv ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => kwE))) fun a _ => ⟨trivial, trivial, funext fun j => congrArg phi (word_out a (n := 816) 1 (by omega))⟩
theorem step0 {C : Type} {i j : Fintype C} {m : ℝ} {P : C → Prop} (h : @Off _ i m P) {k : Ans → C} (d : @Draws _ _ _ _ j 0 (fun _ => True) k)
    {fin : List Str → List Ans → Prop} {n ms as} (t : ∀ a, P (k a) → ∀ x, Core.Safe (8 * m) (fun _ _ => True) fin n (ms ++ [x]) (as ++ [a])) :
    Core.Safe (8 * m) (fun _ _ => True) fin (n + 1) ms as := by
  cases Subsingleton.elim i j
  obtain ⟨B, b, p⟩ := h
  have := (TapeTheorems.Law.P_mono (U Ans) (A := fun a => True ∧ ¬ ∀ x, Core.Safe (8 * m) (fun _ _ => True) fin n (ms ++ [x]) (as ++ [a]))
    fun a y => ⟨y.1, not_not.1 fun z => y.2 (t a (p _ z))⟩).trans (d B)
  show 8 * _ ≤ 8 * m
  linarith
theorem rs_eq (co : Str) : rs co = rV (k1 co).2 := Array.ext (by rw [rs, rV, tab_size, tab_size]) fun s a _ => by
  have l : s < 4 := rs_size co ▸ a
  rw [← getElem!_pos, ← getElem!_pos, rs, rV, tab_get _ l, tab_get _ l, k1]
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt l, ← ckw_dr]; rfl
theorem ths_eq (s : Str) : ths s = .ofFn (k2 s) := Array.ext (by simp [ths, words_eq]) fun i _ b => by
  rw [← getElem!_pos, Array.getElem_ofFn]; exact kws_get s (by simpa using b)
noncomputable def pre (T : ApTab) (o : (Fin (26 + 151 - 1) → B16) × (Fin 4 → F)) (θ : Fin 51 → F) (m2 m3 : Str) :
    LoggedLedger.ApprovalProof.Pre B16 F (Fin 26) (Fin 8) (Fin 136) (Fin 4 → F) (Fin (26 + 151 - 1) → B16) :=
  ⟨o.1, o.2, fun e => nvP 69 fun i => sB m2 (32 + 52 * i + 2 * e), fun p => kw m2 (225 + p) + (wts T (rV o.2) (unit p)).2, dl θ,
    fun u => nvP 101 fun i => kaB.repr (kw m3 i) u⟩
def colA (u : Str) : Col B16 (Fin 26) (Fin 135) (Fin 8) := (fun e => sB u (334 + 2 * e), fun i => sB u (32 + 2 * ew i))
theorem nv_ev (n) (a : ℕ → B16) (x) : (nvP n a).eval x = ∑ i ∈ range n, a i * (Xr B16 i).eval x := by simp only [nvP, eval_finsetSum, eval_mul, eval_C]
theorem nv_nd (d) (a : ℕ → B16) : (nvP (d + 1) a).natDegree ≤ d := Hide.nd (by unfold nvP; exact nov_deg _ _) le_rfl
theorem syms_eq (s o) {n} (h : n ≤ 8) : syms s o n = ∑ j : Fin 8, (if j.1 < n then sB s (o + 2 * j) else 0) • kaB j := by
  rw [sum_congr rfl fun j _ => by rw [kaB_apply], ← sum_range fun j => (if j < n then sB s (o + 2 * j) else 0) • KA[j]!,
    ← sum_subset (range_mono h) fun j _ m => by rw [if_neg (mt mem_range.2 m), zero_smul]]
  exact sum_congr rfl fun j m => by rw [if_pos (mem_range.1 m)]; exact mul_comm _ _
variable {T : ApTab} (ok : Ok T) (hm : Str) {co rt m2 m3 : Str} {w : ℕ → F} {p : ℕ → ℕ → F} {col : ℕ → Str} (h : ApAlg w p rt m2 m3 col)
include ok h
theorem clear {r θ g} (a : w 15 = (wts T (rV r) (.ofFn θ)).2) (b : ∀ i < 28, w (1200 + i) = (rhos (rV r))[i]!) (c : ∀ i < 136, w (1228 + i) = (des (.ofFn θ))[i]!) :
    Clear (inner T hm (ckw rt)) kaB xk 68 (pre T (g, r) θ m2 m3) := by
  have e : (rV r).size = 4 := tab_size _ _
  refine ⟨fun _ => nv_nd _ _, fun s l => ?_, fun _ => (nv_nd _ _).trans (by simp), fun u => ?_⟩
  · have q : ∀ o n, o + n ≤ 34 → up (tab 136 fun p => (pre T (g, r) θ m2 m3).y (Fin.ofNat _ p) + (wts T (rV r) (unit p)).2) s o n =
        ∑ j ∈ range n, kw m2 (225 + o + 34 * s + j) ^ 2 ^ jq (o + j) := fun o n k => by
      rw [up, sum_eq]
      refine sum_congr rfl fun j m => ?_
      have : 34 * s + (o + j) < 136 := by have := mem_range.1 m; omega
      rw [tab_get _ this, frob_eq, pre]
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt this, CharTwo.add_cancel_right]
      rw [show 225 + (34 * s + (o + j)) = 225 + o + 34 * s + j by omega]
    have j : (∀ j ∈ range 2, jq (0 + j) = 8 * j) ∧ (∀ j ∈ range 16, jq (2 + j) = j) ∧ ∀ j ∈ range 16, jq (18 + j) = j := by decide
    have d : ∀ f : ℕ → F, ∑ i ∈ range 4, (lag (wt s) 4)[i]! * f i = f s := fun f => by
      rw [sum_congr rfl fun i m => by rw [lag_get' _ (mem_range.1 m), ← Lg, lg_at (by decide) (mem_range.1 m) l, ite_mul, one_mul, zero_mul], sum_ite_eq', if_pos (mem_range.2 l)]
    have z := h.h s (by omega)
    rw [d, d, add0.1 (h.e s l), add0.1 (h.f s l), add0.1 ((add_assoc _ _ _).symm.trans (h.v s l)), add0] at z
    refine (congrArg₂ _ ((q 0 2 (by omega)).trans ?_) ((q 2 16 (by omega)).trans ?_)).trans (z.trans (congrArg₂ _ ((q 18 16 le_rfl).trans ?_).symm ?_))
    exacts [sum_congr rfl fun i m => by rw [j.1 i m], sum_congr rfl fun i m => by rw [j.2.1 i m], sum_congr rfl fun i m => by rw [j.2.2 i m],
      sum_congr rfl fun i m => by have := mem_range.1 m; rw [add_assoc, b _ (by omega), rhos_get _ e l this]; rfl]
  · have x : ∀ i, ∑ ω, (Xr B16 i).eval (xk ω) = if i = 31 then 1 else 0 := fun i => Subtype.ext (by
      rw [IntermediateField.coe_sum, apply_ite Subtype.val]
      exact ((sum_congr rfl fun ω _ => Xr_eval _ _).trans (sum_range fun a => aeval (wt a) (Xp i)).symm).trans (sum_wt 5 (by decide) i))
    have t := h.t
    rw [add_assoc, add0, a, (wts_lin ok e _).1, sum_range, ← sum_add_distrib] at t
    simp only [pre, nv_ev]
    rw [sum_comm]
    simp only [← mul_sum, x, mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos (mem_range.2 (by decide : 31 < 101)), t]
    exact congrArg (kaB.repr · u) (sum_congr rfl fun i _ => by rw [c _ i.2, mul_add, add_comm, dl])
theorem fits {θ q} (l : q < 37) {y : B16} (a : w (1364 + q) = sb y 5) (b : ∀ e < 5, (∀ q' < 37, ∀ i < 151, p (5 * q + e) (256 * q' + i) = if q' ≠ q then 0 else
      if e < 4 then ∑ j ∈ range (min 8 (26 - 8 * e)), KA[j]! * sym co (2 * (8 * e + j + i))
      else if i < 135 then ∑ c ∈ range 32, (wts T (rV (k1 co).2) (.ofFn θ)).1[32 * i + c]! * Lg wt 32 c y else 0) ∧
      ∀ e' < 5, ∀ i < 101, p (5 * q + e) (256 * (40 + e') + i) = if e' = e then aeval (y : F) (Xp i) else 0) :
    Fits (inner T hm 0) kaB xk (Xr B16 32) Γ (pre T (k1 co) θ m2 m3) y (colA (col q)) := by
  have row : ∀ e < 5, apOwn w q e (col q) + (∑ r ∈ range 151, sym (col q) (32 + 2 * r) * p (5 * q + e) (256 * q + r) +
      ∑ i ∈ range (if e < 4 then 69 else 101), apMsg m2 m3 e i * ((Xr B16 i).eval y : B16)) = 0 := fun e k => by
    rw [← h.c q l e k, sum_eq_single_of_mem q (mem_range.2 l) fun q' m n => sum_eq_zero fun i x => by rw [(b e k).1 _ (mem_range.1 m) _ (mem_range.1 x), if_pos n, mul_zero],
      sum_eq_single_of_mem e (mem_range.2 k) fun e' m n => sum_eq_zero fun i x => by
        rw [(b e k).2 _ (mem_range.1 m) _ ((mem_range.1 x).trans_le (by split <;> decide)), if_neg n, mul_zero]]
    exact congrArg _ (congrArg _ (sum_congr rfl fun i x => by rw [(b e k).2 _ k _ ((mem_range.1 x).trans_le (by split <;> decide)), if_pos rfl, Xr_eval]))
  have mu : ∀ (x : F) (z : B16), x * z = z • x := fun x z => mul_comm _ _
  have ms : ∀ n (f : ℕ → F), kaB.repr (∑ i ∈ range n, f i) = ∑ i ∈ range n, kaB.repr (f i) := fun _ _ => map_sum _ _ _
  refine ⟨fun e => ?_, fun u => ?_⟩
  · have k : e.1 / 8 < 4 := by omega
    have z := row _ (k.trans (by decide))
    rw [sum_congr rfl fun r m => by
      rw [(b _ (by omega)).1 q l r (mem_range.1 m), if_neg (by simp), if_pos k, mul_comm, show sym (col q) (32 + 2 * r) = sB (col q) (32 + 2 * r) from rfl, mu,
        show ∑ j ∈ range _, KA[j]! * sym co (2 * (8 * (e.1 / 8) + j + r)) = syms co (2 * (8 * (e.1 / 8) + r)) _ from sum_congr rfl fun j _ => by ring_nf]] at z
    have z := congrArg (kaB.repr · (Fin.ofNat 8 e)) z
    have n : (Fin.ofNat 8 e).1 < min 8 (26 - 8 * (e.1 / 8)) := by rw [Fin.val_ofNat]; omega
    simp only [apOwn, apMsg, if_pos k, mu, syms_eq _ _ (min_le_left _ _), map_add, map_smul, ms, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, kaB.repr_sum_self, if_pos n, smul_eq_mul, Finsupp.zero_apply] at z
    rw [← add_assoc, CharTwo.add_eq_zero, sum_range, ← ew.sum_comp, Fin.val_ofNat] at z
    refine (nv_ev _ _ _).trans (((sum_congr rfl fun i _ => ?_).trans z.symm).trans (congrArg₂ _ (congrArg _ (by omega)) ((sum_congr rfl fun i _ => ?_).trans (full_apply _ _ _).symm)))
    · rw [mul_comm, show 32 + 52 * i + 16 * (e.1 / 8) + 2 * (e.1 % 8) = 32 + 52 * i + 2 * e by omega]
    · rw [mul_comm, show 2 * (8 * (e.1 / 8) + ew i) + 2 * (e.1 % 8) = 2 * (e + ew i) by omega]; rfl
  · have z := row 4 (by decide)
    have lg : ∀ c : Fin 32, Lg wt 32 c y = ((@Lagrange.basis _ _ _ (fun _ _ => Classical.propDecidable _) univ xk c).eval y : B16) := fun c => by
      have s := lag_spec ⟨xk, xk_inj⟩ c
      refine (pd_eq (pd_lg (by decide) c.2 PD.id') s.1 (range 32) (fun i m => ?_) (by simp) _).trans ((aeval_algebraMap_apply F y _).trans (by rw [coe_aeval_eq_eval]; rfl))
      have m := mem_range.1 m
      exact ⟨by omega, (lg_at (by decide) c.2 m).trans ((s.2 ⟨i, m⟩).trans (by simp only [Fin.ext_iff])).symm⟩
    rw [sum_range_add _ 135 16, sum_eq_zero (s := range 16) fun r m => by
      rw [(b 4 (by omega)).1 q l _ (by have := mem_range.1 m; omega), if_neg (by simp), if_neg (by decide), if_neg (by omega), mul_zero], add_zero, sum_range (n := 135),
      sum_congr rfl fun (r : Fin 135) _ => by
        rw [(b 4 (by omega)).1 q l r (by omega), if_neg (by simp), if_neg (by decide), if_pos r.2, mul_comm, show sym (col q) (32 + 2 * r) = sB (col q) (32 + 2 * r) from rfl, mu, sum_range,
          sum_congr rfl fun (c : Fin 32) _ => by rw [lg, mu, (wts_lin ok (r := rV _) (tab_size _ _) _).2 _ (by omega)]], apOwn, if_neg (by decide), a, sb_eq, ← Xp_two_pow, ← Xr_eval, mul_comm, mu] at z
    have z := congrArg (kaB.repr · u) z
    simp only [apMsg, lt_self_iff_false, if_false, mu, syms_eq _ _ le_rfl, map_add, map_smul, ms, map_sum (s := (univ : Finset (Fin 135))),
      map_sum (s := (univ : Finset (Fin 32))), map_zero, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, kaB.repr_sum_self, if_pos u.2, smul_eq_mul, Finsupp.zero_apply] at z
    rw [← add_assoc, CharTwo.add_eq_zero] at z
    refine (nv_ev _ _ _).trans (((sum_congr rfl fun i _ => mul_comm _ _).trans z.symm).trans (congrArg₂ _ (congrArg₂ _ (congrArg _ ?_) (congrArg _ (congrArg _ ?_))) (sum_congr rfl fun i _ => ?_)))
    · show _ = 32 + 2 * (143 - 8 * 0 + u.1); omega
    · show _ = 32 + 2 * (143 - 8 * 1 + u.1); omega
    · rw [mul_comm, LoggedLedger.ApprovalProof.wt, @Lagrange.interpolate_apply _ _ _ (_), eval_finsetSum]
      exact congrArg₂ _ (sum_congr rfl fun c _ => by rw [eval_mul, eval_C, mul_comm]; rfl) rfl
omit ok h
theorem words_inj {s t : Str} {n} (a : s.length = 16 * n) (b : t.length = 16 * n) (h : ∀ i < n, ckw s i = ckw t i) : s = t := lane_ext (a.trans b.symm) fun i l => by
  have := phi_bij.1 (h (i / 2) (by omega))
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  exacts [(by omega : 2 * (i / 2) = i) ▸ congrArg F.lo this, (by omega : 2 * (i / 2) + 1 = i) ▸ congrArg F.hi this]
end ByteValidator.ApprovalWords
