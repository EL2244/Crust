import Acceptance.AcceptanceProofs.CheckRows
import Acceptance.AcceptanceProofs.ListPolynomials
import Acceptance.AcceptanceProofs.Elimination
import Validator.ValidatorProofs.LeafKeepTest
import Validator.ValidatorProofs.RefGates
import Authority.AuthorityProofs.DeviceRows
/-! The prover's strings meet the rows of the group. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.SealProver
open ApprovalWords Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum dot dotAt ubs wbs kws symsGo fit red psum nvL XL Tables.colW Tables.cx Tables.awAt gatesV
theorem frame_app (a b d) : ∃ t, frame a b d = d ++ t := ⟨_, List.append_assoc ..⟩
theorem sy_tau (a : F) : sy (phiInv a).toNat = tau a := by
  conv_rhs => rw [← phi_inv a, tau, Module.Basis.coord_apply, kaB_repr]
  rfl
theorem low_of {a b : F} {c : B16} (h : c = tau (a + b)) : (phiInv (a + (c + b))).toNat % 2 ^ 16 = 0 := by
  have : tau (a + (c + b)) = 0 := by rw [add_left_comm, map_add, tau_B, h, CharTwo.add_self_eq_zero]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases l : i < 16
  · have e := ze16_repr (phiInv (a + (c + b))).toNat ⟨i, l⟩
    rw [show syB _ = 0 from Subtype.ext ((sy_tau _).trans (congrArg _ this)), map_zero] at e
    rw [b2_inj (e.symm.trans rfl : _ = b2 false), Bool.and_false]
  · rw [decide_eq_false l, Bool.false_and]
theorem kw_wbs {s : Str} (l : s.length = 32) {n j} (f t) (h : j < n) : kw (s ++ wbs n f ++ t) j = f j := by
  rw [List.append_assoc]; exact (ckw_skip _ (n := 2) l j).trans (ckw_wbs t h)
theorem nv_congr {R : Type} [Field R] [Algebra F2 R] {n} {a b : ℕ → R} (h : ∀ i < n, a i = b i) : nvP n a = nvP n b := sum_congr rfl fun i m => by rw [h i (mem_range.1 m)]
theorem mz_ubs {s : Str} (l : s.length = 32) {f : ℕ → F} (g : ℕ → B16) (t) (h : ∀ i < 7008, f i = g i) : mz (s ++ ubs 7008 f ++ t) = nvP 7008 g :=
  nv_congr fun i m => Subtype.ext (by
    rw [List.append_assoc]; exact (sym_skip _ l _).trans ((sym_ubs t m (h i m ▸ (g i).2)).trans (h i m)))
theorem nv_eval (n) (g : ℕ → B16) (p) : ((nvP n g).eval (wtB p) : B16) = ∑ i ∈ range n, (g i : F) * aeval (wt p) (Xp i) := by
  rw [nvP, eval_finset_sum, AddSubmonoidClass.coe_finset_sum]
  exact sum_congr rfl fun j m => by rw [eval_mul, eval_C, IntermediateField.coe_mul, Xr_eval]; rfl
theorem nv_cf {R : Type} [Field R] [Algebra F2 R] {n : ℕ} {g : R[X]} (h : g.degree < n) : nvP n (cf R · g) = g := (nov_expand h).symm
theorem nv_zero (n) : nvP n (fun _ => (0 : F)) = 0 := by simp [nvP]
theorem grad_nv (n) (a : ℕ → F) : grad (fun j : Fin n => Xr B16 j) (a ·) = nvP n a := by
  simpa only [zero_add, smul_eq_C_mul, nvP] using grad_eq n 0 a
/-- A last message of constant value c. -/
theorem const6 (c : B16) : ∃ m, ∀ a, (mz m).eval a = c := ⟨zero 32 ++ ubs 7008 (fun i => (if i = 0 then c else 0 : B16)) ++ [], fun a => by
  rw [mz_ubs (zero_len _) (fun i => if i = 0 then c else 0) [] fun _ _ => rfl, nvP, sum_eq_single 0 (fun i _ n => by simp [n]) (by simp)]
  simp [xr4.1]⟩
variable {T : Tables} (k : T.Ok) (x : Stmt) {bit : ℕ → ℕ → ℕ → Bool} (po : ℕ) (off : ∀ j b i, j < 56 ∨ 56 + T.g.size ≤ j → bit j b i = false)
variable (bit) in
noncomputable def cB (j I : ℕ) : B16 := ∑ t : Fin 16, b2 (bit j (16 * (I % 4) + t) (I / 4)) • ze16 t
theorem cB_val (j I) : cf16 bit j I = cB bit j I := by
  rw [cf16, cB, sum_eq, ← Fin.sum_univ_eq_sum_range (fun t => if bit j (16 * (I % 4) + t) (I / 4) then ZE[t]! else 0), AddSubmonoidClass.coe_finset_sum]
  exact sum_congr rfl fun t _ => by rw [b2_smul]; split; exacts [(ze16_apply t).symm, rfl]
variable (T bit) in
noncomputable def fR (j : Fin T.nw) : B16[X] := nvP (4 * 1624) (cB bit j)
variable (T bit) in
noncomputable def wR (j : Fin T.nw) (b : Fin 64) : F2[X] := nvP 1624 fun i => b2 (bit j b i)
theorem pp_eq : lay.pp (fR T bit) = wR T bit := funext₂ fun j b => by
  have c := rd16_nv (duB b) (p := b / 16) (by omega) 1624 (cB bit j)
  rw [← show lay.β b = C (duB b) * btP (b / 16) from rfl, ← fR] at c
  rw [Layout.pp, Layout.cmp, show lay.rd = rd16 from rfl, c, lay.pr_fix _ (nv_deg _ _), wR]
  refine nv_congr fun i _ => ?_
  rw [show duB b = duB (⟨b % 16, by omega⟩ : Fin 16) from Subtype.ext (by simp [duB]), du_repr, cB, Module.Basis.repr_sum_self]
  dsimp only; congr 2 <;> omega
theorem toP_mod {j n} (h : j < 2 ^ 13) (l : n ≤ 2 ^ 13) (f) : toP (padd (XL j 13) (nvL n f)) = Xr F j + nvP n f := by rw [toP_add, toP_X h, toP_nv l]
theorem toP_row {n} (l : n ≤ 2 ^ 13) (c : F) (u : List F) (f) : toP (pmul (u.map (c * ·)) (nvL n f)) = C c * toP u * nvP n f := by rw [toP_mul, toP_map, toP_nv l]
theorem red_mk {M P} (e : toP M = P) (m : P.Monic) (d : P.natDegree = 640) (l) :
    (toP (red M l)).degree < (640 : ℕ) ∧ AdjoinRoot.mk P (toP (red M l)) = AdjoinRoot.mk P (toP l) := by
  subst e; exact (red_ok m d l).imp_right AdjoinRoot.mk_eq_mk.2
theorem eta {o : Coin1 F Unit 640} {M a : V} (o1 : Mod o.1 = Xr F 640 + nvP 640 (M[·]!)) (o2 : o.2 = fun j _ => a[j.1]!) : ∃ η : F[X], η.degree < (640 : ℕ) ∧
    AdjoinRoot.mk _ η = ClaimLayer.dot (AdjoinRoot.root _) ((first k).ψ o) (fR T bit) ∧ ∀ s t : Str, s.length = 32 → nvP 640 (kw (s ++ m1 T bit M a ++ t)) = η := by
  obtain ⟨d, v⟩ := red_mk ((toP_mod (by omega) (by omega) _).trans o1.symm) (Mod_monic _) (Mod_deg _) (psum (fun j =>
    pmul ((if j < 8 then [1] else nvL 640 fun i => a[i]!.pow (j / 8 + 2)).map (KA[j % 8]! * ·)) (nvL 6496 (cf16 bit j))) T.nw)
  refine ⟨_, d, v.trans ?_, fun s t l => nv_fit (n := 10) (by omega) (by omega) d (fun p _ => pev_eq _ _) fun i m => kw_wbs l _ t m⟩
  rw [toP_sum, map_sum, ← Fin.sum_univ_eq_sum_range fun j => AdjoinRoot.mk (Mod o.1) (toP (pmul ((if j < 8 then [1] else nvL 640 fun i =>
    a[i]!.pow (j / 8 + 2)).map (KA[j % 8]! * ·)) (nvL 6496 (cf16 bit j))))]
  refine sum_congr rfl fun j _ => ?_
  rw [toP_row (by omega), map_mul, ← aeval_map_algebraMap F, AdjoinRoot.aeval_eq]
  refine congrArg₂ _ (congrArg _ (congrArg₂ _ (congrArg _ (kaB_apply ⟨j % 8, by omega⟩).symm) ?_)) (congrArg _ ?_)
  · by_cases s : j.1 < 8
    · rw [if_pos s, show ((first k).num j).1 = none from if_pos s, toP_one]; rfl
    · rw [if_neg s, show ((first k).num j).1 = some _ from if_neg s, toP_nv (by omega), nvP, ← Fin.sum_univ_eq_sum_range fun i => C (a[i]!.pow (j / 8 + 2)) * Xr F i]
      simp only [Option.elim_some, o2, first, monv, Finsupp.prod_single_index, pow_zero, pow_eq, Xr, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  · rw [fR, nvP, nvP, Polynomial.map_sum]
    exact sum_congr rfl fun i _ => by rw [Polynomial.map_mul, map_C, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, cB_val]; rfl
include off
theorem col_eq (p t) : T.colB (col T bit p ++ t) = fun j => (fR T bit j).eval (wtB p) := funext fun j => Subtype.ext (by
  have e : (ByteValidator.sum 6496 fun I => cf16 bit j I * (Xt (wt p) 1 13)[I]!) = ((fR T bit j).eval (wtB p) : B16) := by
    rw [fR, nv_eval, sum_eq]; exact sum_congr rfl fun i m => by rw [cB_val, Xt_get _ _ (by have := mem_range.1 m; omega), one_mul]
  unfold colB
  split_ifs with l
  · rw [col, List.append_assoc]; exact (sym_skip _ (zero_len 32) _).trans ((sym_ubs t l (e ▸ Subtype.property _)).trans e)
  · simp [fR, nvP, cB, off j _ _ (.inr (by unfold ns at l; omega)), b2])
theorem comb_eq (γ : Fin T.nw → Fin 64 → F) (g : ℕ → ℕ → F) (h : ∀ (j : Fin T.nw) c, 56 ≤ j.1 → j < 56 + T.g.size → γ j c = g j c) :
    comb γ (wR T bit) = nvP 1624 fun i => ∑ j ∈ range T.nw, ∑ c ∈ range 64, if bit j c i then g j c else 0 := by
  simp only [comb, wR, nvP, Polynomial.map_sum, map_sum, mul_sum, sum_mul]
  refine Eq.trans (sum_congr rfl fun j _ => sum_comm) (sum_comm.trans (sum_congr rfl fun i _ => ?_))
  rw [Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun c _ => ?_
  cases e : bit j c i
  · simp [b2]
  · rw [h j c (by_contra fun n => by rw [off _ _ _ (.inl (by omega))] at e; cases e) (by_contra fun n => by rw [off _ _ _ (.inr (by omega))] at e; cases e)]
    simp [b2, Xr]
omit off in
theorem wd0 (u) {j : Fin T.nw} (c) (l : 56 ≤ j.1) : T.wd u j c = 0 := by
  rw [Tables.wd, show wideIx _ _ = none from Option.eq_none_iff_forall_ne_some.2 fun i h => by have := wide_lt h; omega]; rfl
theorem g0_eq (r) : comb ((Tables.inner x po k).γ0 r) (wR T bit) = 0 := by
  rw [comb_eq off _ (fun _ _ => 0) fun j c l _ => by simp [Tables.inner, Grid.inner, Grid.γ0, grid, wd0 _ _ l]]; simp [nvP]
theorem g_eq (a b d) : comb ((Tables.inner x po k).γ (a, b, d)) (wR T bit) = nvP 1624 ((vv T bit a b d)[·]!) := by
  rw [comb_eq off _ (fun j c => (lag a 64)[c]! * ((lag b 32)[T.g[j - 56]! % 32]! * (lag d T.m3)[T.g[j - 56]! / 32]!)) fun j c l m => ?_]
  · exact nv_congr fun i l => by rw [vv, tab_get _ l]; simp only [sum_eq]
  have := k.g (j - 56)
  show (T.cel j c).elim 0 _ + _ * T.wd 0 j c = _
  rw [wd0 _ _ l, mul_zero, add_zero, cel, if_pos (by omega), lag_get' _ c.2, lag_get' _ (by omega), lag_get' _ (by unfold m3; omega)]; rfl
theorem phi_eq (n : Cn) (a b d) : Phi T x bit n.c a b d = (Tables.inner x po k).Φ (wR T bit) (T.el n) a b d := by
  have e : ∀ f : ℕ → F, (fun i : ℕ => (tab 1664 fun n => (entIx n).elim 0 f)[i]!) = fun i => (entIx i).elim 0 f := fun f => funext fun i => by
    rw [tab_get']; split; · rfl
    rw [entIx, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  refine Eq.trans ?_ ((Tables.inner x po k).last _ _ (a, b, d)).symm
  rw [g_eq k x po off, g0_eq k x po off, show (0 : F[X]) = nvP T.DL fun _ => 0 by simp [nvP]]
  refine Eq.trans ?_ (fin_eq k ⟨#[], #[], n.c, #[], #[], a, b, d, 0, 0⟩ x (fun _ _ => rfl) po _ _).symm
  simp only [Phi, sum_eq, gatesV_eq, zero_mul, sum_const_zero, add_zero, e, congrFun (e _)]
  exact congrArg _ (sum_congr rfl fun i m => by rw [tab_get _ (mem_range.1 m), Sym_congr _ _ fun n l => tab_get _ l])
omit off in
theorem mz_dot (m p) : ByteValidator.dot (symsGo 7008 (m.drop 32) #[]) (Xt (wt p) 1 13) 7008 = ((mz m).eval (wtB p) : B16) := by
  rw [dot_eq, mz, nv_eval]
  exact sum_congr rfl fun i l => by rw [syms_get _ _ (mem_range.1 l), Xt_get _ _ (by have := mem_range.1 l; omega), one_mul]; rfl
end ByteValidator.SealProver
