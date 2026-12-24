import Validator.ValidatorProofs.LeafBasis
/-! The test keep is the test of the layout protocol at that point. -/
open Finset Polynomial Module ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
attribute [local irreducible] tab Xt gauss mkLin appLin toNov toMon quo pows lagWith lagDen ByteValidator.sum ByteValidator.dot
theorem grad_eq (s o) (f : ℕ → F) : grad (fun j : Fin s => Xr B16 (o + j)) (f ·) = ∑ j ∈ range s, f j • Xr F (o + j) := by
  rw [grad, ← Fin.sum_univ_eq_sum_range fun j => f j • Xr F (o + j)]
  exact sum_congr rfl fun j _ => by rw [Xr, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, smul_eq_C_mul]
theorem form_grad (φ : F[X] →ₗ[F] F) {q : V} (h : ∀ j < 2 ^ 10, q[j]! = φ (Xr F j)) (f : ℕ → F) :
    φ (grad (fun j : Fin 640 => Xr B16 j) (f ·)) = ∑ j ∈ range 640, f j * q[j]! := by
  have := grad_eq 640 0 f
  simp only [zero_add] at this
  rw [this, map_sum]
  exact sum_congr rfl fun j m => by rw [map_smul, h _ (by have := mem_range.1 m; omega), smul_eq_mul]
section
variable (c : Cx) (X : V)
def cLm : Array V := mkLin (tab 128 fun b => appLin (mkLin (tab 128 fun i => X[4 * i]!)) c.IT[b]!)
def cB : V := tab 64 fun k => DUa[k % 16]! * ByteValidator.sum 4 fun j => if BT[k / 16]!.testBit j then X[j]! else 0
def cM : F := X[512]! + appLin (cLm c X) c.x128
def cQ : V := toNov 10 (quo X[1]! c.sh 1023)
def cR' (T : Tables) (n : Cn) (j : ℕ) : F :=
  if j < 64 then ByteValidator.sum 64 (fun k => (wideIx j k).elim 0 fun i => (cB X)[k]! * appLin (cLm c X) c.wd[i]!) + if j = 8 then cM c X else 0
  else (if j - 64 < T.g.size then appLin (mkLin (tab 128 fun b => ByteValidator.sum 64 fun k => (cB X)[k]! * appLin (cLm c X) (c.ga[b]!)[k]!)) c.cs[j - 64]! else 0) +
    if j - 64 < T.nO then n.aa[j - 64]! * cM c X else 0
theorem colW_mb (T : Tables) (n) : (T.colW n c X).mb = cM c X * (n.Mx (cQ c X) * (n.Mx X)⁻¹) := rfl
theorem colW_W (T : Tables) (n) : let mb := (T.colW n c X).mb; (T.colW n c X).W = tab (64 * T.NB) fun j => cR' c X T n j +
    (tab (8 * T.NB) fun e => if e = 0 then 0 else if e = 1 then mb else ByteValidator.dot c.pw[e]! (tab 640 fun j => mb * X[j]! + cM c X * (cQ c X)[j]!) 640)[j / 8]! *
      KA[j % 8]! := rfl
end
theorem wide_lt {j c i} (h : wideIx j c = some i) : i < 2176 ∧ j < 64 := by
  unfold wideIx at h; split_ifs at h <;> cases h <;> omega
theorem nv_deg {R : Type} [Field R] [Algebra F2 R] (n) (a : ℕ → R) : (nvP n a).degree < n := nov_deg _ _
theorem spec_of {W L G V : Type} [Fintype W] {x : First B16 F W L G V 640 256} {o N S y} {m z : B16[X]} {R' : W → B16[X]} {a : B16}
    {u : W → B16} {w : W → F} {mb : F} (ne : leval (a : F) (Mod o.1) ≠ 0)
    (e : mb = (m.eval a : B16) * (hiL S N a (Mod o.1) / leval (a : F) (Mod o.1)))
    (g : ∀ i, w i = ((R' i).eval a : B16) + (mb * leval (a : F) (x.psi o (x.num i).1) + (m.eval a : B16) * hiL S N a (x.psi o (x.num i).1)) * x.κ (x.num i).2)
    (h : tau (∑ i, (u i : F) * w i + ((z.eval a : B16) + mb * leval (a : F) y)) = 0) : SpecTest x o tau (X ^ N) S y m R' z a u := by
  refine ⟨ne, ?_⟩
  rw [← sub_eq_zero, sub_add_eq_sub_sub, ← tau_B (eval a z - _), ← smul_eq_mul, ← map_smul, ← map_sub, ← h, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
    CharTwo.sub_eq_add, smul_add, smul_sum, IntermediateField.coe_add, AddSubmonoidClass.coe_finset_sum, add_comm (Subtype.val _), add_add_add_comm,
    ← sum_add_distrib]
  refine congrArg _ (congrArg₂ _ (sum_congr rfl fun i _ => ?_) (congrArg _ ((mul_assoc _ _ _).symm.trans (congrArg (· * _) e.symm))))
  rw [g, e]
  show (_ * _ : F) + _ * ((leval (a : F) _ * (hiL S N a _ / leval (a : F) _) - hiL S N a _) * (_ * _)) = _
  rw [CharTwo.sub_eq_add]; ring
namespace Tables
structure CIs (T : Tables) (n : Cn) (c : Cx) : Prop where
  IT : c.IT = gauss (Xt n.th 1 7)
  sh : c.sh = toMon (fun j => if j < 384 then 0 else n.S[j - 384]!) 10 0
  cs : c.cs = T.g.map fun g => (lag n.r1 32)[g % 32]! * (lag n.r2 (4 * T.be + 1))[g / 32]!
  wd : c.wd = tab 2176 fun i => (tab 17 fun u => if u = 0 then (lag n.r2 (4 * T.be + 1))[4 * T.be]! else if u = 1 then n.xi else
    n.xi * [n.r0, n.r1, n.r2][(u - 2) / 5]!.pow ((u - 2) % 5 + 1))[i / 128]! * ZE[i % 128]!
  ga : c.ga = tab 128 fun b => tab 64 fun c => XB[b]! * (lag n.r0 64)[c]!
  pw : c.pw = pows n.a (8 * T.NB)
  x128 : c.x128 = sb n.th 7
theorem cx_is (T : Tables) (n) : T.CIs n (T.cx ⟨#[], lagDen 64, lagDen 32, lagDen T.m3, []⟩ n) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
variable {T : Tables} (k : T.Ok) (x : Stmt) (po : ℕ) {n : Cn} {d : Cx} (Z : T.CIs n d) {b : B16} {Y : V} (y : ∀ j < 2 ^ 10, Y[j]! = aeval (b : F) (Xp j))
  (t : (minpoly F2 n.th).natDegree = finrank F2 F) (v : n.inv)
include Z in
theorem wide_eq (j : Fin T.nw) (a : Fin 64) : Lg wt (4 * T.be + 1) (4 * T.be) n.r2 * T.wd 0 j a + n.xi * (T.wd 1 j a +
    ∑ i : Fin 3, ∑ e : Fin 5, co (n.r0, n.r1, n.r2) i ^ (e.1 + 1) * T.wd (2 + 5 * i + e) j a) = (wideIx (j + 8) a).elim 0 (d.wd[·]!) := by
  unfold wd
  cases h : wideIx (j + 8) a with
  | none => simp
  | some i =>
    have l := (wide_lt h).1
    have u : i / 128 < 17 := by omega
    simp only [Option.elim_some]
    rw [Z.wd, tab_get _ l, tab_get _ u, lag_get' _ (Nat.lt_succ_self _), pow_eq, ze, Lg]
    generalize i / 128 = w at u
    generalize ZE[i % 128]! = z
    interval_cases w <;> simp [Fin.sum_univ_succ, co, mul_assoc]
include y
theorem cB_eq (j : Fin 64) : (cB Y)[j.1]! = ((lay.β j).eval b : B16) := by
  rw [β_eval, cB, tab_get _ j.2, sum_eq]
  exact congrArg _ (sum_congr rfl fun i m => by rw [y _ (by have := mem_range.1 m; omega)])
include Z
theorem cQ_eq (j) (h : j < 2 ^ 10) : (cQ d Y)[j]! = hiL (grad (fun j : Fin 640 => Xr B16 (384 + j)) (n.S[·.1]!)) 1024 b (Xr F j) ∧ (cQ d Y)[0]! = 0 := by
  have e : grad (fun j : Fin 640 => Xr B16 (384 + j)) (n.S[·.1]!) = nvP (2 ^ 10) fun j => if 0 + j < 384 then 0 else n.S[0 + j - 384]! := by
    rw [grad_eq 640 384 (n.S[·]!), nvP, show 2 ^ 10 = 384 + 640 from rfl, sum_range_add, sum_eq_zero (s := range 384) fun j m => by
      rw [zero_add, if_pos (mem_range.1 m), C_0, zero_mul], zero_add]
    exact sum_congr rfl fun j _ => by rw [if_neg (by omega), smul_eq_C_mul, zero_add, Nat.add_sub_cancel_left]
  have g := toNov_get 10 le_rfl _ _ fun m l => (quo_get (nv_deg _ _) rfl (toMon_get (fun j => if j < 384 then 0 else n.S[j - 384]!) 10 le_rfl 0) b _ le_rfl).2 m (by omega)
  rw [cQ, y _ (by decide), show Xp 1 = X from Xp_two_pow 0, aeval_X, e, Z.sh]
  refine ⟨g j h, (g 0 (by decide)).trans ((congrArg (eval _) ((divByMonic_eq_zero_iff (monic_X_pow _)).2 ?_)).trans eval_zero)⟩
  rw [degree_X_pow, Xr, show Xp 0 = 1 from rfl, Polynomial.map_one, one_mul]; exact nv_deg _ _
include t v
theorem cL_eq (z) : appLin (cLm d Y) z = ((lay.lift (rep F2 n.th z)).eval b : B16) := by
  rw [cLm, lin_tab (linL (tab 128 fun i => Y[4 * i]!) ∘ₗ linL d.IT) fun i l => by
      rw [LinearMap.comp_apply, linL_apply, linL_apply, linMap_xb _ l, appLin_eq], LinearMap.comp_apply, linL_apply, linL_apply, lift_eval,
    ← congrArg (rep F2 n.th) (Cn.inv_ok v z), rep_eq t (nv_deg _ _), Z.IT]
  exact (aeval_nv _ _ fun i l => by rw [tab_get _ l, y _ (by omega), Xp4]).symm
theorem cM_eq : cM d Y = ((lay.m n.th).eval b : B16) := by
  have e := Cn.inv_ok v (aeval n.th (Xp 128))
  rw [cM, cL_eq Z y t v, Layout.m, min_eq t (nv_deg _ _) e, Z.x128, sb_eq, ← Xp_two_pow, show 2 ^ 7 = 128 from rfl,
    ← congrArg (rep F2 n.th) e, rep_eq t (nv_deg _ _), lift_eval, lift_eval, add_comp, map_add, ← Xp4, y _ (by decide)]
theorem cR_eq (a : T.inI → B16) (ha : ∀ z, (a z : F) = n.aa[z.1.1 - 56]!) (j : Fin T.nw) : cR' d Y T n (8 + j) = ((lay.R' T.inI (iM k)
    ((inner x po k).γ (n.r0, n.r1, n.r2) + n.xi • (inner x po k).γ0 (n.r0, n.r1, n.r2)) n.th a j).eval b : B16) := by
  have g : ∀ c, ((inner x po k).γ (n.r0, n.r1, n.r2) + n.xi • (inner x po k).γ0 (n.r0, n.r1, n.r2)) j c =
      (T.cel j c).elim 0 ((grid x po k).L3 · (n.r0, n.r1, n.r2)) + (wideIx (j + 8) c).elim 0 (d.wd[·]!) := fun c =>
    (add_assoc _ _ _).trans (congrArg _ (wide_eq Z j c))
  obtain ⟨L, z⟩ : ∃ L : F →ₗ[F2] F, ∀ a, appLin (cLm d Y) a = L a := ⟨_, fun a => (appLin_eq _ _).trans (linL_apply _ _).symm⟩
  have m : j ∈ T.inI ↔ 56 ≤ j.1 ∧ j.1 < 56 + T.nO := mem_filter_univ _
  have im : j = iM k ↔ j.1 = 0 := Fin.ext_iff
  simp only [Layout.R', eval_add, eval_mul, eval_C, eval_finset_sum, IntermediateField.coe_add, IntermediateField.coe_mul, AddSubmonoidClass.coe_finset_sum,
    ← cL_eq Z y t v, ← cM_eq Z y t v, ← cB_eq y, g, cR', cel, z]
  by_cases l : j.1 < 56
  · rw [if_pos (by omega), dif_neg (mt m.1 (by omega)), sum_eq, ← Fin.sum_univ_eq_sum_range, Nat.add_comm 8]
    refine congrArg₂ _ (sum_congr rfl fun c _ => ?_) ?_
    · rw [if_neg (by omega), Option.elim_none, zero_add]
      cases wideIx (j + 8) c <;> simp
    · by_cases e : j.1 = 0 <;> simp [im, e]
  · have w : ∀ c, wideIx (j + 8) c = none := fun c => Option.eq_none_iff_forall_ne_some.2 fun i h => by have := wide_lt h; omega
    rw [if_neg (by omega), if_neg (mt im.1 (by omega)), show 8 + j.1 - 64 = j - 56 by omega]
    refine congrArg₂ _ ?_ ?_
    · simp only [w, Option.elim_none, add_zero, show 56 ≤ j.1 by omega, true_and]
      split_ifs with s
      · have gl := k.g (j - 56)
        rw [lin_tab (∑ c : Fin 64, LinearMap.mulLeft F2 (cB Y)[c.1]! ∘ₗ L ∘ₗ LinearMap.mulLeft F2 (Lg wt 64 c n.r0)) fun i li => ?_, LinearMap.sum_apply,
          Z.cs, get_map _ s, lag_get' _ (by omega), lag_get' _ (by omega)]
        · exact sum_congr rfl fun c _ => rfl
        · rw [LinearMap.sum_apply, sum_eq, ← Fin.sum_univ_eq_sum_range, Z.ga, tab_get _ li]
          exact sum_congr rfl fun c _ => by rw [tab_get _ c.2, XB_get li, lag_get' _ c.2, mul_comm (F.xb i)]; rfl
      · simp
    · by_cases s : j ∈ T.inI
      · rw [dif_pos s, if_pos (by have := m.1 s; omega), ha]; simp
      · rw [dif_neg s, if_neg (by have := mt m.2 s; omega)]; simp
attribute [local irreducible] Tables.colW cR' cM cQ Cn.Mx in
theorem col_ok {o : Coin1 F Unit 640} (o1 : Mod o.1 = Xr F 640 + grad (fun j : Fin 640 => Xr B16 j) (n.M[·.1]!)) (o2 : o.2 = fun j _ => n.a[j.1]!)
    (a : T.inI → B16) (ha : ∀ z, (a z : F) = n.aa[z.1.1 - 56]!) (ne : n.Mx Y ≠ 0) {η z u}
    (h : tau (∑ i : Fin T.nw, ((u i : B16) : F) * (T.colW n d Y).W[8 + i.1]! + ((eval b z : B16) + (T.colW n d Y).mb * leval (b : F) η)) = 0) :
    ClaimLayer.ST (first k) lay (inner x po k) tau T.inI (iM k) (X ^ 1024) (fun j => Xr B16 (384 + j)) o η (n.r0, n.r1, n.r2)
      ((⟨n.th, t⟩, n.xi, (n.S[·.1]!)), a) z b u := by
  have Q := fun j h => (cQ_eq Z y j h).1
  have E : ∀ j < 2 ^ 10, Y[j]! = leval (b : F) (Xr F j) := fun j h => (y j h).trans (eval_map_algebraMap _ _).symm
  have mx : ∀ (φ : F[X] →ₗ[F] F) (q : V), (∀ j < 2 ^ 10, q[j]! = φ (Xr F j)) → n.Mx q = φ (Mod o.1) := fun φ q e => by
    rw [o1, map_add, form_grad φ e (n.M[·]!), Cn.Mx, dot_eq, e _ (by decide)]
  refine spec_of (mx _ _ E ▸ ne) (by rw [colW_mb, mx _ _ Q, mx _ _ E, cM_eq Z y t v, ← div_eq_mul_inv]) (fun j => ?_) h
  have nw := k.n
  have l : 8 + j.1 < 64 * T.NB := by have := j.2; unfold Tables.nw at this; omega
  rw [colW_W, tab_get _ l, cR_eq k x po Z y t v a ha, tab_get _ (by omega), if_neg (by omega), ← cM_eq Z y t v]
  refine congrArg _ (congrArg₂ _ ?_ ((kaB_apply _).trans (by rw [Nat.add_mod_left]; rfl)).symm)
  by_cases s : j.1 < 8
  · have e : (first k).psi o none = Xr F 0 := (Polynomial.map_one _).symm
    rw [if_pos (by omega), show ((first k).num j).1 = none from if_pos s, e, ← Q 0 (by decide), (cQ_eq Z y 0 (by decide)).2, ← E 0 (by decide), y 0 (by decide),
      show Xp 0 = 1 from rfl, map_one, mul_one, mul_zero, add_zero]
  · have ps : (first k).psi o ((first k).num j).1 = grad (fun j : Fin 640 => Xr B16 j) fun i => n.a[i.1]! ^ (j / 8 + 1 + 1 : ℕ) := by
      rw [show ((first k).num j).1 = some _ from if_neg s]
      simp only [First.psi, Option.elim_some, o2, first, monv, Finsupp.prod_single_index, pow_zero]
    rw [if_neg (by omega), ps, dot_eq, form_grad _ E (n.a[·]! ^ (j / 8 + 1 + 1 : ℕ)), form_grad _ Q (n.a[·]! ^ (j / 8 + 1 + 1 : ℕ)), mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun i m => ?_
    rw [tab_get _ (mem_range.1 m), Z.pw, (pows_get _ _).2 _ (by omega) _ (mem_range.1 m), Nat.add_div_left _ (by decide)]
    ring
omit Z y t v
attribute [local irreducible] Tables.colW Tables.cx Tables.cn
theorem keepOk : KeepOk k T.keep := by
  rintro x po co m1 m6 p u o ⟨⟨⟨θ, t⟩, ξ, S⟩, a⟩ - - ⟨o1, o2⟩ ⟨e1, e2, s, ha⟩ h
  simp only [keep, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨v, ne⟩, h⟩ := h
  obtain rfl : θ = (T.cn co).th := e1.trans (T.cn_th co).symm
  obtain rfl : ξ = (T.cn co).xi := e2.trans (T.cn_xi co).symm
  obtain rfl : S = fun j => (T.cn co).S[j.1]! := funext fun j => (s j).trans (T.cn_S co j.2).symm
  have y : ∀ n, ∀ j < 2 ^ n, (Xt (wt p) 1 n)[j]! = aeval (wtB p : F) (Xp j) := fun n j h => (Xt_get _ _ h).trans (one_mul _)
  have nw := k.n
  have ns : T.ns ≤ T.nw := by unfold ns Tables.nw; omega
  rw [← cn_R]
  refine col_ok k x po (T.cx_is _) (y 10) t v (o1.trans (congrArg _ (congrArg _ (funext fun j => (T.cn_M co j.2).symm))))
    (o2.trans (funext fun j => funext fun _ => (T.cn_a co j.2).symm)) a
    (fun z => (congrArg _ (ha z)).trans (T.cn_aa co (by have := (mem_filter.1 z.2).2; omega)).symm) ne ((congrArg _ ?_).trans (tau_low h))
  generalize T.colW _ _ _ = w
  rw [dotAt_eq, dot_eq, dot_eq]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg _ ?_))
  · rw [sum_congr rfl (s₁ := range T.ns) (g := fun j => (if j < T.ns then sym u (32 + 2 * j) else 0) * w.W[8 + j]!) fun j m => by
        rw [zero_add, syms_get _ _ (mem_range.1 m), if_pos (mem_range.1 m)],
      sum_subset (range_mono ns) fun j _ m => by rw [if_neg (mt mem_range.2 m), zero_mul], ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => congrArg (· * _) (by unfold colB; split <;> rfl)
  · rw [mz, nvP, eval_finset_sum, AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun j m => by
      rw [eval_mul, eval_C, IntermediateField.coe_mul, Xr_eval, syms_get _ _ (mem_range.1 m), y _ _ (by have := mem_range.1 m; omega)]; rfl
  · rw [nvP, map_sum]
    exact sum_congr rfl fun j m => by
      rw [leval_apply, eval_mul, eval_C, kws_get _ (mem_range.1 m), ckw_dr m1 2, y _ _ (by have := mem_range.1 m; omega), Xr, eval_map_algebraMap]; rfl
end Tables
end ByteValidator
#print axioms ByteValidator.Tables.keepOk
