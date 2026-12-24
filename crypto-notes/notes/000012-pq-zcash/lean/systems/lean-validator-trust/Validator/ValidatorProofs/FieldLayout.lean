import Validator.ValidatorProofs.Arith
import Validator.ValidatorProofs.Alg
import Validator.ValidatorProofs.Coin
import LayoutProtocol.HonestLayout
/-! The objects of the layout protocol on the validator's fields, and what is read of coins and messages. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
/-- X_i over R; Σ a_i X_i. -/
noncomputable abbrev Xr (R : Type) [Field R] [Algebra F2 R] (i : ℕ) : R[X] := (Xp i).map (algebraMap F2 R)
noncomputable def nvP {R : Type} [Field R] [Algebra F2 R] (n : ℕ) (a : ℕ → R) : R[X] := ∑ i ∈ range n, C (a i) * Xr R i
theorem s2_map : ((sP 2).map (algebraMap F2 B16)).Monic ∧ ((sP 2).map (algebraMap F2 B16)).natDegree = 4 :=
  ⟨(sP_monic 2).1.map _, ((sP_monic 2).1.natDegree_map _).trans (sP_monic 2).2⟩
noncomputable def rd16 : B16[X] →ₗ[F2] F2[X] := (LayerProofs.rd_exists (ze16.coord 0) s2_map.1 (by rw [s2_map.2]; decide)).choose
theorem rd16_spec : (∀ f, rd16 ((sP 2).map (algebraMap F2 B16) * f) = X * rd16 f) ∧ ∀ f : B16[X], f.degree < (4 : ℕ) → rd16 f = C (ze16.repr (f.coeff 3) 0) := by
  have := (LayerProofs.rd_exists (ze16.coord 0) s2_map.1 (by rw [s2_map.2]; decide)).choose_spec
  exact ⟨this.1, fun f h => (this.2 f (s2_map.2.symm ▸ h)).trans (by rw [s2_map.2]; rfl)⟩
theorem rd16_comp (g : B16[X]) (h : F2[X]) : rd16 (g * (h.comp (sP 2)).map (algebraMap F2 B16)) = h * rd16 g := by
  induction h using Polynomial.induction_on with
  | C a => rw [C_comp, map_C, mul_comm, ← smul_eq_C_mul, ← smul_eq_C_mul, algebraMap_smul, map_smul]
  | add p q a b => rw [add_comp, Polynomial.map_add, mul_add, map_add, a, b, add_mul]
  | monomial n a i => rw [pow_succ, ← mul_assoc, mul_comp, X_comp, Polynomial.map_mul, ← mul_assoc, mul_comm _ (Polynomial.map _ (sP 2)), rd16_spec.1, i]; ring
/-- The duals of X_0 .. X_3. -/
noncomputable def btP (p : ℕ) : B16[X] := ∑ j ∈ range 4, if BT[p]!.testBit j then Xr B16 j else 0
theorem xr4 : Xr B16 0 = 1 ∧ Xr B16 1 = X ∧ Xr B16 2 = X ^ 2 + X ∧ Xr B16 3 = X * (X ^ 2 + X) := by
  simp [Xr, Xp, sP, prod_range_succ, Nat.testBit_eq_decide_div_mod_eq]
theorem rd16_pow (c : B16) {k} (h : k < 7) : rd16 (C c * X ^ k) = if k = 3 ∨ k = 6 then C (ze16.repr c 0) else 0 := by
  have lo : ∀ k < 4, rd16 (C c * X ^ k) = if k = 3 then C (ze16.repr c 0) else 0 := fun k h => by
    rw [rd16_spec.2 _ ((degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 h)), coeff_C_mul_X_pow]
    by_cases e : k = 3 <;> simp [e, eq_comm]
  by_cases l : k < 4
  · rw [lo k l]; exact if_congr (by omega) rfl rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
    have : C c * X ^ (k + 4) = (sP 2).map (algebraMap F2 B16) * (C c * X ^ k) + C c * X ^ (k + 1) := by
      simp only [sP, Polynomial.map_add, Polynomial.map_pow, map_X]
      linear_combination (-(C c * X ^ k * (X ^ 3 + X ^ 2 + X))) * CharTwo.two_eq_zero (R := B16[X])
    rw [this, map_add, rd16_spec.1, lo k (by omega), lo _ (by omega), if_neg (by omega), mul_zero, zero_add]
    exact if_congr (by omega) rfl rfl
theorem bt_eq : btP 0 = X ^ 3 + 1 ∧ btP 1 = X ^ 2 + X + 1 ∧ btP 2 = X + 1 ∧ btP 3 = 1 := by
  have t := CharTwo.two_eq_zero (R := B16[X])
  simp only [btP, sum_range_succ, sum_range_zero, xr4, show BT[0]! = 15 from rfl, show BT[1]! = 5 from rfl, show BT[2]! = 3 from rfl, show BT[3]! = 1 from rfl]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  norm_num
  exact ⟨by linear_combination (X ^ 2 + X) * t, by ring, by ring⟩
theorem rd16_bt (c : B16) {p q} (hp : p < 4) (hq : q < 4) : rd16 (C c * (btP p * Xr B16 q)) = if p = q then C (ze16.repr c 0) else 0 := by
  have a0 := rd16_pow c (k := 0) (by decide); have a1 := rd16_pow c (k := 1) (by decide); have a2 := rd16_pow c (k := 2) (by decide)
  have a3 := rd16_pow c (k := 3) (by decide); have a4 := rd16_pow c (k := 4) (by decide); have a5 := rd16_pow c (k := 5) (by decide)
  have a6 := rd16_pow c (k := 6) (by decide)
  have t : ∀ x : B16[X], x * 2 = 0 := fun x => by rw [CharTwo.two_eq_zero (R := B16[X]), mul_zero]
  simp only [pow_zero, mul_one, pow_one] at a0 a1
  interval_cases p <;> interval_cases q <;> simp only [bt_eq, xr4] <;> ring_nf <;>
    simp [t, a0, a1, a2, a3, a4, a5, a6, CharTwo.add_self_eq_zero]
def duB (a : ℕ) : B16 := ⟨DUa[a % 16]!, dua_mem _ (Nat.mod_lt _ (by decide))⟩
theorem du_repr (a : Fin 16) (c : B16) : ze16.repr (duB a * c) 0 = ze16.repr c a :=
  LinearMap.congr_fun (ze16.ext (f₁ := ze16.coord 0 ∘ₗ LinearMap.mulLeft F2 (duB a)) (f₂ := ze16.coord a) fun b => by
    refine (ze16_phiInv _ 0).trans ((congrArg b2 ((congrArg (fun x => (phiInv (DUa[a.1 % 16]! * x)).bit 0) (ze16_apply b)).trans
      (dua_dual (Nat.mod_lt _ (by decide)) b.2))).trans ?_)
    rw [Nat.mod_eq_of_lt a.2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases e : b = a <;> simp [e, b2, Fin.val_inj, eq_comm (a := a)]) c
theorem sum4 {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n, ∑ i ∈ range (4 * n), f i = ∑ i ∈ range n, ∑ q ∈ range 4, f (4 * i + q)
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum4 f n, sum_range_succ _ n]
theorem rd16_nv (d : B16) {p} (hp : p < 4) (n) (z : ℕ → B16) : rd16 (C d * btP p * nvP (4 * n) z) = nvP n fun i => ze16.repr (d * z (4 * i + p)) 0 := by
  rw [nvP, nvP, sum4, mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, map_sum, sum_congr rfl (g := fun q => if p = q then C (ze16.repr (d * z (4 * i + q)) 0) * Xr F2 i else 0) fun q m => ?_, sum_ite_eq, if_pos (mem_range.2 hp)]
  rw [Xr, show 4 * i + q = 2 ^ 2 * i + q from rfl, Xp_split i (mem_range.1 m), Polynomial.map_mul, ← mul_assoc, ← mul_assoc, rd16_comp,
    mul_right_comm (C d), ← C_mul, mul_assoc (C _), rd16_bt _ hp (mem_range.1 m)]
  split_ifs <;> simp [Xr, mul_comm]
noncomputable def lay : Layout F2 B16 (Fin 64) 4 1624 where
  σ := sP 2
  monic := (sP_monic 2).1
  deg := (sP_monic 2).2
  rd := rd16
  rd_σ := rd16_spec.1
  β j := C (duB j) * btP (j / 16)
  β_deg j := mem_degreeLT.1 (smul_eq_C_mul (duB j) ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i m => by
    split; exacts [mem_degreeLT.2 ((Xp_deg _ _).trans_lt (Nat.cast_lt.2 (mem_range.1 m))), Submodule.zero_mem _]))
  cmp_deg j f n h := by
    rw [show f = nvP (4 * n) (cf B16 · f) from nov_expand h, rd16_nv _ (p := j / 16) (by omega)]; exact nov_deg _ _
  pr := modByMonicHom (X ^ 1624)
  pr_deg g := (degree_modByMonic_lt g (monic_X_pow _)).trans_eq (degree_X_pow _)
  pr_fix g h := (modByMonic_eq_self_iff (monic_X_pow _)).2 (h.trans_eq (degree_X_pow _).symm)
theorem rd_nov (θ : F) (n) (z : ℕ → ℕ) : aeval θ (lay.rd (nvP (4 * n) fun i => syB (z i))) = ∑ i ∈ range n, F.ofBool ((z (4 * i + 3)).testBit 0) * aeval θ (Xp i) := by
  have := rd16_nv 1 (p := 3) (by decide) n fun i => syB (z i)
  rw [bt_eq.2.2.2, C_1, one_mul, one_mul] at this
  rw [show lay.rd = rd16 from rfl, this, nvP, map_sum]
  exact sum_congr rfl fun i _ => by simp [Xr, ze16_repr, ofBool_eq]
theorem Xr_eval (i) (x : B16) : ((Xr B16 i).eval x : B16) = aeval (x : F) (Xp i) := by
  rw [Xr, eval_map_algebraMap]; exact (aeval_algebraMap_apply F x _).symm
theorem β_eval (j : Fin 64) (x : B16) : ((lay.β j).eval x : B16) = DUa[j.1 % 16]! * ∑ i ∈ range 4, if BT[j.1 / 16]!.testBit i then aeval (x : F) (Xp i) else 0 := by
  rw [show lay.β j = C (duB j) * btP (j / 16) from rfl, eval_mul, eval_C, btP, eval_finset_sum, IntermediateField.coe_mul, AddSubmonoidClass.coe_finset_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by split <;> simp [Xr_eval])
noncomputable def tau : F →ₗ[B16] B16 := kaB.coord 0
def ptB : Fin 64 × Fin 1024 ↪ B16 := ⟨fun z => wtB (1024 * z.1 + z.2), fun a b e => by
  have := wt_inj (by omega) (by omega) (congrArg Subtype.val e)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
def poOf (c1 rt : Str) : ℕ := val (sl c1 64 1696 ++ sl rt 0 112)
noncomputable def mz (m : Str) : B16[X] := nvP (4 * 1752) fun i => syB (val (sl m (32 + 2 * i) 2))
namespace Tables
variable (T : Tables) (co : Str)
def colB (u : Str) (j : Fin T.nw) : B16 := if j.1 < T.ns then syB (val (sl u (32 + 2 * j) 2)) else 0
def inI : Finset (Fin T.nw) := {j | 56 ≤ j.1 ∧ j.1 < 56 + T.nO}
def cL (j : Fin T.nv) : F := ckw co (1280 + j)
def cR : F × F × F := (ckw co (1280 + T.nv), ckw co (1281 + T.nv), ckw co (1282 + T.nv))
def cXi : F := ckw co (1283 + T.nv)
def cTh : F := ckw co (1284 + T.nv)
/-- o and c are the first and the sixth coin of co. -/
def Is1 (co : Str) (o : Coin1 F Unit 640) : Prop := Mod o.1 = Xr F 640 + grad (fun j : Fin 640 => Xr B16 j) (ckw co ·) ∧ o.2 = fun j _ => ckw co (640 + j.1)
def Is6 (c : Coin6 F2 B16 F T.inI 640) : Prop := c.1.1.1 = T.cTh co ∧ c.1.2.1 = T.cXi co ∧ (∀ j, c.1.2.2 j = ckw (co.drop (20560 + 16 * T.nv + 2 * T.nO)) j) ∧
  ∀ x, c.2 x = syB (val (sl co (20560 + 16 * T.nv + 2 * (x.1.1 - 56)) 2))
variable {T} (k : T.Ok)
include k in
theorem nw_ok : 56 + T.g.size ≤ T.nw ∧ T.nw ≤ 2040 := by have := k.n; unfold nw; omega
noncomputable def first : First B16 F (Fin T.nw) (Fin 8) (Fin 256) Unit 640 256 where
  num := ⟨fun j => (if j.1 < 8 then none else some ⟨j / 8 + 1, by have := nw_ok k; omega⟩, ⟨j % 8, by omega⟩), fun a b e => by
    have x := congrArg Fin.val (Prod.mk.inj e).2
    have y := (Prod.mk.inj e).1
    refine Fin.ext ?_
    split_ifs at y
    · simp only at x; omega
    · have := congrArg Fin.val (Option.some.inj y); simp only at x this; omega⟩
  κ := kaB
  mon a := Finsupp.single () (a + 1)
  monos := ⟨fun a a' e => Fin.ext (by simpa using Finsupp.single_injective () e), by simp, fun a => by rw [Finsupp.sum_single_index rfl]; omega⟩
  Xb j := Xr B16 j
  Xb_deg j := Xp_deg _ _
def iM : Fin T.nw := ⟨0, by have := nw_ok k; omega⟩
/-- The wallet proof's checks, the field chk of LeafI; ms[i] is the string of round i + 1 (from 0). WordChecks derives them from Alg. -/
def Chk (x : Stmt) (co c1 rt : Str) (ms : List Str) : Prop := 1760 ≤ c1.length ∧ Checks lay (inner x (poOf c1 rt) k) (T.cL co) (nvP 316 (kw ms[1]!))
  (nvP 156 (kw ms[2]!)) (nvP T.NP3 (kw ms[3]!)) (T.cR co) (nvP 1624 (kw ms[4]!)) (nvP T.DL fun j => kw ms[4]! (1624 + j)) (T.cTh co) (T.cXi co) (mz ms[5]!)
/-- leaf: keep → ST. -/
def KeepOk (keep : Str → Str → Str → ℕ → Str → Bool) : Prop := ∀ x po co m1 m6 p u o c, co.length = T.n6 → p < 2 ^ 16 → Is1 co o → T.Is6 co c →
  keep co m1 m6 p u → ClaimLayer.ST (first k) lay (inner x po k) tau T.inI (iM k) (X ^ 1024) (fun j => Xr B16 (384 + j)) o (nvP 640 (kw m1)) (T.cR co) c (mz m6)
    (wtB p) (T.colB u)
end Tables
end ByteValidator
