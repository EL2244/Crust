import Validator.ValidatorProofs.Base
import Validator.ValidatorParts.Const
/-! The constants, checked by the kernel: bases, subfields, points, duals. -/
open Finset Polynomial Module
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator
/-! ## Numbers for the kernel -/
def gN (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0 % 2 ^ 128
theorem arr_get (l : List ℕ) (i : ℕ) : ((l.map F.ofNat).toArray[i]!).toNat = gN l i := by
  by_cases h : i < l.length <;> simp [gN, h, F.toNat_ofNat, List.getD_eq_getElem?_getD]; rfl
def spanN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: l, q => q % 2 * (x % 2 ^ 128) ^^^ spanN l (q / 2)
theorem toNat_span (l : List ℕ) : ∀ q, (span (l.map F.ofNat).toArray l.length q).toNat = spanN l q := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro q
    rw [spanN, ← ih, span, span, sum_eq, sum_eq, List.length_cons, sum_range_succ', add_comm, F.toNat_add]
    congr 1
    · have := F.ite_bit q 0 (x % 2 ^ 128)
      rw [Nat.shiftRight_zero] at this
      rw [this]; split; exacts [F.toNat_ofNat x, rfl]
    · simp [Nat.testBit_succ]
theorem linMap_span (im a) : linMap im a = span im 128 a.toNat := by simp only [linMap, linN, span, F.bit_toNat]
theorem toNat_lin {l : List ℕ} (h : l.length = 128) (a) : (linMap (l.map F.ofNat).toArray a).toNat = spanN l a.toNat := by
  rw [linMap_span, ← h, toNat_span]
theorem toNat_frob (a : F) (n) : (a ^ 2 ^ n).toNat = F.frobN a.toNat n := F.toNat_pow2 a n
theorem toNat_xb {i} (h : i < 128) : (F.xb i).toNat = 2 ^ i := (F.toNat_ofNat _).trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two h))
theorem of_all {n} {p : ℕ → Bool} (h : (List.range n).all p = true) {i} (l : i < n) : p i = true := List.all_eq_true.mp h i (List.mem_range.mpr l)
/-- Images with a checked inverse. -/
noncomputable def linE (im iv : V) (h : ∀ i < 128, linMap iv im[i]! = F.xb i) : F ≃ₗ[F2] F :=
  have e : linL iv ∘ₗ linL im = .id := xB.ext fun i => by
    rw [LinearMap.comp_apply, xB_apply, linL_apply, linL_apply, linMap_xb _ i.2, h _ i.2, LinearMap.id_apply]
  .ofLinear (linL im) (linL iv) ((mul_eq_one_comm (a := linL iv) (b := linL im)).mp e) e
theorem inv_chk {l m : List ℕ} (hm : m.length = 128) (h : ((List.range 128).all fun i => spanN m (gN l i) == 2 ^ i) = true) :
    ∀ i < 128, linMap (m.map F.ofNat).toArray (l.map F.ofNat).toArray[i]! = F.xb i := fun i k =>
  F.toNat_inj (by rw [toNat_lin hm, arr_get, toNat_xb k]; exact beq_iff_eq.mp (of_all h k))
noncomputable def iotaE : F ≃ₗ[F2] F := linE IO OI (inv_chk rfl (by decide +kernel))
noncomputable def phiE : F ≃ₗ[F2] F := linE ZE ZI (inv_chk rfl (by decide +kernel))
theorem iotaE_apply (a) : iotaE a = iota a := linL_apply _ _
theorem phiE_apply (a) : phiE a = phi a := linL_apply _ _
theorem phiE_symm (a) : phiE.symm a = phiInv a := linL_apply _ _
theorem iota_bij : Function.Bijective iota := funext iotaE_apply ▸ iotaE.bijective
theorem phi_bij : Function.Bijective phi := funext phiE_apply ▸ phiE.bijective
/-- The tower basis ZE. -/
noncomputable def zeB : Basis (Fin 128) F2 F := xB.map phiE
theorem zeB_apply (i) : zeB i = ZE[i.1]! := by rw [zeB, Basis.map_apply, xB_apply, phiE_apply, phi, linMap_xb _ i.2]
theorem zeB_repr (a i) : zeB.repr (phi a) i = b2 (a.bit i) := by simp [zeB, ← phiE_apply, xB_repr]
theorem ze_li : LinearIndependent F2 fun i : Fin 128 => ZE[i.1]! := funext zeB_apply ▸ zeB.linearIndependent
theorem ze_zero : ZE[0]! = 1 := F.toNat_inj ((arr_get _ _).trans (by decide +kernel))
theorem ze_mul8 {j u} (hj : j < 16) (hu : u < 8) : ZE[8 * j]! * ZE[u]! = ZE[8 * j + u]! := F.toNat_inj (by
  simp only [F.toNat_mul, ZE, arr_get]
  exact beq_iff_eq.mp (of_all (of_all (p := fun j => (List.range 8).all fun u => F.mulN (gN ZEN (8 * j)) (gN ZEN u) == gN ZEN (8 * j + u))
    (by decide +kernel) hj) hu))
theorem ze_mul16 {j u} (hj : j < 8) (hu : u < 16) : ZE[16 * j]! * ZE[u]! = ZE[16 * j + u]! := F.toNat_inj (by
  simp only [F.toNat_mul, ZE, arr_get]
  exact beq_iff_eq.mp (of_all (of_all (p := fun j => (List.range 16).all fun u => F.mulN (gN ZEN (16 * j)) (gN ZEN u) == gN ZEN (16 * j + u))
    (by decide +kernel) hj) hu))
/-! ## Subfields -/
/-- GF(2^n) in F. -/
def Sub (n : ℕ) : IntermediateField F2 F where
  carrier := {x | x ^ 2 ^ n = x}
  mul_mem' {a b} (x : _ = _) (y : _ = _) := show _ = _ by rw [mul_pow, x, y]
  add_mem' {a b} (x : _ = _) (y : _ = _) := show _ = _ by rw [add_pow_char_pow, x, y]
  algebraMap_mem' r := show _ = _ by rw [← map_pow, ZMod.pow_card_pow]
  inv_mem' a (x : _ = _) := show _ = _ by rw [inv_pow, x]
theorem mem_Sub {n x} : x ∈ Sub n ↔ x ^ 2 ^ n = x := .rfl
noncomputable instance (n) : Fintype (Sub n) := .ofFinite _
instance (n) : CharP (Sub n) 2 := (algebraMap (Sub n) F).charP (algebraMap (Sub n) F).injective 2
abbrev B16 : Type := Sub 16
abbrev B32 : Type := Sub 32
theorem card_Sub_le {n} (h : 0 < n) : Fintype.card (Sub n) ≤ 2 ^ n := by
  classical
  have l : 1 < 2 ^ n := Nat.one_lt_two_pow h.ne'
  rw [← FiniteField.X_pow_card_sub_X_natDegree_eq F l, ← card_univ, ← card_map (.subtype _)]
  refine card_le_degree_of_subset_roots fun x m => ?_
  obtain ⟨x, -, rfl⟩ := mem_map.mp m
  simpa [FiniteField.X_pow_card_sub_X_ne_zero F l, sub_eq_zero] using mem_Sub.mp x.2
theorem rank_Sub {n} (h : 0 < n) {v : Fin n → Sub n} (li : LinearIndependent F2 v) : finrank F2 (Sub n) = n := by
  have a := li.fintype_card_le_finrank
  have b := card_Sub_le h
  rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, Nat.pow_le_pow_iff_right one_lt_two] at b
  rw [Fintype.card_fin] at a; omega
theorem span_mem {n a m} (h : ∀ i < m, a[i]! ∈ Sub n) (q) : span a m q ∈ Sub n := by
  rw [span, sum_eq]; exact sum_mem fun i k => by split; exacts [h i (mem_range.mp k), zero_mem _]
theorem mem_chk {l : List ℕ} {n m} (h : ((List.range m).all fun i => F.frobN (gN l i) n == gN l i) = true) :
    ∀ i < m, (l.map F.ofNat).toArray[i]! ∈ Sub n := fun i k => F.toNat_inj (by rw [toNat_frob, arr_get]; exact beq_iff_eq.mp (of_all h k))
/-- A basis of GF(2^n) from n independent members. -/
noncomputable def subB {n} (h : 0 < n) (a : V) (m : ∀ i < n, a[i]! ∈ Sub n) (li : LinearIndependent F2 fun i : Fin n => a[i.1]!) :
    Basis (Fin n) F2 (Sub n) :=
  have li' : LinearIndependent F2 fun i : Fin n => (⟨_, m i i.2⟩ : Sub n) := .of_comp (Sub n).val.toLinearMap li
  haveI : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
  basisOfLinearIndependentOfCardEqFinrank li' (by rw [rank_Sub h li', Fintype.card_fin])
theorem subB_apply {n h a m li} (i : Fin n) : (subB h a m li i : F) = a[i.1]! := by simp [subB]
theorem subB_repr {n h a m li} (q) (i : Fin n) : (subB h a m li).repr ⟨_, span_mem m q⟩ i = b2 (q.testBit i) := by
  rw [show (⟨_, span_mem m q⟩ : Sub n) = ∑ j : Fin n, b2 (q.testBit j) • subB h a m li j from Subtype.ext (by
    simp [span_eq, sum_range, subB_apply]), Basis.repr_sum_self]
theorem ze_mem : ∀ i < 16, ZE[i]! ∈ Sub 16 := mem_chk (by decide +kernel)
theorem li_le {a : V} {m n} (h : m ≤ n) (li : LinearIndependent F2 fun i : Fin n => a[i.1]!) : LinearIndependent F2 fun i : Fin m => a[i.1]! :=
  li.comp (Fin.castLE h) (Fin.castLE_injective _)
noncomputable def ze16 : Basis (Fin 16) F2 B16 := subB (by decide) ZE ze_mem (li_le (by decide) ze_li)
theorem ze16_apply (i) : (ze16 i : F) = ZE[i.1]! := subB_apply i
def syB (n : ℕ) : B16 := ⟨sy n, span_mem ze_mem n⟩
theorem ze16_repr (n i) : ze16.repr (syB n) i = b2 (n.testBit i) := subB_repr n i
theorem card16 : Fintype.card B16 = 2 ^ 16 := by rw [Module.card_fintype ze16]; simp
theorem rank16 : finrank B16 F = 8 := by
  have := finrank_mul_finrank F2 B16 F
  rw [finrank_eq_card_basis ze16, rankF, Fintype.card_fin] at this; omega
theorem sy_inj {p q} (hp : p < 2 ^ 16) (hq : q < 2 ^ 16) : sy p = sy q → p = q :=
  span_inj (li_le (by decide) ze_li) hp hq
theorem KA_get {l} (h : l < 8) : KA[l]! = ZE[16 * l]! := tab_get _ h
/-- An element is eight symbols. -/
theorem phi_syms (a : F) : phi a = ∑ l : Fin 8, syB (a.toNat >>> (16 * l.1)) • KA[l.1]! := by
  rw [phi, linMap_span, span_eq, show 128 = 8 * 16 from rfl, sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  show _ = sy _ * _
  rw [sy, span_eq, sum_range, sum_mul, KA_get l.2]
  exact sum_congr rfl fun u _ => by rw [smul_mul_assoc, mul_comm ZE[u.1]!, ze_mul16 l.2 u.2, Nat.testBit_shiftRight, add_comm (16 * l.1)]; rfl
noncomputable def kaB : Basis (Fin 8) B16 F := basisOfTopLeSpanOfCardEqFinrank (fun l => KA[l.1]!) (fun x _ => by
  obtain ⟨a, rfl⟩ := phi_bij.2 x
  rw [phi_syms]; exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)) (by rw [rank16]; rfl)
theorem kaB_apply (l) : kaB l = KA[l.1]! := by simp [kaB]
theorem kaB_repr (a l) : kaB.repr (phi a) l = syB (a.toNat >>> (16 * l.1)) := by
  rw [phi_syms]; simp only [← kaB_apply]; rw [Basis.repr_sum_self]
theorem dua_mem : ∀ i < 16, DUa[i]! ∈ Sub 16 := mem_chk (by decide +kernel)
/-- Bit 0 of du_a ze_b is [a = b]. -/
theorem dua_dual {a b} (ha : a < 16) (hb : b < 16) : (phiInv (DUa[a]! * ZE[b]!)).bit 0 = decide (a = b) := by
  rw [← F.bit_toNat, phiInv, ZI, toNat_lin rfl, F.toNat_mul, DUa, ZE, arr_get, arr_get]
  exact beq_iff_eq.mp (of_all (of_all (p := fun a => (List.range 16).all fun b =>
    (spanN ZIN (F.mulN (gN DUaN a) (gN ZEN b))).testBit 0 == decide (a = b)) (by decide +kernel) ha) hb)
theorem ze16_phiInv (x : B16) (i : Fin 16) : ze16.repr x i = b2 ((phiInv x).bit i) := by
  have : x.1 = phi (phiInv x) := by rw [← phiE_apply, ← phiE_symm, LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (zeB_repr _ (i.castLE (by decide)))
  rw [← this]
  exact LinearMap.congr_fun (ze16.ext (f₁ := ze16.coord i) (f₂ := zeB.coord (i.castLE (by decide)) ∘ₗ (Sub 16).val.toLinearMap) fun j => by
    have : (Sub 16).val.toLinearMap (ze16 j) = zeB (j.castLE (by decide)) := (ze16_apply j).trans (zeB_apply (j.castLE (by decide))).symm
    rw [LinearMap.comp_apply, this]; simp [Finsupp.single_apply]) x
/-! ## Points -/
section
variable {a : V} {n : ℕ} (h0 : a[0]! = 1) (h : ∀ i, i + 1 < n → a[i + 1]! * a[i + 1]! + a[i + 1]! = a[i]!)
include h0 h
theorem cantor_step {q} (hq : q < 2 ^ n) : sb (span a n q) 1 = span a n (q / 2) := by
  cases n with
  | zero => exact sb_zero 1
  | succ n =>
    let s : F →+ F := .mk' (sb · 1) fun x y => sb_add x y 1
    have t : (q / 2).testBit n = false := Nat.testBit_lt_two_pow (by omega)
    rw [span, span, sum_eq, sum_eq, sum_range_succ', sum_range_succ, t, sb_add, h0]
    congr 1
    · refine (map_sum s _ _).trans (sum_congr rfl fun i m => ?_)
      rw [Nat.testBit_succ]; split; exacts [h i (by simpa using m), sb_zero 1]
    · split; exacts [by simp [sb, CharTwo.add_self_eq_zero], sb_zero 1]
theorem cantor_sb {q} (hq : q < 2 ^ n) : ∀ i, sb (span a n q) i = span a n (q >>> i)
  | 0 => rfl
  | i + 1 => by
    rw [← sb_sb, cantor_sb hq i, cantor_step h0 h ((Nat.shiftRight_le _ _).trans_lt hq), Nat.shiftRight_succ]
theorem cantor_inj {p q} (hp : p < 2 ^ n) (hq : q < 2 ^ n) (e : span a n p = span a n q) : p = q := by
  have : ∀ r, r < 2 ^ n → span a n r = 0 → r = 0 := fun r => Nat.strong_induction_on r fun r ih l z => by
    by_contra r0
    have := ih (r / 2) (by omega) (by omega) (by rw [← cantor_step h0 h l, z, sb_zero])
    obtain rfl : r = 1 := by omega
    cases n with
    | zero => omega
    | succ n => simp [span, sum_eq, sum_range_succ', h0, Nat.testBit_succ] at z
  exact Nat.xor_eq_zero_iff.mp (this _ (Nat.xor_lt_two_pow hp hq) (by rw [span_xor, e, CharTwo.add_self_eq_zero]))
end
theorem cantor_chk {l : List ℕ} {n} (h : ((List.range n).all fun i => F.mulN (gN l (i + 1)) (gN l (i + 1)) ^^^ gN l (i + 1) == gN l i) = true) (i)
    (k : i + 1 < n + 1) : let a := (l.map F.ofNat).toArray; a[i + 1]! * a[i + 1]! + a[i + 1]! = a[i]! := F.toNat_inj (by
  simp only [F.toNat_add, F.toNat_mul, arr_get]; exact beq_iff_eq.mp (of_all h (by omega : i < n)))
theorem wc0 : WC[0]! = 1 := F.toNat_inj ((arr_get _ _).trans (by decide +kernel))
theorem cb0 : CB[0]! = 1 := F.toNat_inj ((arr_get _ _).trans (by decide +kernel))
theorem wc_step : ∀ i, i + 1 < 16 → WC[i + 1]! * WC[i + 1]! + WC[i + 1]! = WC[i]! := cantor_chk (by decide +kernel)
theorem cb_step : ∀ i, i + 1 < 32 → CB[i + 1]! * CB[i + 1]! + CB[i + 1]! = CB[i]! := cantor_chk (by decide +kernel)
theorem wt_mem (q) : wt q ∈ Sub 16 := span_mem (mem_chk (by decide +kernel)) q
theorem om_mem (q) : om q ∈ Sub 32 := span_mem (mem_chk (by decide +kernel)) q
def wtB (q : ℕ) : B16 := ⟨_, wt_mem q⟩
def omB (q : ℕ) : B32 := ⟨_, om_mem q⟩
theorem wt_inj {p q} (hp : p < 2 ^ 16) (hq : q < 2 ^ 16) : wt p = wt q → p = q := cantor_inj wc0 wc_step hp hq
theorem om_inj {p q} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) : om p = om q → p = q := cantor_inj cb0 cb_step hp hq
theorem wt_sb {q} (hq : q < 2 ^ 16) (i) : sb (wt q) i = wt (q >>> i) := cantor_sb wc0 wc_step hq i
theorem om_sb {q} (hq : q < 2 ^ 32) (i) : sb (om q) i = om (q >>> i) := cantor_sb cb0 cb_step hq i
theorem wt_xor (p q) : wt (p ^^^ q) = wt p + wt q := span_xor _ _ _ _
theorem om_xor (p q) : om (p ^^^ q) = om p + om q := span_xor _ _ _ _
/-! ## Traces -/
theorem trace2 (a : F) : Algebra.trace F2 F a = b2 (a.bit 121 ^^ a.bit 127) := by
  have : Algebra.trace F2 F = xB.coord 121 + xB.coord 127 := xB.ext fun i => by
    classical
    rw [Algebra.trace_eq_matrix_trace xB, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, xB_repr, xB_apply, LinearMap.add_apply, Basis.coord_apply]
    have x : ∀ n, (F.xb 1 ^ n).toNat = Nat.rec (motive := fun _ => ℕ) 1 (fun _ r => F.xN r) n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', show F.xb 1 * F.xb 1 ^ n = (F.xb 1 ^ n).mulX from F.ev_inj (by
          rw [F.ev_mulX F.root_eq, F.ev_mul F.root_eq, F.ev_xb _ (by decide), pow_one]), F.toNat_mulX, ih]
    have y : ∀ n < 256, (F.xb 1 ^ n).toNat = (List.iterate F.xN 1 256).getD n 0 := fun n l => by
      rw [x]; exact beq_iff_eq.mp (of_all (p := fun n => Nat.rec (motive := fun _ => ℕ) 1 (fun _ r => F.xN r) n == (List.iterate F.xN 1 256).getD n 0)
        (by decide +kernel) l)
    have z : ∀ (n) (p : ℕ → Bool), ∑ j : Fin n, b2 (p j) = b2 ((List.range n).foldl (fun s j => s ^^ p j) false) := fun n p => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Fin.sum_univ_castSucc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, b2_xor, ← ih]; rfl
    rw [sum_congr rfl fun j _ => by rw [xb_pow i.2, xb_pow j.2, ← pow_add, ← F.bit_toNat, y _ (by omega)],
      z 128 fun j => ((List.iterate F.xN 1 256).getD (i + j) 0).testBit j, F.bit_xb _ i.2, F.bit_xb _ i.2, ← b2_xor]
    exact congrArg b2 (beq_iff_eq.mp (of_all (p := fun i => (List.range 128).foldl (fun s j => s ^^ ((List.iterate F.xN 1 256).getD (i + j) 0).testBit j) false
      == (decide (i = 121) ^^ decide (i = 127))) (by decide +kernel) i.2))
  rw [this, b2_xor]; rfl
theorem wt_zero : wt 0 = 0 := by simp [wt, span_eq, b2]
theorem wt_one : wt 1 = 1 := by simp [wt, span, sum_eq, sum_range_succ', wc0, Nat.testBit_succ]
end ByteValidator
