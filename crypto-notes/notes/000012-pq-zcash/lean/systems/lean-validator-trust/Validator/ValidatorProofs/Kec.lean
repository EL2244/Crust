import Validator.ValidatorProofs.Sponge
import Validator.ValidatorParts.Kec
import Seal.Gates
/-! The permutation on bits is Seal.Kp's; L, its inverse and transposes in closed form and on arrays. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator
abbrev KY := Fin 5 × Fin 64
abbrev KN := Fin 5 × KY
/-- lane and entry numbers -/
def lno (n : KN) : ℕ := n.1 + 5 * n.2.1
def eno (n : KN) : ℕ := 64 * lno n + n.2.2
def enE : KN ≃ Fin 1600 := ⟨fun n => ⟨eno n, by unfold eno lno; omega⟩, fun i => (Fin.ofNat 5 (i / 64), Fin.ofNat 5 (i / 320), Fin.ofNat 64 i),
  by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
theorem eno_lt (n) : eno n < 1600 := (enE n).2
theorem lno_lt (n) : lno n < 25 := by unfold lno; omega
def ro (x y : Fin 5) : Fin 64 := Fin.ofNat 64 Fast.RO[x.1 + 5 * y.1]!
def sg : KN ≃ KN := ⟨fun n => (n.1 + 3 * n.2.1, n.1, n.2.2 - ro (n.1 + 3 * n.2.1) n.1), fun n => (n.2.1, 2 * n.1 + 3 * n.2.1, n.2.2 + ro n.1 n.2.1),
  by unfold Function.LeftInverse; decide +kernel, by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
section
variable {R : Type} [CommRing R]
def par (u : KN → R) (s : KY) : R := ∑ y, u (s.1, y, s.2)
def conv (T : List KY) : (KN → R) →ₗ[R] KN → R where
  toFun u n := u n + (T.map fun t => par u ((n.1, n.2.2) + t)).sum
  map_add' u v := funext fun n => by simp only [par, Pi.add_apply, sum_add_distrib, List.sum_map_add]; ring
  map_smul' c u := funext fun n => by simp only [par, Pi.smul_apply, smul_eq_mul, ← mul_sum, List.sum_map_mul_left, RingHom.id_apply]; ring
theorem conv_apply (T u n) : conv (R := R) T u n = u n + (T.map fun t => par u ((n.1, n.2.2) + t)).sum := rfl
theorem conv_T (T : List KY) (U u : KN → R) : ∑ n, conv (T.map (-·)) U n * u n = ∑ n, U n * conv T u n := by
  have k : ∀ (f : KY → R) (w : KN → R), ∑ n : KN, f (n.1, n.2.2) * w n = ∑ s, f s * par w s := fun f w => by
    simp only [par, mul_sum, Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => sum_comm
  simp only [conv_apply, add_mul, mul_add, sum_add_distrib, mul_comm (U _) (List.sum _)]
  rw [k fun s => ((T.map (-·)).map fun t => par U (s + t)).sum, k fun s => (T.map fun t => par u (s + t)).sum]
  congr 1
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih]
    congr 1; rw [← Equiv.sum_comp (Equiv.addRight t)]; simp [mul_comm]
def T0 : List KY := [(4, 0), (1, 63)]
def T1 : List KY := TI.map fun t => -(Fin.ofNat 5 (t / 64), Fin.ofNat 64 t)
def Lr : (KN → R) →ₗ[R] KN → R := LinearMap.funLeft R R sg ∘ₗ conv T0
def Li : (KN → R) →ₗ[R] KN → R := conv T1 ∘ₗ LinearMap.funLeft R R sg.symm
variable [CharP R 2]
theorem par_conv (T) (u : KN → R) (s) : par (conv T u) s = par u s + (T.map fun t => par u (s + t)).sum := by
  simp only [par, conv_apply, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, CharP.cast_eq_mod R 2 5]; simp
theorem Li_Lr (u : KN → R) : Li (Lr u) = u := by
  have : LinearMap.funLeft R R sg.symm (Lr u) = conv T0 u := funext fun n => congrArg (conv T0 u) (sg.apply_symm_apply n)
  rw [Li, LinearMap.comp_apply, this]
  funext n
  have ev : ∀ s, Even (@List.count _ instBEqOfDecidableEq s (T0 ++ T1.flatMap fun t => t :: T0.map (t + ·))) := by decide +kernel
  have z : ((T0 ++ T1.flatMap fun t => t :: T0.map (t + ·)).map fun t => par u ((n.1, n.2.2) + t)).sum = 0 := by
    rw [sum_list_map_count]
    exact sum_eq_zero fun s _ => by obtain ⟨k, e⟩ := ev s; rw [e, add_nsmul, CharTwo.add_self_eq_zero]
  rw [conv_apply, conv_apply, add_assoc]
  refine add_eq_left.mpr (Eq.trans ?_ z)
  rw [List.map_append, List.sum_append]
  congr 1
  generalize T1 = T
  induction T with
  | nil => rfl
  | cons t T ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ← ih, par_conv, List.map_map,
      Function.comp_def, add_assoc]
end
attribute [irreducible] conv
def rcb (r : ℕ) (n : KN) : F2 := b2 (decide (n.1 = 0 ∧ n.2.1 = 0) && ubit RC[r]! n.2.2)
noncomputable def kp : Seal.Kp KY :=
  have e : (Li : (KN → F2) →ₗ[F2] _) ∘ₗ Lr = .id := LinearMap.ext fun u => by rw [LinearMap.comp_apply, Li_Lr, LinearMap.id_apply]
  ⟨.ofLinear Lr Li ((mul_eq_one_comm (a := Li) (b := Lr)).mp e) e, rcb⟩
theorem kp_L (u) : kp.L u = Lr u := rfl
theorem kp_Li (u) : kp.L.symm u = Li u := rfl
theorem kp_RC (r n) : kp.RC r n = b2 (decide (n.1 = 0 ∧ n.2.1 = 0) && ubit RC[r]! n.2.2) := rfl
section
variable {R : Type} [CommRing R] [CharP R 2]
theorem lin_of {L : (KN → F2) →ₗ[F2] KN → F2} {M : (KN → R) →ₗ[R] KN → R}
    (h : ∀ u, M (ZMod.castHom (dvd_refl 2) R ∘ u) = ZMod.castHom (dvd_refl 2) R ∘ L u) (x) : Seal.lin L x = M x := funext fun n => by
  rw [M.pi_apply_eq_sum_univ, Finset.sum_apply, Seal.lin]
  refine sum_congr rfl fun m _ => ?_
  have := congrFun (h (Pi.single m 1)) n
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ZMod.natCast_val]
  congr 1
  refine this.symm.trans (congrArg (M · n) (funext fun j => ?_))
  by_cases e : m = j <;> simp [Pi.single_apply, e, eq_comm]
theorem conv_map {S : Type} [CommRing S] (f : S →+* R) (T u) : conv T (f ∘ u) = f ∘ conv T u := funext fun n => by
  simp [conv_apply, par, map_list_sum, Function.comp_def]
theorem lin_L (x : KN → R) : Seal.lin kp.L.toLinearMap x = Lr x := lin_of (fun u => funext fun n => congrFun (conv_map _ T0 u) (sg n)) x
theorem lin_Li (x : KN → R) : Seal.lin kp.L.symm.toLinearMap x = Li x := lin_of (fun u => conv_map (ZMod.castHom (dvd_refl 2) R) T1 (u ∘ sg.symm)) x
end
/-! ## Lanes -/
def bits (a : St) (n : KN) : F2 := b2 (ubit a[lno n]! n.2.2)
theorem bits_inj : Function.Injective bits := fun a b e => St_ext fun i l => ubit_ext fun z k => by
  have := b2_inj (congrFun e (Fin.ofNat 5 i, Fin.ofNat 5 (i / 5), ⟨z, k⟩))
  rwa [show lno _ = i by simp [lno]; omega] at this
/-- The lane with given bits. -/
def ofBits (f : Fin 64 → Bool) : UInt64 := .ofNat (Nat.ofBits f)
theorem ubit_ofBits (f) (z : Fin 64) : ubit (ofBits f) z = f z := by simp [ofBits, ubit_ofNat]
def bitsE : St ≃ (KN → F2) :=
  let g : (KN → F2) → St := fun u => .ofFn fun i => ofBits fun z => u (Fin.ofNat 5 i, Fin.ofNat 5 (i / 5), z) = 1
  have r : ∀ u, bits (g u) = u := fun u => funext fun n => by
    rw [bits, St_get (lno_lt n), ubit_ofBits, b2_dec]
    congr 2 <;> ext <;> simp [lno] <;> omega
  ⟨bits, g, fun a => bits_inj (r _), r⟩
theorem bitsE_apply (a) : bitsE a = bits a := rfl
theorem ubit_not (a : UInt64) {z} (h : z < 64) : ubit (~~~a) z = !ubit a z := by
  have := a.toNat_lt
  rw [ubit, UInt64.toNat_not, show UInt64.size - 1 - a.toNat = 2 ^ 64 - (a.toNat + 1) by unfold UInt64.size; omega,
    Nat.testBit_two_pow_sub_succ this]; simp [h, ubit]
theorem ubit_rot (a : UInt64) (n z : Fin 64) : ubit (Fast.rot a n) z = ubit a (z - n : Fin 64) := by
  have := n.2; have := z.2
  rw [Fast.rot, ubit_or, ubit, ubit, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_ofNat', show n.1 % 2 ^ 64 % 64 = n by omega, Fin.val_sub]
  change (_ && (_ && ubit a _) || ubit a _) = _
  rcases lt_or_ge z.1 n.1 with h | h
  · rw [decide_eq_false h.not_ge]; simp only [Bool.false_and, Bool.and_false, Bool.false_or]; congr 1; omega
  · rw [decide_eq_true h, decide_eq_true z.2, show (64 - n.1 + z) % 64 = z - n by omega]
    rcases n.1.eq_zero_or_pos with e | e
    · simp [e]
    · rw [ubit_ge a (i := _ + _) (by omega)]; simp
theorem bits_lin (a : St) : bits (lin a) = kp.L (bits a) := funext fun ⟨x, y, z⟩ => by
  have r : ∀ (w : UInt64) (n : ℕ) (h : n < 64) (z : Fin 64), ubit (Fast.rot w n) z = ubit w (z - Fin.ofNat 64 n : Fin 64) := fun w n h z => by
    rw [← ubit_rot]; congr 2; exact (Nat.mod_eq_of_lt h).symm
  have c : ∀ (x : Fin 5) (z : Fin 64), b2 (ubit (Vector.ofFn (n := 5) fun x => a[x.1]! ^^^ a[x.1 + 5]! ^^^ a[x.1 + 10]! ^^^ a[x.1 + 15]! ^^^ a[x.1 + 20]!)[x.1]! z) =
      par (bits a) (x, z) := fun x z => by simp [par, Fin.sum_univ_five, bits, lno, ubit_xor, b2_xor, add_assoc]
  have e : ((x.1 + 5 * y.1) % 5 + 3 * ((x.1 + 5 * y.1) / 5)) % 5 = (x + 3 * y : Fin 5) ∧ (x.1 + 5 * y.1) % 5 = x ∧ Fast.RO[(x + 3 * y).1 + 5 * x.1]! < 64 := by
    revert x y; decide
  rw [bits, lin_eq_fast, Fast.lin, St_get (lno_lt _)]
  simp only [lno, e.1]
  rw [e.2.1, r _ _ e.2.2, ubit_xor, ubit_xor, r _ 1 (by decide), b2_xor, b2_xor, add_assoc]
  refine Eq.trans ?_ (conv_apply T0 (bits a) (sg (x, y, z))).symm
  refine congrArg₂ _ rfl (congrArg₂ _ ((c (x + 3 * y + 4) _).trans ?_) ((c (x + 3 * y + 1) _).trans ((add_zero _).trans ?_).symm))
  exacts [congrArg _ (Prod.ext rfl (add_zero _).symm), congrArg _ (Prod.ext rfl (sub_eq_add_neg _ (1 : Fin 64)).symm)]
theorem bits_chi (a : St) : bits (chi a) = Seal.chi (bits a) := funext fun ⟨x, y, z⟩ => by
  have e : ∀ k : Fin 5, (x.1 + 5 * y.1) / 5 * 5 + (x.1 + 5 * y.1 + k) % 5 = (x + k).1 + 5 * y.1 := by revert x y; decide
  rw [bits, chi_eq_fast, Fast.chi, St_get (lno_lt _), ubit_xor, ubit_and, ubit_not _ z.2, b2_xor, b2_and, b2_not]
  simp only [lno, Seal.chi, bits, ← e]; rfl
theorem bits_st (a : St) : ∀ r, bits (st a r) = kp.st (bits a) r
  | 0 => rfl
  | r + 1 => funext fun ⟨x, y, z⟩ => by
    rw [Seal.Kp.st, ← bits_st a r, ← bits_lin, ← bits_chi, st_succ, Pi.add_apply, kp_RC, bits, bits, ← b2_xor]
    have := lno_lt (x, y, z)
    by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [lno, ubit_xor]
    · have : 0 ≠ lno (x, y, z) := fun e => h (by unfold lno at e; constructor <;> ext <;> simp at * <;> omega)
      rw [decide_eq_false h]; simp [*, Vector.getElem_set]
theorem bits_perm (a : St) : bits (perm a) = kp.perm 3 (bits a) := perm_st a ▸ bits_st a 12
theorem bits_mid (a : St) (r) : bits (mid a r) = Seal.chi (kp.L (kp.st (bits a) r)) := by rw [mid, bits_chi, bits_lin, bits_st]
/-- kp.In r recovers the call a from its state after chi of round r + 1. -/
theorem In_mid (a : St) (r) : kp.In r (bits (mid a r)) = bits a := by rw [bits_mid]; exact (kp.In r).apply_symm_apply (bits a)
theorem mid_In (w : St) (r) : mid (bitsE.symm (kp.In r (bits w))) r = w := bits_inj ((kp.In r).injective (by
  rw [In_mid]; exact bitsE.apply_symm_apply _))
/-! ## Arrays -/
def vec (a : V) (n : KN) : F := a[eno n]!
theorem sum_vec (f : ℕ → F) : ∑ i ∈ range 1600, f i = ∑ n, f (eno n) := by rw [sum_range, ← enE.sum_comp]; rfl
theorem vec_tab (f : ℕ → F) (n) : vec (tab 1600 f) n = f (eno n) := tab_get _ (eno_lt n)
theorem vec_conv (T : List KY) (a) : vec (convV (T.map fun t => (t.1.1, t.2.1)) a) = conv T (vec a) := funext fun ⟨x, y, z⟩ => by
  rw [convV, vec_tab, tab_get _ (Nat.mod_lt _ (by decide)), conv_apply, List.sum_eq_foldl, List.foldl_map, List.foldl_map]
  refine congrArg₂ _ rfl (congrArg (List.foldl · 0 T) (funext fun s => funext fun t => congrArg _ ?_))
  have e : ∀ k : Fin 5, vec a (x + t.1, k, z + t.2) = a[64 * ((eno (x, y, z) % 320 / 64 + t.1) % 5) + (eno (x, y, z) % 320 + t.2) % 64 + 320 * k.1]! :=
    fun k => congrArg (a[·]!) (by simp only [eno, lno, Fin.val_add]; omega)
  rw [tab_get _ (by omega), par, Fin.sum_univ_five]
  simp only [Prod.fst_add, Prod.snd_add, e]; rfl
theorem vec_sg (b : V) (n) : vec (tab 1600 fun i => b[sgN i]!) n = vec b (sg n) := by
  rw [vec_tab, vec, (by simp only [sgN, RO_eq_fast]; decide +kernel : ∀ n, sgN (eno n) = eno (sg n))]
theorem vec_si (b : V) : vec (tab 1600 fun i => b[siN i]!) = vec b ∘ sg.symm := funext fun n => by
  rw [vec_tab, (by simp only [siN, RO_eq_fast]; decide +kernel : ∀ n, siN (eno n) = eno (sg.symm n))]; rfl
theorem vec_LV (a) : vec (LV a) = Lr (vec a) := funext fun n => (vec_sg _ n).trans (congrFun (vec_conv T0 a) _)
theorem vec_LiV (a) : vec (LiV a) = Li (vec a) := by
  rw [LiV, (by decide +kernel : TIn = T1.map fun t => (t.1.1, t.2.1)), vec_conv, vec_si]; rfl
theorem vec_LTV (U x) : ∑ n, vec (LTV U) n * x n = ∑ n, vec U n * Lr x n := by
  rw [LTV, (by decide : [(1, 0), (4, 1)] = (T0.map (-·)).map fun t => (t.1.1, t.2.1)), vec_conv, vec_si, conv_T, ← Equiv.sum_comp sg]
  simp [Lr]
theorem vec_LiTV (U x) : ∑ n, vec (LiTV U) n * x n = ∑ n, vec U n * Li x n := by
  simp only [LiTV, vec_sg]
  rw [(by decide +kernel : TIp = (T1.map (-·)).map fun t => (t.1.1, t.2.1)), vec_conv, Li, LinearMap.comp_apply, ← conv_T, ← Equiv.sum_comp sg.symm]
  simp
theorem nb_eno (n : KN) (k : Fin 5) : nb (eno n) k = eno (n.1 + k, n.2) := by
  simp only [nb, eno, lno, Fin.val_add]; omega
theorem vec_chiV (a) : vec (chiV a) = Seal.chi (vec a) := funext fun n => by
  rw [chiV, vec_tab, show nb _ 1 = _ from nb_eno n 1, show nb _ 2 = _ from nb_eno n 2]; rfl
theorem urc_eq (U r) : urc U r = ∑ n, vec U n * Seal.up F (kp.RC r) n := by
  rw [urc, sum_eq, sum_range, Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 5) fun x h => by simp [Seal.up, kp_RC, h, b2],
    Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 5) fun x h => by simp [Seal.up, kp_RC, h, b2]]
  simp [Seal.up, kp_RC, map_b2, vec, eno, lno]
end ByteValidator
