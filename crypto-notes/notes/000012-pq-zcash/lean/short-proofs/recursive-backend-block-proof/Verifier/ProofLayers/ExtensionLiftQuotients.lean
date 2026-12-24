import Verifier.ProofLayers.FieldCodeCorrectness
import Verifier.DeepPinField
/-! K over F, the shape TS, ζ, the lift at ζ; K0; the two quotients. -/
open Polynomial Finset Module
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists SampledLists.BuiltInstances SampledLists.TerminalLayers Fold PinProtocolCounts FieldLiftQuotients
@[simp] theorem FieldLiftQuotients.ofFn_get {α} [Inhabited α] {n} (g : Fin n → α) {i} (h : i < n) : (Array.ofFn g)[i]! = g ⟨i, h⟩ := by
  rw [getElem!_pos _ i (by simpa), Array.getElem_ofFn]
theorem FieldLiftQuotients.map_get {α β} [Inhabited α] [Inhabited β] (g : α → β) (a : Array α) {i} (h : i < a.size) : (a.map g)[i]! = g a[i]! := by simp [h]
theorem FieldLiftQuotients.pmap_eq {α} (n) (g : ℕ → α) {c} (hc : 0 < c) : pmap n g c = (Array.range n).map g := by
  have k : ∀ h c, ((List.range c).flatMap fun i => List.range' (i * h) (min h (n - i * h))) = List.range (min n (c * h)) := fun h c => by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul]
      by_cases e : c * h ≤ n
      · rw [min_eq_right e, show min n (c * h + h) = c * h + min h (n - c * h) by omega, List.range_add, List.range'_eq_map_range]
      · rw [show min h _ = 0 by omega, show min n (_ + h) = min n (c * h) by omega]; simp
  have := k ((n + c - 1) / c) c
  rw [min_eq_left (by have := Nat.div_add_mod (n + c - 1) c; have := Nat.mod_lt (n + c - 1) hc; omega)] at this
  refine Array.toList_inj.1 ?_
  simp only [pmap, Array.toList_flatMap, Array.toList_map, Array.toList_range, ← this, List.flatMap_map, List.map_flatMap, Task.spawn, Array.toList_range']
theorem FieldLiftQuotients.pmap_get {α} [Inhabited α] {n} (g : ℕ → α) {i} (h : i < n) : (pmap n g)[i]! = g i := by simp [pmap_eq, h]
noncomputable def Sm.pl (f : Sm) (a : Poly) : f.K[X] := ∑ j ∈ range a.size, monomial j (f.i a[j]!)
theorem Sm.pl_deg {f : Sm} (a) : (f.pl a).natDegree ≤ a.size - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j e => (natDegree_monomial_le _).trans (by have := mem_range.1 e; omega)
theorem Sm.i_pows {f : Sm} [Fact (f.ok = true)] (a) {n j} (h : j < n) : f.i (f.pows a n)[j]! = f.i a ^ j := by
  rw [pows, (iter_get (f.mul · a) 1 n n).2.2 j h]
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', i_mul, ih (by omega)]; ring
theorem FieldLiftQuotients.lift_uniq {F K J : Type} [Field F] [Field K] [Algebra F K] [Finite K] [Fintype J] {zt : J → K} {D} (hz : ∀ j, D ≤ (minpoly F (zt j)).natDegree)
    (hi : Function.Injective fun j => minpoly F (zt j)) {f g : F[X]} (h : (f - g).natDegree < D * Fintype.card J) (e : ∀ j, aeval (zt j) f = aeval (zt j) g) : f = g := by
  have I : ∀ j, IsIntegral F (zt j) := fun j => .of_finite F _
  refine sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt (Fintype.prod_dvd_of_coprime (fun a b n => (minpoly.irreducible (I a)).coprime_iff_not_dvd.2 fun d =>
    n (hi (eq_of_monic_of_associated (minpoly.monic (I a)) (minpoly.monic (I b)) ((minpoly.irreducible (I a)).associated_of_dvd (minpoly.irreducible (I b)) d))))
    fun j => minpoly.dvd F (zt j) (by rw [map_sub, e, sub_self])) (h.trans_le ?_))
  rw [natDegree_prod_of_monic _ _ fun i _ => minpoly.monic (I i), mul_comm]
  exact card_nsmul_le_sum univ _ D fun j _ => hz j
theorem FieldLiftQuotients.shift {S R : Type} [CommRing S] [CommRing R] [Algebra S R] (y : R) (a : ℕ → S) {n} (h : 0 < n) :
    y * ∑ c ∈ range n, a c • y ^ c = ∑ c ∈ range n, (if c = 0 then 0 else a (c - 1)) • y ^ c + a (n - 1) • y ^ n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ']; simp [mul_add, mul_sum, pow_succ']
theorem FieldLiftQuotients.two (S R : Type) [CommRing S] [CommRing R] [Algebra S R] [CharP S 2] : (2 : R) = 0 := by
  rw [← map_ofNat (algebraMap S R), CharTwo.two_eq_zero, map_zero]
section KeyBase
variable {f : Sm} [Fact (f.ok = true)] {t m : ℕ}
variable (f t m) in
noncomputable abbrev m0 : f.K[X] := (pol t m.testBit).map (algebraMap Z2 _)
theorem m0_mon : (m0 f t m).Monic := pol_monic.map _
theorem m0_deg : (m0 f t m).natDegree = t := (pol_monic.natDegree_map _).trans pol_deg
variable (f t m) in
abbrev K0 := AdjoinRoot (m0 f t m)
variable (f t m) in
noncomputable def b0K : Basis (Fin t) f.K (K0 f t m) := (AdjoinRoot.powerBasis' m0_mon).basis.reindex (finCongr m0_deg)
theorem b0K_eq (i) : b0K f t m i = AdjoinRoot.root _ ^ i.1 := by simp [b0K]; rfl
noncomputable instance : Fintype (K0 f t m) := Module.fintypeOfFintype (b0K f t m)
variable (f t m) in
noncomputable def kv (a : Poly) : K0 f t m := ∑ j ∈ range t, f.i a[j]! • AdjoinRoot.root _ ^ j
theorem y_pow : AdjoinRoot.root (m0 f t m) ^ t = FieldLiftQuotients.ev (AdjoinRoot.root _) t m.testBit := by
  have e := AdjoinRoot.mk_self (f := m0 f t m)
  rw [← AdjoinRoot.aeval_eq, aeval_map_algebraMap] at e
  generalize AdjoinRoot.root (m0 f t m) = y at e
  have : aeval y (FieldLiftQuotients.ev (Polynomial.X : Z2[X]) t m.testBit) = FieldLiftQuotients.ev y t m.testBit := by simp [FieldLiftQuotients.ev, apply_ite (aeval y)]
  change aeval y (Polynomial.X ^ t + FieldLiftQuotients.ev (Polynomial.X : Z2[X]) t m.testBit) = 0 at e
  rw [map_add, aeval_X_pow, this] at e
  linear_combination e - FieldLiftQuotients.ev y t m.testBit * two f.K (K0 f t m)
theorem kv_fn (g : Fin t → UInt32) (u : ℕ → f.K) (h : ∀ i, f.i (g i) = u i) : kv f t m (.ofFn g) = ∑ j ∈ range t, u j • AdjoinRoot.root _ ^ j :=
  sum_congr rfl fun j e => by rw [ofFn_get _ (mem_range.1 e), h]
theorem kv_bmul (h : 0 < t) {a : Poly} (s : a.size = t) (b) : kv f t m (bmul f t (.ofFn (n := t) fun i => m.testBit i) a b) = kv f t m a * kv f t m b := by
  rw [bmul, horner (ι := kv f t m) (κ := fun c => f.i c • kv f t m b) (z := AdjoinRoot.root _) (sum_eq_zero fun j e => by simp [mem_range.1 e]) fun c r => ?_, s, kv.eq_1 _ _ _ a, sum_mul]
  · simp [mul_comm]
  · rw [kv_fn _ (fun i => (if i = 0 then 0 else f.i r[i - 1]!) + (if m.testBit i then f.i r[t - 1]! else 0) + f.i c * f.i b[i]!) fun i => by simp [apply_ite f.i],
      mul_comm, kv, shift _ _ h, y_pow]
    simp [add_smul, sum_add_distrib, FieldLiftQuotients.ev, kv, smul_sum, mul_smul]
theorem i_comb {w rows r y a} (h : a < t) : f.i (comb f t w rows r y)[a]! = f.i y[a]! + ∑ j ∈ range r, f.i w[j]! * f.i (rows j)[a]! := by
  rw [comb, ofFn_get _ h, fold_sum f.i (fun j => f.i w[j]! * f.i (rows j)[a]!) _ _ _ fun _ _ _ => Sm.i_mac _ _ _]
theorem q0_ok (h0 : 0 < t) {tp xi w rows r y x} (h : (q0 f tp t xi (comb f t w rows r y) x).2 = true) : kv f t (tapN tp) (q0 f tp t xi (comb f t w rows r y) x).1 =
    quo (kv f t _ xi) (fun j : Fin r => kv f t _ (rows j)) (kv f t _ y) (f.i x) fun j => f.i w[j.1]! := by
  have z := two f.K (K0 f t (tapN tp))
  have := congrArg (kv f t (tapN tp)) (of_decide_eq_true h)
  rw [kv_bmul h0 Array.size_ofFn, kv_fn _ (fun i => f.i xi[i]! + if i = 0 then f.i x else 0) fun i => by split <;> simp [*],
    kv_fn _ (fun i => if i = 0 then 1 else 0) fun i => by simp [apply_ite f.i]] at this
  simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_range, h0, ite_true, pow_zero, one_smul, ← Algebra.algebraMap_eq_smul_one] at this
  refine (kv_bmul h0 (a := comb f t w rows r y) Array.size_ofFn _).trans (congrArg₂ _ ?_ ?_)
  · rw [kv, sum_congr rfl fun a e => by rw [i_comb (mem_range.1 e)]]
    simp only [add_smul, sum_add_distrib, sum_smul, mul_smul, kv, smul_sum]
    rw [sum_comm, Finset.sum_range (n := r)]; linear_combination (∑ a ∈ range t, f.i y[a]! • AdjoinRoot.root _ ^ a) * z
  · rw [show algebraMap _ _ (f.i x) - kv f t _ xi = kv f t _ xi + algebraMap _ _ (f.i x) by linear_combination - kv f t _ xi * z]
    exact ((Ring.inverse_unit (Units.mkOfMulEqOne _ _ this)).trans rfl).symm
theorem m0_irr (h : irrL f.L t m = true) : Irreducible (m0 f t m) := by
  simp only [irrL, Bool.and_eq_true, decide_eq_true_eq, nall, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have : Nontrivial (K0 f t m) := Module.nontrivial_of_finrank_pos (R := f.K) (by rw [finrank_eq_card_basis (b0K f t m)]; simp; omega)
  have : CharP (K0 f t m) 2 := charP_of_injective_algebraMap (algebraMap f.K _).injective 2
  set y := AdjoinRoot.root (m0 f t m)
  have xr : ∀ a b : ℕ, FieldLiftQuotients.ev y t (a ^^^ b).testBit = FieldLiftQuotients.ev y t a.testBit + FieldLiftQuotients.ev y t b.testBit := fun _ _ => ev_xor fun _ _ => Nat.testBit_xor ..
  have g : ∀ n a b r, FieldLiftQuotients.ev y t (ngo t m n a b r).testBit = FieldLiftQuotients.ev y t r.testBit + FieldLiftQuotients.ev y n a.testBit * FieldLiftQuotients.ev y t b.testBit := fun n => by
    induction n with
    | zero => intros; rw [ngo]; simp [FieldLiftQuotients.ev]
    | succ n ih =>
      intro a b r
      rw [ngo, ih, ev_mx (β := Nat.testBit (_ % _)) (γ := b.testBit) (by omega) y_pow fun j e => ?_, ev_succ, ev_congr (s := n) fun j _ => Nat.testBit_div_two a j]
      · split
        · rw [xr]; ring
        · ring
      · rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, decide_eq_true e, Bool.true_and]
        cases j <;> cases b.testBit (t - 1) <;> simp [Nat.testBit_add_one]
  have o : FieldLiftQuotients.ev y t (Nat.testBit 0) = 0 := by simp [FieldLiftQuotients.ev]
  have e2 : FieldLiftQuotients.ev y t (Nat.testBit 2) = y := (ev_one h1 fun j _ => Nat.testBit_two_pow (n := 1)).trans (pow_one _)
  have x : ∀ j, FieldLiftQuotients.ev y t ((fun a => ngo t m t a a 0)^[j] 2).testBit = y ^ 2 ^ j := fun j => by
    induction j with
    | zero => simpa
    | succ j ih => rw [Function.iterate_succ_apply', g, ih, o]; ring
  have G := (iter_get (fun a => ngo t m t a a 0) 2 0 (t + 1)).2.2
  have p : ∀ u, y ^ 2 ^ (t * u) = y := fun u => by
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, ← x, ← G _ (by omega), h2, e2]
  refine rabin m0_mon (by rw [m0_deg]; omega) ?_ fun d => ?_ <;> rw [m0_deg, card_KK, ← pow_mul]
  · rw [mul_comm, p]
  · intro l e
    have := congrArg (FieldLiftQuotients.ev y t ·.testBit) ((h3 d l).resolve_left (by simpa using Nat.mod_eq_zero_of_dvd e))
    simp only [g, o, zero_add] at this
    rw [xr, G _ (by have := Nat.mod_lt (f.L * d) (show 0 < t by omega); omega), x, e2,
      ev_one (i := 0) (β := Nat.testBit 1) (by omega) fun j _ => Nat.testBit_two_pow (n := 0), pow_zero] at this
    rw [← Nat.div_add_mod (f.L * d) t, pow_add, pow_mul, p, CharTwo.sub_eq_add]
    exact IsUnit.of_mul_eq_one _ this
end KeyBase
namespace Ext
variable {E : Ext} [k : Fact (E.ok = true)]
theorem oks : (((E.f.ok = true ∧ E.K.ok = true) ∧ E.K.s = E.f.L * E.D ∧ E.ci.size = E.K.s ∧ E.emb = .build (E.K.pows E.al E.f.L) ∧ E.crd = .build E.ci ∧
    E.e E.f.low.toUInt32 = (E.K.pows E.al (E.f.L + 1))[E.f.L]!) ∧ ∀ c < E.K.s, E.evK (E.unp E.ci[c]!) 2 = .pow2 c) ∧
    ∀ a < E.k, E.Bm[a]!.size ≤ E.k ∧ ∀ j < E.k / E.D, E.evK E.Bm[a]! (E.zt j) = if a / E.D = j then .pow2 (a % E.D) else 0 := by
  simpa only [ok, Bool.and_eq_true, decide_eq_true_eq, nall] using k.out
instance : Fact (E.f.ok = true) := ⟨oks.1.1.1.1⟩
instance : Fact (E.K.ok = true) := ⟨oks.1.1.1.2⟩
theorem sz : 2 ≤ E.D ∧ E.D < E.K.s ∧ E.K.s = E.f.L * E.D := by
  have a := GF.sz (f := E.K); have b := (Sm.oks (f := E.f)).1.1; have c := (oks (E := E)).1.1.2.1
  exact ⟨by nlinarith, by nlinarith, c⟩
theorem i_e' (a) : E.K.i (E.e a) = FieldLiftQuotients.ev (E.K.i E.al) E.f.L a.toBitVec.getLsbD := by
  have b := (Sm.oks (f := E.f)).1.1
  rw [e, oks.1.1.2.2.2.1, GF.i_map, show (E.K.pows E.al E.f.L).size = E.f.L from (iter_get (E.K.mul · E.al) 1 _ _).1]
  refine sum_congr rfl fun c y => ?_
  have y := mem_range.1 y
  rw [GF.i_pows _ y, F.bit_eq, if_pos (show c < 64 by omega)]
  simp [F.of32, show c < 64 by omega, -BitVec.getLsbD_eq_getElem]
noncomputable instance : Algebra E.f.K E.K.K := (AdjoinRoot.lift (algebraMap Z2 _) (E.K.i E.al) (by
  have b := (Sm.oks (f := E.f)).1.1
  have := congrArg E.K.i (oks (E := E)).1.1.2.2.2.2.2
  rw [i_e', GF.i_pows _ (Nat.lt_succ_self _), ev_congr (γ := E.f.low.toBitVec.getLsbD) fun j _ => by simp [show j < 32 by omega, -BitVec.getLsbD_eq_getElem]] at this
  change aeval _ (Polynomial.X ^ _ + FieldLiftQuotients.ev (Polynomial.X : Z2[X]) _ _) = 0
  rw [map_add, aeval_X_pow, ← this]
  simp [FieldLiftQuotients.ev, apply_ite (aeval (E.K.i E.al)), CharTwo.add_self_eq_zero])).toAlgebra
theorem i_e (a) : E.K.i (E.e a) = algebraMap _ _ (E.f.i a) := by
  have : algebraMap _ E.K.K E.f.x = E.K.i E.al := AdjoinRoot.lift_root _
  simp [i_e', Sm.i, FieldLiftQuotients.ev, apply_ite (algebraMap E.f.K E.K.K), this]
theorem i_evK (p z) : E.K.i (E.evK p z) = aeval (E.K.i z) (E.f.pl p) := by
  rw [evK, horner (κ := fun c => algebraMap _ _ (E.f.i c)) (z := E.K.i z) GF.i_zero fun c r => by simp [i_e]]
  simp [Sm.pl]
theorem i_ev2 (g : Fin E.D → UInt32) : E.K.i (E.evK (.ofFn g) 2) = ∑ d, E.f.i (g d) • E.K.x ^ d.1 := by
  rw [i_evK, Sm.pl, Array.size_ofFn, Finset.sum_range]; simp [Algebra.smul_def]
theorem i_unp (c) (d : Fin E.D) : E.f.i (E.unp c)[d.1]! = FieldLiftQuotients.ev E.f.x E.f.L fun j => c.bit (d * E.f.L + j) := by
  have a := GF.sz (f := E.K); have b := (Sm.oks (f := E.f)).1.1; have z := sz (E := E)
  rw [unp, ofFn_get _ d.2, Sm.i_msk]
  exact ev_congr fun j _ => by rw [← F.bit_shr _ (by nlinarith [d.2]), F.bit_eq, if_pos (by omega)]
theorem i_coords (a) : ∑ d : Fin E.D, E.f.i (E.coords a)[d.1]! • E.K.x ^ d.1 = E.K.i a := by
  rw [coords, oks.1.1.2.2.2.2.1]
  refine GF.map_lin (ι := fun c => ∑ d : Fin E.D, E.f.i (E.unp c)[d.1]! • E.K.x ^ d.1) (by simp [i_unp, FieldLiftQuotients.ev, F.bit_zero]) (fun a b => ?_) (.id _) oks.1.1.2.2.1 (fun c y => ?_) a
  · simp only [i_unp, ← sum_add_distrib, ← add_smul]
    exact sum_congr rfl fun d _ => by rw [ev_xor fun _ _ => F.bit_add ..]
  · rw [← GF.i_pow2 y, ← oks.1.2 c y, unp, i_ev2]; simp
theorem rank : finrank E.f.K E.K.K = E.D := by
  have := Module.card_eq_pow_finrank (K := E.f.K) (V := E.K.K)
  rw [card_KK, card_KK, ← pow_mul] at this
  exact (Nat.eq_of_mul_eq_mul_left (by have := (Sm.oks (f := E.f)).1.1; omega) (sz.2.2.symm.trans (Nat.pow_right_injective le_rfl this))).symm
variable (E) in
noncomputable def bK : Basis (Fin E.D) E.f.K E.K.K := basisOfTopLeSpanOfCardEqFinrank (fun d => E.K.x ^ d.1) (fun y _ => by
  obtain ⟨a, -, rfl⟩ := GF.i_surj y
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, i_coords a⟩) (by simp [rank])
theorem bK_eq (d) : E.bK d = E.K.x ^ d.1 := by simp [bK]
theorem repr_i (a d) : E.bK.repr (E.K.i a) d = E.f.i (E.coords a)[d.1]! := by
  rw [← i_coords]; simp only [← bK_eq, Basis.repr_sum_self]
theorem i_el (a b) : E.K.i (E.el a b) = ∑ d : Fin E.D, E.f.i a[b * E.D + d]! • E.K.x ^ d.1 := i_ev2 _
theorem el_flat (a : Array F) {b} (h : b < a.size) : E.K.i (E.el (E.flat a) b) = E.K.i a[b]! := by
  rw [i_el, ← i_coords]
  refine sum_congr rfl fun d _ => ?_
  rw [flat, ofFn_get _ (by nlinarith [d.2])]
  simp only [Nat.mul_comm b, Nat.mul_add_div d.pos, Nat.mul_add_mod, Nat.div_eq_of_lt d.2, Nat.mod_eq_of_lt d.2, Nat.add_zero, map_get _ _ h]
variable (E) in
/-- U at point j, 0 at the others -/
noncomputable def lf (j : ℕ) : E.K.K →ₗ[E.f.K] E.f.K[X] := E.bK.constr E.f.K fun d => E.f.pl E.Bm[j * E.D + d]!
theorem lt_k {j} (h : j < E.k / E.D) (d : Fin E.D) : j * E.D + d < E.k := by nlinarith [Nat.div_mul_le_self E.k E.D, d.2]
theorem lf_at {j j'} (h : j < E.k / E.D) (h' : j' < E.k / E.D) (U) : aeval (E.K.i (E.zt j')) (E.lf j U) = if j = j' then U else 0 := by
  have : (aeval (E.K.i (E.zt j'))).toLinearMap ∘ₗ E.lf j = if j = j' then .id else 0 := E.bK.ext fun d => by
    have := congrArg E.K.i ((oks.2 _ (lt_k h d)).2 j' h')
    rw [i_evK, Nat.mul_comm j, Nat.mul_add_div d.pos, Nat.mul_add_mod, Nat.div_eq_of_lt d.2, Nat.mod_eq_of_lt d.2, Nat.add_zero, Nat.mul_comm, apply_ite E.K.i,
      GF.i_pow2 (d.2.trans sz.2.1), ← bK_eq] at this
    simp only [lf, LinearMap.comp_apply, Basis.constr_basis, AlgHom.toLinearMap_apply, this]
    split <;> simp
  refine (LinearMap.congr_fun this U).trans ?_
  split <;> rfl
variable (E) in
noncomputable def ts (b : ℕ) (hb : 1 ≤ b) : TS E.f.K E.K.K (Fin (E.k / E.D)) (Fin E.K.s) b E.D where
  e := bas _ _
  h7 := rank_KK.le.trans GF.sz.2.1
  hK := rank
  T := Polynomial.X ^ b
  hT := ⟨monic_X_pow b, natDegree_X_pow b, hb⟩
  Xc c := Polynomial.X ^ c.1
  hX c := degree_X_pow _
  zt j := E.K.i (E.zt j)
  hz j := rank.ge.trans ((Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 (eq_top_iff.2 fun y _ => IntermediateField.algebra_adjoin_le_adjoin _ _ (by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨_, (lf_at j.2 j.2 y).trans (if_pos rfl)⟩))).ge
  hi j j' e := Fin.ext (by_contra fun n => by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero (e.dvd.trans (minpoly.dvd _ _ ((lf_at j.2 j'.2 1).trans (if_neg n)))) (minpoly.aeval _ _)
    simp [lf_at j.2 j.2] at this)
theorem lift_eq {b hb} (hk : E.k = E.D * (E.k / E.D)) (h0 : 0 < E.k) {U} {g : E.f.K[X]} (h : aeval (E.ts b hb).zt g = U) (d : g.natDegree ≤ E.D * Fintype.card (Fin (E.k / E.D)) - 1) :
    g = ∑ j : Fin (E.k / E.D), E.lf j (U j) := by
  refine lift_uniq (E.ts b hb).hz (E.ts b hb).hi ?_ fun j => ?_
  · rw [Fintype.card_fin, ← hk] at *
    refine ((natDegree_sub_le ..).trans (max_le d (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_))).trans_lt (by omega)
    rw [lf, Basis.constr_apply_fintype]
    exact natDegree_sum_le_of_forall_le _ _ fun d _ => (natDegree_smul_le ..).trans ((Sm.pl_deg _).trans (Nat.sub_le_sub_right (oks.2 _ (lt_k j.2 d)).1 1))
  · rw [← aeval_pi', h, map_sum]
    exact .symm ((sum_congr rfl fun j' _ => lf_at j'.2 j.2 _).trans (by simp [Fin.val_inj]))
theorem i_zmap (ze j U) : E.K.i (E.zmap ze j U) = aeval (E.K.i ze) (E.lf j (E.K.i U)) :=
  GF.map_lin GF.i_zero GF.i_add ((aeval (E.K.i ze)).toLinearMap ∘ₗ E.lf j).toAddMonoidHom Array.size_ofFn (fun c y => by
    rw [ofFn_get _ y, GF.i_dot, ← GF.i_pow2 y, Finset.sum_range]
    simp only [lf, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, Basis.constr_apply_fintype, map_sum, map_smul, Basis.equivFun_apply, repr_i, Nat.zero_add]
    exact sum_congr rfl fun d _ => by rw [map_get _ _ (by simp [coords, unp]), i_e, ofFn_get _ d.2, i_evK, Algebra.smul_def]; rfl) U
theorem deg_iff {z} (w : E.K.wf z) : E.deg z = true ↔ E.K.i z ∈ Xi E.f.K E.K.K E.D := by
  have b := (Sm.oks (f := E.f)).1.1; have s := sz (E := E)
  have I : IsIntegral E.f.K (E.K.i z) := .of_finite _ _
  have e : ∀ d < E.D, E.K.mul (E.K.frob z (d * E.f.L)) 1 = z ↔ (minpoly E.f.K (E.K.i z)).natDegree ∣ d := fun d y => by
    rw [(minpoly.irreducible I).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff, Nat.card_eq_fintype_card, card_KK, map_sub, aeval_X_pow, aeval_X, sub_eq_zero,
      ← pow_mul', ← Nat.mod_eq_of_lt (show d * E.f.L < E.K.s by nlinarith), ← GF.i_frob, Nat.mod_eq_of_lt (by nlinarith)]
    exact ⟨fun h => by simpa using congrArg E.K.i h, fun h => GF.i_inj (GF.wf_mul _ _) w (by simpa)⟩
  have p := minpoly.natDegree_pos I
  simp only [deg, nall, Bool.or_eq_true, decide_eq_true_eq, Xi, mem_filter, mem_univ, true_and]
  exact ⟨fun h => not_lt.1 fun l => (h _ l).elim p.ne' fun n => n ((e _ l).2 dvd_rfl),
    fun h d l => or_iff_not_imp_left.2 fun n y => by have := Nat.le_of_dvd (by omega) ((e d l).1 y); omega⟩
variable (E) in
/-- the element of K[θ]/(θ^b - ζ) with these coordinates -/
noncomputable def rv (b : ℕ) (ζ : E.K.K) (a : Poly) : Rt (Polynomial.X ^ b : E.f.K[X]) ζ := ∑ c ∈ range b, E.K.i (E.el a c) • th _ ζ ^ c
theorem q1_ok {b} (hb : 0 < b) {ze w rows r y x} (z : E.K.i ze ∈ Xi E.f.K E.K.K E.D) (h : (q1 E b ze (comb E.f (b * E.D) w rows r y) x).2 = true) :
    E.rv b (E.K.i ze) (q1 E b ze (comb E.f (b * E.D) w rows r y) x).1 =
      quo (th _ _) (fun j : Fin r => E.rv b _ (rows j)) (E.rv b _ y) (E.f.i x) fun j => E.f.i w[j.1]! := by
  have t := aeval_T (Polynomial.X ^ b : E.f.K[X]) (E.K.i ze)
  have c2 := two E.K.K (Rt (Polynomial.X ^ b : E.f.K[X]) (E.K.i ze))
  have u := (gen_th (Polynomial.X ^ b) (gen_of_minpoly (mem_filter.1 z).2) (Polynomial.X - C (E.f.i x)) (X_sub_C_ne_zero _) (by rw [natDegree_X_sub_C]; exact sz.1)).neg
  have e : E.rv b (E.K.i ze) (comb E.f (b * E.D) w rows r y) = E.rv b _ y + ∑ j : Fin r, E.f.i w[j.1]! • E.rv b _ (rows j) := by
    simp only [rv, smul_sum, ← smul_assoc]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun c e => ?_
    rw [← sum_smul, ← add_smul]; congr 1
    simp only [i_el, smul_sum, smul_smul]
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by rw [i_comb (by nlinarith [d.2, mem_range.1 e]), add_smul, sum_smul, Finset.sum_range]
  generalize comb E.f (b * E.D) w rows r y = v at h e
  have : ∀ c < b, E.K.mac (E.e x) (E.el (q1 E b ze v x).1 c) (if c = 0 then E.K.mul ze (E.el (q1 E b ze v x).1 (b - 1)) else E.el (q1 E b ze v x).1 (c - 1)) = E.el v c := by
    simpa only [q1, nall, decide_eq_true_eq] using h
  generalize (q1 E b ze v x).1 = Q at this
  rw [aeval_X_pow, Algebra.algebraMap_eq_smul_one] at t
  rw [map_sub, aeval_X, aeval_C, neg_sub] at u
  rw [quo, Ring.eq_mul_inverse_iff_mul_eq _ _ _ u]
  have g : E.rv b (E.K.i ze) v = th _ _ * E.rv b _ Q + algebraMap _ _ (E.f.i x) * E.rv b _ Q := by
    rw [rv, rv, shift _ _ hb, t, sum_congr rfl fun c e => by
      rw [← this c (mem_range.1 e), GF.i_mac, show E.K.i (ite _ _ _) = (if c = 0 then 0 else E.K.i (E.el Q (c - 1))) + if c = 0 then E.K.i (E.el Q (b - 1)) * E.K.i ze else 0 by
        split <;> simp [mul_comm]]]
    simp [add_smul, sum_add_distrib, hb, mul_smul, i_e, mul_sum, Algebra.algebraMap_eq_smul_one, smul_comm (E.f.i x)]
  linear_combination e - g + (E.rv b _ y - th _ _ * E.rv b _ Q) * c2
theorem co_rv {b ζ} (h : Blk (Polynomial.X ^ b) b) (a) : Fold.co h ζ (b - 1) (E.rv b ζ a) = E.K.i (E.el a (b - 1)) := by
  rw [rv, map_sum, sum_congr rfl fun c e => (map_smul ..).trans (congrArg _ (co_pow h ζ _ c (mem_range.1 e)))]
  simp [show b - 1 < b by have := h.pos; omega]
theorem xs_eq {b hb ζ Xs} (h : DualB (E.ts b hb).hT (E.ts b hb).Xc Xs) (c) : aeval (th (E.ts b hb).T ζ) (Xs c) = th _ (ζ : E.K.K) ^ (b - 1 - c.1) := by
  refine sub_eq_zero.1 (nondeg (E.ts b hb).hT ζ _ fun c' => ?_)
  have t : th (E.ts b hb).T ζ ^ b = _ := (aeval_X_pow _).symm.trans (aeval_T (E.ts b hb).T ζ)
  rw [sub_mul, map_sub, sub_eq_zero, ← pow_add]
  refine ((congrArg (fun y => Fold.co _ ζ _ (_ * y)) (aeval_X_pow _).symm).trans (h _ ζ c c')).trans ?_
  by_cases l : c'.1 ≤ c
  · rw [co_pow _ _ _ _ (by omega)]; exact if_congr (by omega) rfl rfl
  · rw [show b - 1 - c + c' = b + (c' - c - 1) by omega, pow_add, t, ← Algebra.smul_def, map_smul, co_pow _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega), smul_zero]
end Ext
end TerminalVerifier
