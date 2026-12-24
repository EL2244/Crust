import Validator.ValidatorProofs.FieldLayout
import Validator.ValidatorProofs.Few
import Validator.ValidatorProofs.RowsIface
/-! The wallet proof: what its protocol decodes is among the Rows of the statement. This gives knowledge soundness, the field know of leafI. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator
open _root_.ByteValidator.Core
theorem Core.Safe.track {Ans Msg : Type} [Fintype Ans] [Nonempty Ans] {m : ℝ} {ok : ℕ → Ans → Prop} {fin : List Msg → List Ans → Prop} {t : ℕ} :
    ∀ {n ms as}, Core.Safe m ok fin n ms as → ms.length + n = t → as.length + n = t → (∀ z ∈ as.zipIdx, ok z.2 z.1) →
      Core.Safe m ok (fun ms as => fin ms as ∧ ms.length = t ∧ as.length = t ∧ ∀ z ∈ as.zipIdx, ok z.2 z.1) n ms as
  | 0, _, _, h, a, b, c => ⟨h, a, b, c⟩
  | _ + 1, _, _, h, a, b, c => le_trans (mul_le_mul_of_nonneg_left (TapeTheorems.Law.P_mono _ fun _ y => ⟨y.1, fun z => y.2 fun x => (z x).track
      (by simp; omega) (by simp; omega) (by rw [List.zipIdx_append]; exact List.forall_mem_append.2 ⟨c, by simpa using y.1⟩)⟩) (by norm_num)) h
section
variable {S S' : Str → Prop} (h : ∀ s, S s → S' s)
include h
theorem Climbs.mono {t y} : ∀ {n r}, Climbs S t y n r → Climbs S' t y n r
  | 0, _, x => x
  | _ + 1, _, ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, h _ e, f, g.imp Climbs.mono Climbs.mono⟩
theorem Rel.imp {c x q q' w} (r : Rel c S x q w) (e0 : ∀ j < 2, q'.y0 j = q.y0 j ∧ q'.y1 j = q.y1 j) (e : q'.B = q.B ∧ q'.B' = q.B') : Rel c S' x q' w :=
  ⟨fun j l u => let ⟨a, b, c, d, e⟩ := r.real j l u; ⟨a, fun s m => h _ (b s m), c, d.mono h, fun f x y =>
      let ⟨k, a, b, c, T, d, e⟩ := e f x y; ⟨k, a, b, h _ c, T, d, e.mono h⟩⟩, r.dummy, fun j l => (r.y0 j l).imp (h _) (e0 j l).1.trans,
    fun p j l => (r.y1 p j l).imp (h _) (e0 j l).2.trans, fun j l => (r.outs j l).imp_right (.imp_right (.imp_left (h _))), r.bal, r.len,
    fun s m => h _ (r.B.1 s m), e.1.trans r.B.2.1, e.2.trans r.B.2.2⟩
end
theorem po_word {c1 : Str} (rt) (l : 1760 ≤ c1.length) {o n} (h : o ≤ 1632) (e : n = 8 * o) : sl c1 (64 + o) 64 = le 64 (poOf c1 rt / 2 ^ n) := by
  refine val_inj (by rw [sl_len (by omega), le_len]) ?_
  rw [val_le, e, pow_mul, poOf, show 2 ^ 8 = 256 from rfl, ← val_drop, ← val_take, List.drop_append_of_le_length (by rw [sl_len l]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, sl_len l]; omega)]
  simp only [sl, List.drop_take, List.take_take, List.drop_drop]
  rw [min_eq_left (by omega)]
theorem sy_phi (x : B16) : syB (phiInv x).toNat = x := ze16.repr.injective (Finsupp.ext fun i => by rw [ze16_repr, ze16_phiInv, F.bit_toNat])
theorem rows_of {Y : Type} (M : Mods Y) {T : Tables} (k : T.Ok) {S : Finset ℕ} (lt : ∀ p ∈ S, p < 2 ^ 16) {f : ℕ → Str} {Or w} (o : ∀ p ∈ S, Or (wtB p) = T.colB (f p))
    (big : 9493 ≤ #(S.image wtB)) (d : Decodes (4 * 1624) 15 34 (S.image wtB) Or w) {a} (r : IsRow T (lay.pp w) a) : Rows (mkV M) S f a := by
  obtain ⟨j, b, lj, r⟩ := r
  obtain ⟨⟨D, P, s⟩, u⟩ := d j
  have u := u D P s
  obtain ⟨s1, s2, s3, s4⟩ := s
  have mo := s2_map.1.pow 1624
  have dW := (degree_modByMonic_lt (w j) mo).trans_eq ((degree_eq_natDegree mo.ne_zero).trans (congrArg Nat.cast
    (show _ = 4 * 1624 by rw [s2_map.1.natDegree_pow, s2_map.2])))
  have sp := modByMonic_add_div (w j) ((sP 2).map (algebraMap F2 B16) ^ 1624)
  have md := modByMonic_eq_mod (w j) mo
  generalize w j %ₘ _ = W at dW sp md
  have eW : W = nvP (4 * 1624) (cf B16 · W) := nov_expand dW
  have inj := (algebraMap B16 F).injective
  have nw := Tables.nw_ok k
  refine ⟨j + 8, by omega, fun I => (phiInv (cf B16 I W : B16)).toNat, ⟨_, D.map (algebraMap B16 F), P.map (algebraMap B16 F),
    (Polynomial.map_ne_zero_iff inj).2 s1, natDegree_map_le.trans s2, natDegree_map_le.trans s3, ?_, fun p m => ?_, ?_⟩, b / 16, by omega, b % 16, by omega, fun n l => ?_⟩
  · have : #(S.image wtB) ≤ #{p ∈ range (2 ^ 16) | p ∈ (S : Set ℕ)} := card_image_le.trans (card_le_card fun p m => mem_filter.2 ⟨mem_range.2 (lt p m), m⟩)
    refine lt_of_lt_of_le ?_ (this.trans_eq (by congr))
    unfold Delta; omega
  · have m : p ∈ S := ((@mem_filter _ _ (_) _ _).1 m).2
    have := congrArg (algebraMap B16 F) (s4 _ (mem_image_of_mem _ m))
    dsimp only at this ⊢
    rw [o p m, Tables.colB, if_pos (by unfold Tables.ns; omega), map_mul, ← eval_map_apply, ← eval_map_apply] at this
    rw [show ByteValidator.sp (mkV M).wt p = wt p from sp_wt p, show ByteValidator.sp (mkV M).ze _ = _ from sp_ze _, show 16 + 2 * (j.1 + 8) = 32 + 2 * j by omega]
    exact this
  · rw [poly_eq _ (by norm_num), nov_eq (by norm_num), show Xp 4 = sP 2 from Xp_two_pow 2, IsScalarTower.algebraMap_eq F2 B16 F, ← Polynomial.map_map,
      ← Polynomial.map_pow, ← Polynomial.map_div, ← Polynomial.map_mod, u, ← md]
    conv_rhs => rw [eW, nvP, Polynomial.map_sum]
    exact sum_congr rfl fun i _ => by
      rw [Polynomial.map_mul, map_C, Polynomial.map_map, show ByteValidator.sp (mkV M).ze _ = _ from (sp_ze _).trans (congrArg Subtype.val (sy_phi _))]; rfl
  · have e : lay.pp w j b = nvP 1624 fun i => ze16.repr (duB b * cf B16 (4 * i + b / 16) W) 0 := by
      have c : ∀ (n : ℕ) (u v : B16[X]), rd16 (u * ((sP 2).map (algebraMap F2 B16) ^ n * v)) = X ^ n * rd16 (u * v) := fun n u v => by
        rw [← rd16_comp, X_pow_comp, Polynomial.map_pow, mul_right_comm, mul_assoc]
      have c' := rd16_nv (duB b) (p := b / 16) (by omega) 1624 (cf B16 · W)
      rw [← eW, ← show lay.β b = C (duB b) * btP (b / 16) from rfl] at c'
      show rd16 (lay.β b * w j) %ₘ X ^ 1624 = _
      rw [← sp, mul_add, map_add, c, c', add_modByMonic, self_mul_modByMonic (monic_X_pow _), add_zero]
      exact lay.pr_fix _ (nov_deg _ _)
    have := r n l
    rw [e, nvP, cf_sum, if_pos (by split <;> omega), show duB b = duB (⟨b % 16, by omega⟩ : Fin 16) from Subtype.ext (by simp [duB]), du_repr, ze16_phiInv,
      ← F.bit_toNat] at this
    exact b2_inj this
theorem nvP_deg (n) (a : ℕ → F) : (nvP n a).degree < n := nov_deg _ _
attribute [local irreducible] nvP mz
theorem ckw_app {s : Str} (t) {i} (h : 16 * i + 16 ≤ s.length) : ckw (s ++ t) i = ckw s i := by
  rw [ckw, ckw, word_take, word_take s, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem ckw_skip {s : Str} (t) {n} (h : s.length = 16 * n) (i) : ckw (s ++ t) (n + i) = ckw t i := by
  rw [ckw, ckw, word_take, word_take t, mul_add, ← List.drop_drop, List.drop_left' h]
theorem near_inst {Ω α : Type} [Fintype Ω] {i j : Fintype α} {d : Ω → α} {e} (h : @Near _ _ _ i d e) : @Near _ _ _ j d e := Subsingleton.elim i j ▸ h
theorem Core.Draws.inst {α : Type} {i j : Fintype α} {b ok} {k : Ans → α} (h : @Draws _ _ _ _ i b ok k) : @Draws _ _ _ _ j b ok k := Subsingleton.elim i j ▸ h
noncomputable def ixB : B16 → ℕ := Function.extend (fun p : Fin (2 ^ 16) => wtB p) (·.1) 0
theorem ixB_eq {p} (h : p < 2 ^ 16) : ixB (wtB p) = p :=
  Function.Injective.extend_apply (fun a b e => Fin.ext (wt_inj a.2 b.2 (congrArg Subtype.val e))) _ _ (⟨p, h⟩ : Fin (2 ^ 16))
variable {Y : Type} {M : Mods Y} {c : Cfg} {fl : Files Y} (k : fl.tb.Ok)
/-- **The leaf.** -/
noncomputable def leafI (rows : RowsRel) (cen : fl.tb.census = true) (nO : fl.tb.nO ≤ 160) (kp : Tables.KeepOk k (M.keep fl)) : LeafI M c fl where
  chk := Tables.Chk k
  ports := portsAt
  know x c1 rt f fit pid hK := by
    have kn := k.n
    let n := Tables.inner x (poOf c1 rt) k
    have hD : ∀ i : Fin 3, ∀ y, y ∈ n.D i ↔ ∃ j < ![64, 32, fl.tb.m3] i, wt j = y := fun i y => by
      refine (@mem_image _ _ (_) _ _ _).trans (exists_congr fun j => and_congr_left' ?_)
      fin_cases i <;> exact mem_range
    have le : ∀ i : Fin 3, ![64, 32, fl.tb.m3] i ≤ 129 := fun i => by fin_cases i <;> simp [Tables.m3]; omega
    choose kr l3 e3 using fun i => fl.tb.lawr i (hD i) ⟨wt 200, fun m => by
      obtain ⟨j, a, b⟩ := (hD i _).1 m
      have := le i
      have := wt_inj (by omega) (by omega) b
      omega⟩
    obtain ⟨k6, l6, e6⟩ := fl.tb.law6 nO (I := fl.tb.inI) ⟨fun x => ⟨x.1.1 - 56, by have := (mem_filter.1 x.2).2; omega⟩, fun a b e => Subtype.ext (Fin.ext (by
      have := (mem_filter.1 a.2).2; have := (mem_filter.1 b.2).2; have := congrArg Fin.val e; simp only at this; omega))⟩
    obtain ⟨draw, k7, nr, l7, e7⟩ := fl.tb.law7
    let R : Reading (V := Unit) n tau fl.tb.inI draw (Xr F 640) (X ^ 1024) (fun j => Xr B16 (384 + j)) fl.tb.okA Str :=
      { cards := ⟨ZMod.card 2, card16, F.card, by simp⟩
        τ0 := fun e => one_ne_zero ((by simp [tau] : 1 = tau (kaB 0)).trans (LinearMap.congr_fun e _))
        near := near_inst nr
        axes := fun i => ⟨(@card_image_le _ _ _ _ (_)).trans ((card_range _).trans_le (le_trans (by fin_cases i <;> exact le_rfl) ((le i).trans (by decide)))), by
          fin_cases i; exacts [le_rfl, le_rfl, show 5 * (4 * fl.tb.be) ≤ 5400 by omega]⟩
        mods := ⟨⟨(Xp_monic _).1.map _, ((Xp_monic _).1.natDegree_map _).trans (Xp_monic _).2⟩, ⟨monic_X_pow _, by rw [natDegree_X_pow]; decide⟩,
          fun j => by rw [natDegree_X_pow]; exact Xp_deg _ _⟩
        k1 := _, k2 := _, kr, k6, k7
        laws := ⟨fl.tb.law1.inst, (fl.tb.law2 (by omega)).inst, fun i => (l3 i).inst, l6.inst, l7⟩
        η := fun m => nvP 640 (kw m), P₁ := fun m => nvP 316 (kw m), P₂ := fun m => nvP 156 (kw m), P₃ := fun m => nvP fl.tb.NP3 (kw m)
        v := fun m => nvP 1624 (kw m), v₀ := fun m => nvP fl.tb.DL fun j => kw m (1624 + j), z := mz
        η_lt := fun _ => nvP_deg _ _ }
    refine ((R.safe (x := Tables.first k) (y := lay) (iM := Tables.iM k) (pt := ptB) fun a => fl.tb.colB (f (ixB a))).track (t := 6) rfl rfl nofun).mono ?_
    rintro (_ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | _⟩⟩⟩⟩⟩⟩) as ⟨h, ⟨⟩, l, ok⟩
    rcases as with (_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩) <;> cases l
    obtain ⟨o, o1, o2, h⟩ := h
    obtain ⟨w2, c2⟩ := Option.isSome_iff_exists.1 (ok (a2, 2) (by simp)).2
    obtain ⟨w3, c3⟩ := Option.isSome_iff_exists.1 (ok (a3, 3) (by simp)).2
    obtain ⟨w4, c4⟩ := Option.isSome_iff_exists.1 (ok (a4, 4) (by simp)).2
    obtain ⟨w5, c5⟩ := Option.isSome_iff_exists.1 (ok (a5, 5) (by simp)).2
    dsimp only at c2 c3 c4 c5
    have n0 : (a0.out 20480 1).length = 16 * 1280 := out_len _ _ _
    have n1 := out_len a1 (16 * fl.tb.nv) 1
    have n2 : w2.length = 16 * 1 := Tables.coin_len (by decide) c2
    have n3 : w3.length = 16 * 1 := Tables.coin_len (by decide) c3
    have n4 : w4.length = 16 * 1 := Tables.coin_len (by decide) c4
    have n5 : w5.length = 32 + 2 * fl.tb.nO + 10240 := Tables.coin_len (by decide) c5
    have e : fl.tb.co6 [a0, a1, a2, a3, a4, a5] = a0.out 20480 1 ++ (a1.out (16 * fl.tb.nv) 1 ++ (w2 ++ (w3 ++ (w4 ++ w5)))) := by
      simp only [Tables.co6, Tables.coins, zero_add, Nat.reduceAdd, c2, c3, c4, c5, Option.bind_some, Option.map_some, List.append_nil]; rfl
    rw [e]
    generalize hco : a0.out 20480 1 ++ _ = co
    have sk : ∀ i j, j = 1280 + (fl.tb.nv + i) → ckw co j = ckw (w2 ++ (w3 ++ (w4 ++ w5))) i := fun i j e => by rw [e, ← hco, ckw_skip _ n0, ckw_skip _ n1]
    have s5 : ∀ i j, j = 1283 + fl.tb.nv + i → ckw co j = ckw w5 i := fun i j e => by
      rw [sk (1 + (1 + (1 + i))) j (by omega), ckw_skip _ n2, ckw_skip _ n3, ckw_skip _ n4]
    have dr : ∀ i j, j = 20528 + 16 * fl.tb.nv + i → co.drop j = w5.drop i := fun i j e => by
      rw [e, ← List.drop_drop, ← hco, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
        List.drop_left' (by simp only [List.length_append]; omega)]
    have q1 : R.k2 a1 = fl.tb.cL co := funext fun j => by rw [Tables.cL, ← hco, ckw_skip _ n0, ckw_app _ (by omega)]
    have q2 : ((R.kr 0 a2 : F), (R.kr 1 a3 : F), (R.kr 2 a4 : F)) = fl.tb.cR co := by
      rw [Tables.cR, sk 0 (1280 + fl.tb.nv) rfl, sk (1 + 0) (1281 + fl.tb.nv) (by omega), sk (1 + (1 + 0)) (1282 + fl.tb.nv) (by omega), ckw_skip _ n2, ckw_skip _ n2, ckw_skip _ n3, ckw_app _ n2.ge,
        ckw_app _ n3.ge, ckw_app _ n4.ge, ← e3 0 _ _ c2, ← e3 1 _ _ c3, ← e3 2 _ _ c4]
    obtain ⟨t1, t2, t3, t4⟩ := e6 _ _ c5
    have q6 : fl.tb.Is6 co (R.k6 a5) := ⟨t1.trans (s5 1 _ (by omega)).symm, t2.trans (s5 0 _ rfl).symm, fun j => by rw [dr (32 + 2 * fl.tb.nO) _ (by omega)]; exact t3 j,
      fun x => by rw [sl, dr (32 + 2 * (x.1.1 - 56)) _ (by omega)]; exact t4 x⟩
    have q0 : Tables.Is1 co o := ⟨o1.trans (congrArg _ (congrArg _ (funext fun j => by rw [← hco, ckw_app _ (by omega)]))),
      o2.trans (funext fun j => funext fun _ => by rw [← hco, ckw_app _ (by omega)])⟩
    intro S hS big ⟨lc, ck⟩ Kn hK'
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at ck hS
    rw [q1, q2, q6.1, q6.2.1] at h
    obtain ⟨ct, w, wit, dec⟩ := h _ (S.image wtB) (image_subset_iff.2 fun p m => mem_map.2 ⟨(⟨p / 1024, by have := (hS p m).1; omega⟩, ⟨p % 1024, by omega⟩),
      mem_univ _, congrArg wtB (Nat.div_add_mod _ _)⟩) big (fun a u => ⟨u.1, fun s m => mem_image_of_mem _ (u.2 _ (e7 a s m))⟩) ck
      (forall_mem_image.2 fun p m => by
        beta_reduce
        rw [ixB_eq (hS p m).1]
        exact kp _ _ _ _ _ _ _ _ _ (by rw [← hco, Tables.n6]; simp only [List.length_append]; omega) (hS p m).1 q0 q6 (hS p m).2)
    obtain ⟨v, rel⟩ := rows _ k c x _ _ cen ⟨fit.1, by have := fit.2.1; simp only [List.map, List.cons.injEq] at this ⊢; simp [this], fit.2.2⟩ pid hK wit
    exact ⟨v, rel.imp (fun s y => hK' s fun a m => rows_of M k (fun p m => (hS p m).1) (fun p m => congrArg (fun i => fl.tb.colB (f i)) (ixB_eq (hS p m).1)) ct dec (y a m))
      (fun j l => ⟨po_word rt lc (by omega) (by omega), (congrArg (sl c1 · 64) (by omega)).trans (po_word rt lc (o := 128 + 64 * j) (by omega) (by omega))⟩)
      ⟨po_word rt lc (o := 256) (by omega) rfl, po_word rt lc (o := 320) (by omega) rfl⟩⟩
end ByteValidator
#print axioms ByteValidator.leafI
