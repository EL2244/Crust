import Validator.ValidatorProofs.LeafDecode
import Authority.AuthorityProofs.RowsInterface
/-! The leaf, ending in the whole relation. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator
open _root_.ByteValidator.Core
/-- The port pc. -/
def pcOf (c1 rt : Str) : Str := le 112 (poOf c1 rt / 2 ^ 13568)
theorem pcOf_eq {c1 rt : Str} (l : 1760 ≤ c1.length) (r : 112 ≤ rt.length) : pcOf c1 rt = sl rt 0 112 := by
  have a : (sl c1 64 1696).length = 1696 := sl_len l
  rw [pcOf, poOf, show 2 ^ 13568 = 256 ^ 1696 from pow_mul 2 8 1696, ← val_drop, List.drop_left' a]
  exact (congrArg (le · _) (sl_len (by omega)).symm).trans (le_val _)
section
variable {S S' : Str → Prop} (h : ∀ s, S s → S' s)
include h
theorem ClimbsAt.mono {p y} : ∀ {n r}, ClimbsAt S p y n r → ClimbsAt S' p y n r
  | 0, _, x => x
  | _ + 1, _, ⟨a, b, u, v, w, e, x⟩ => ⟨a, b, u, v, h _ w, e, x.mono⟩
theorem RelSeat.imp {c L x q q' pc w s} (r : RelSeat c S L x q pc w s) (e : Rel c S' x q' w) : RelSeat c S' L x q' pc w s :=
  ⟨e, fun j l t => (r.ak j l t).imp_right (.imp_left (h _)), r.fe.imp_left (h _), r.nums, r.u, r.Dp.imp_right (.imp_left (h _)),
    r.po.imp_right (.imp_right (.imp_left (h _))), r.close, r.acc, r.rem, fun t => let ⟨a, b, d, f, ⟨g, i, j, k⟩, l, m⟩ := r.on t
      ⟨a, b, d, f, ⟨g, i, h _ j, h _ k⟩, l.mono h, m⟩⟩
end
attribute [local irreducible] nvP mz
variable {Y : Type} {M : Mods Y} {c : Cfg} {fl : Files Y} (k : fl.tb.Ok)
theorem knowKeep (rows : RowsRelCensus) (cen : fl.tb.census = true) (nO : fl.tb.nO ≤ 160) (kp : Tables.KeepOk k (M.keep fl))
    (x : Stmt) (c1 rt : Str) (f : ℕ → Str) (fit : x.Fits) (pid : x.pid = c.pid) (hK : x.K = fl.tb.K) : Core.Safe mL fl.tb.okA (fun ms as => ∀ T : Finset ℕ,
    (∀ p ∈ T, p < 2 ^ 16 ∧ M.keep fl (fl.tb.co6 as) ms[0]! ms[5]! p (f p)) → mL < (U Ans).P (fun a => fl.tb.okA 6 a ∧ ∀ p ∈ places a, p ∈ T) →
    Tables.Chk k x (fl.tb.co6 as) c1 rt ms → ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows (mkV M) T f) s → Kn s) →
    ∀ hm, fl.tb.censusFacts hm → ∃ w s, RelSeat c Kn (fun k Y pc => pc = lk hm k Y) x (portsAt c1) (pcOf c1 rt) w s) 6 [] [] := by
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
    intro S hS big ⟨lc, ck⟩ Kn hK' hm cen2
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at ck hS
    rw [q1, q2, q6.1, q6.2.1] at h
    obtain ⟨ct, w, wit, dec⟩ := h _ (S.image wtB) (image_subset_iff.2 fun p m => mem_map.2 ⟨(⟨p / 1024, by have := (hS p m).1; omega⟩, ⟨p % 1024, by omega⟩),
      mem_univ _, congrArg wtB (Nat.div_add_mod _ _)⟩) big (fun a u => ⟨u.1, fun s m => mem_image_of_mem _ (u.2 _ (e7 a s m))⟩) ck
      (forall_mem_image.2 fun p m => by
        beta_reduce
        rw [ixB_eq (hS p m).1]
        exact kp _ _ _ _ _ _ _ _ _ (by rw [← hco, Tables.n6]; simp only [List.length_append]; omega) (hS p m).1 q0 q6 (hS p m).2)
    obtain ⟨v, s, rel⟩ := rows _ k c x _ _ hm cen cen2 ⟨fit.1, by have := fit.2.1; simp only [List.map, List.cons.injEq] at this ⊢; simp [this], fit.2.2⟩ pid hK wit
    have up := fun s (y : ∀ a ∈ (sponge s).1, IsRow fl.tb (lay.pp w) (mid a 0)) => hK' s fun a m =>
      rows_of M k (fun p m => (hS p m).1) (fun p m => congrArg (fun i => fl.tb.colB (f i)) (ixB_eq (hS p m).1)) ct dec (y a m)
    exact ⟨v, s, rel.imp up (rel.rel.imp up
      (fun j l => ⟨po_word rt lc (by omega) (by omega), (congrArg (sl c1 · 64) (by omega)).trans (po_word rt lc (o := 128 + 64 * j) (by omega) (by omega))⟩)
      ⟨po_word rt lc (o := 256) (by omega) rfl, po_word rt lc (o := 320) (by omega) rfl⟩)⟩
end ByteValidator
#print axioms ByteValidator.knowKeep
