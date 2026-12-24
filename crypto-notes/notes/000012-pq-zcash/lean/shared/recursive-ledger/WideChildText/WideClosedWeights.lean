import WideChildText.WideFrontHandOff
/-! Wide children: the closed forms of the text are the wide weights. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf Finset
open TowerProofs (mle trunc eqT)
open TowerProofs.HiddenFolds (ek xw ptE σ Cl)
open TowerProofs.OracleLayers (kr)
open Fr (eqp)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {N : Fr FF Cl} {lt : ℕ} {z θ : FF}
theorem wp_hfold {s : List E} {n} (e : vs ρ s = R n (σ^[·] z)) (h) : Wp ρ B (hfold s h) fun y => ev ρ y = ∑ i ∈ range (2 ^ n), xw z i * fn ρ h i := by
  refine Wp.bind (Ψ := fun u => fn ρ u 0 = ∑ i ∈ range (2 ^ n), xw z i * fn ρ h i) ?_ fun u e => .pure e
  rw [← cut_flat (n := 3) (by decide) s] at e; generalize cut 3 s = L at e
  induction L generalizing n z h with
  | nil => obtain rfl : 0 = n := (fn_of e).1; exact .pure (by simp [xw_zero])
  | cons c L ih =>
    obtain rfl := (fn_of e).1
    rw [List.flatten_cons, List.length_append] at e ⊢; rw [vs_app, R_add] at e; have e := List.append_inj e (by simp)
    refine ((wp_tens (fun _ => True) (fun a b _ _ => (wp_mul a b).mono fun _ e => ⟨trivial, e⟩) (fun _ _ => trivial) e.1).bind fun tb t =>
      wp_cut (Nat.two_pow_pos _) (fun v => ∑ i ∈ range (2 ^ c.length), xw z i * v i) (by simp) (fun v _ => t v) h).bind fun u x =>
      (ih (z := σ^[c.length] z) u (e.2.trans (R_cg fun i _ => by rw [← Function.iterate_add_apply, add_comm]))).mono fun y w => ?_
    rw [w, pow_add]; simp only [mul_comm (xw _ _), xw_sum, x]
    exact sum_congr rfl fun j _ => congrArg (· * _) (sum_congr rfl fun i a => by rw [trunc, if_pos (mem_range.1 a)])
theorem wp_lag {s : List E} (e : vs ρ s = R 10 (σ^[·] z)) (n : fn ρ s 8 ≠ 0) : Wp ρ B (mp (fun d => div (g s 8) (g s 0 + k (cs (omK d)))) (List.range 256)) fun l => fn ρ l = trunc 256 (lcW.lag 8 z) :=
  (wp_mr (Q := fun d q => ev ρ q = lcW.lag 8 z d) 256 fun d l => (wp_div ..).mono fun q u => by
    rw [ev_add, ev_k, v_cs, om_eq (by omega), ← fn.eq_1, ← fn.eq_1] at u; rw [(fn_of e).2] at u n
    refine mul_right_cancel₀ (right_ne_zero_of_mul (u ▸ n)) (u.trans ((om_prod TowerProofs.HiddenFolds.cantor 8 (by omega) z).symm.trans ((prod_erase_mul _ _ (mem_range.2 l)).symm.trans ?_)))
    simp only [TowerProofs.LC.lag, CharTwo.sub_eq_add]; rfl).mono fun l h => funext fun i => by unfold trunc; split; exacts [h.2 Z i ‹_›, fn_big (by omega)]
theorem ten (t : List FF) {k} (h : k ≤ t.length) (F G : ℕ → FF) {H} (e : ∀ x < 2 ^ k, ∀ y < 2 ^ (t.length - k), H (x + 2 ^ k * y) = F x * G y) : mle t H = mle (t.take k) F * mle (t.drop k) G := by
  have l : (t.take k).length = k := by simp [h]
  conv_lhs => rw [← List.take_append_drop k t, TowerProofs.OracleLayers.mle_app, l]
  rw [← mle_m]; exact mle_cg fun y b => by rw [mul_comm _ (G y), ← mle_m]; exact mle_cg fun x a => by rw [e x (l ▸ a) y (by simpa using b), mul_comm]
theorem eqp_app : ∀ {a c : List FF} (b d), a.length = c.length → eqp (a ++ b) (c ++ d) = eqp a c * eqp b d
  | [], [], _, _, _ => (one_mul _).symm
  | _ :: a, _ :: c, b, d, h => by simp only [List.cons_append, eqp, eqp_app b d (Nat.succ.inj h), mul_assoc]
theorem eqp_take : ∀ a b : List FF, eqp (a.take b.length) b = eqp a b
  | [], _ => by simp | _ :: _, [] => rfl | _ :: a, _ :: b => congrArg _ (eqp_take a b)
theorem take1 {l : List FF} {i} (h : i < l.length) : (l.drop i).take 1 = [l.getD i 0] := by simp [List.take_one, h]
theorem eq_bit (x : FF) (r) {c} (h : c < 2) (i) : eqT (x :: r) (c + 2 * i) = eqT [x] c * eqT r i := eqT_cut (x :: r) (k := 1) (by simp) h i
theorem mle_pw : ∀ (r : List FF) (y : FF), mle r (y ^ ·) = ∏ i ∈ range r.length, ((1 + y ^ 2 ^ i) * r.getD i 0 + 1)
  | [], _ => by simp [mle]
  | x :: r, y => by
    rw [ten _ (k := 1) (by simp) (y ^ ·) ((y ^ 2) ^ ·) fun _ _ _ _ => by ring, List.length_cons, prod_range_succ', mul_comm]
    exact congrArg₂ _ ((mle_pw r _).trans (by simp only [← pow_mul, ← pow_succ']; rfl)) (by simp [mle, TowerProofs.fold, CharTwo.sub_eq_add]; ring)
theorem mle_fr (r : List FF) (j) (F : ℕ → FF) : mle (r.map (· ^ 2 ^ j)) (F · ^ 2 ^ j) = mle r F ^ 2 ^ j := by simp only [TowerProofs.mle_eq, TowerProofs.ip, TowerProofs.fr_sum, mul_pow, Fr.eqT_fr, List.length_map]
/-- a product over step, bit and place -/
theorem gate {X κ : List FF} (l : X.length = lt + 15) (m : κ.length = lt + 6) (α β : ℕ → FF) : let P := wf N lt; let Q := (X.drop (lt + 1)).reverse
    mle X (fun y => α (P.gt y / 128 % 8) * β (P.gt y % 64) * eqT κ (P.ey y)) = mle ((Q.drop 7).take 3) α * mle (Q.take 6) β * eqp κ (Q.getD 6 0 :: X.getD lt 0 :: Q.drop 10 ++ X.take lt) := by
  intro P Q; have q : Q.length = 14 := by simp [Q, l]
  obtain _ | ⟨a, _ | ⟨b, κ⟩⟩ := κ; cases m; cases m; replace m : κ.length = lt + 4 := by simpa using m
  rw [ten X (k := lt + 1) (by omega) (eqT (κ.drop 4 ++ [b])) (fun r => (fun r => β (r % 64) * (eqT [a] (r / 64 % 2) * (α (r / 128 % 8) * eqT (κ.take 4) (r / 1024)))) (TowerProofs.IndexMaps.brev 14 r)) fun u c r d => by
      have := (rev14 r (by rwa [l, show lt + 15 - (lt + 1) = 14 by omega] at d)).1; have w : u / 2 ^ lt < 2 := Nat.div_lt_of_lt_mul c
      simp only [P, Wf.gt, Wf.ey, TowerProofs.dm c r]; rw [eq_bit _ _ (by omega), eq_bit _ _ w]; erw [eqT_cut κ (k := 4) (by omega) (by omega)]
      conv_rhs => rw [← Nat.mod_add_div u (2 ^ lt), eqT_cut _ (by simp [m]) (Nat.mod_lt _ (Nat.two_pow_pos _)), List.take_left' (by simp [m]), List.drop_left' (by simp [m])]
      ring, mle_rev (by simp [l]) fun r => β (r % 64) * (eqT [a] (r / 64 % 2) * (α (r / 128 % 8) * eqT (κ.take 4) (r / 1024))), ten Q (k := 6) (by omega) β (fun r => eqT [a] (r % 2) * (α (r / 2 % 8) * eqT (κ.take 4) (r / 16))) fun _ _ _ _ => by congr 4 <;> omega,
    ten (Q.drop 6) (k := 1) (by simp [q]) (eqT [a]) (fun r => α (r % 8) * eqT (κ.take 4) (r / 8)) fun _ _ _ _ => by congr 3 <;> omega, ten (List.drop 1 _) (k := 3) (by simp [q]) α (eqT (κ.take 4)) fun _ _ _ _ => by congr 2 <;> omega,
    take1 (by omega), List.take_add, take1 (by omega), Fr.mle_eqT _ _ (by simp [m, l]), Fr.mle_eqT [a] [Q.getD 6 0] rfl, Fr.mle_eqT _ _ (by simp [m, q]), eqp_app _ _ (by simp [m, l])]
  conv_rhs => rw [← List.take_append_drop 4 κ]
  simp only [List.drop_drop, List.cons_append, eqp, eqp_app (a := κ.take 4) (c := Q.drop 10) _ _ (by simp [m, q])]; ring
theorem dt_R {n a m} (f : ℕ → FF) (h : a + m ≤ n) : ((R n f).drop a).take m = R m fun i => f (a + i) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; rw [add_assoc, R_add, List.drop_left' (len_R ..), take_R _ (by omega)]
theorem sq_at {l : List E} {n} {y : FF} (e : vs ρ l = R n (y ^ 2 ^ ·)) (j a m) (h : j + a + m ≤ n) : vs ρ ((l.drop (j + a)).take m) = (kr (y ^ 2 ^ a) m).map (· ^ 2 ^ j) := by
  rw [vs_take, vs_drop, e, dt_R _ h, kr_R, map_R]; exact R_cg fun i _ => by simp only [← pow_mul, ← pow_add]; congr 2; omega
theorem wp_itk : ∀ n a, Wp ρ B (iter (fun v => do let y ← mulk v.a v.a; pure (k y)) n (k a)) fun l => vs ρ l = R (n + 1) (ek (a.v ρ) ^ 2 ^ ·)
  | 0, _ => .pure (by simp [R])
  | n + 1, a => Wp.bind (Ψ := fun y => ∃ b, y = k b ∧ ek (b.v ρ) = ek (a.v ρ) ^ 2) ((wp_mulk ..).bind fun b e => .pure ⟨b, rfl, e.trans (pow_two _).symm⟩) fun _ ⟨b, x, e⟩ => x ▸ (wp_itk n b).bind fun l u =>
    .pure (by rw [vs_cons, u, e, R_succ (n + 1)]; simp only [← pow_mul, ← pow_succ', ev_k, pow_zero, pow_one])
theorem ek_xp {s} (h : s < 64) (j) : ek (xp s j) = be s ^ 2 ^ j := by rw [xp, ek_kp, ek_two h]
attribute [local irreducible] xp ek be in
theorem wp_omW (b : N.be = be) {th lag x : List E} (e : vs ρ th = R 20 (θ ^ 2 ^ ·)) (l : fn ρ lag = trunc 256 (lcW.lag 8 z)) (n : x.length = lt + 15) (ks γ) :
    Wp ρ B (omW lt th lag x ks γ) fun o => ev ρ o = mle (vs ρ x) ((wf N lt).G (fun a => iK ((gk ks a).v ρ)) θ (ev ρ γ) z) := by
  unfold omW; dsimp only
  have gt := fun κ m => gate (N := N) (X := vs ρ x) (κ := κ) (by simpa using n) m
  rw [← vs_drop, show ∀ l, (vs ρ l).reverse = vs ρ l.reverse from fun _ => List.map_reverse.symm] at gt
  have lq : (x.drop (lt + 1)).reverse.length = 14 := by simp [n]
  generalize (x.drop (lt + 1)).reverse = gq at gt lq; simp only [← fn_vs, fn, ← vs_drop, ← vs_take, ← vs_cons, ← vs_app] at gt
  have lp : (g gq 6 :: g x lt :: gq.drop 10 ++ x.take lt).length = lt + 6 := by simp [n, lq]; omega
  generalize g gq 6 :: g x lt :: gq.drop 10 ++ x.take lt = pt at gt lp
  wp wp_mr 8 fun a _ => wp_itk _ _ with kq, ⟨-, hk⟩
  wp wp_eqT _ (by decide) with ej, ⟨-, hj⟩
  generalize hV : (fun j => (∑ i ∈ range 4, eqT (kr (θ ^ 2 ^ 3) 2) i ^ 2 ^ j * lcW.TH i) * (∑ d ∈ range 256, lcW.lag 8 z d * eqT (kr ((θ ^ 2 ^ 3) ^ 2 ^ 2) 8) d ^ 2 ^ j) * mle (vs ρ x) ((wf N lt).Wt (fun a => iK ((gk ks a).v ρ)) θ · ^ 2 ^ j)) = V
  refine (wp_fl (fun l o => (∀ j ∈ l, j < 8) ∧ l.foldl (fun o j => V j + o * ev ρ γ) (ev ρ o) = ∑ j ∈ range 8, ev ρ γ ^ j * V j) (fun j r o ⟨j8, i⟩ => ?_) _ _ ⟨by decide, by simp [List.range_succ, sum_range_succ]; ring⟩).mono fun o h => ?_; swap
  · rw [show ev ρ o = _ from h.2, ← hV]; unfold Wf.G Gw; rw [mle_s]; exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
  have j7 := j8 j (.head _)
  wp wp_eqT _ (by decide) with u, ⟨-, hu⟩; wp wp_eqT _ (by decide) with ta, ⟨-, ht⟩
  wp wp_mr (Q := fun a y => ev ρ y = eqp ((kr (ek ((gk ks a).v ρ)) (lt + 6)).map (· ^ 2 ^ j)) (vs ρ pt) * eqT (kr θ 3) a ^ 2 ^ j) 8 (fun a c => (wp_prod _).mono fun y w => by
    have := sq_at (hk [] a c) j 0 (lt + 6) (by omega); have t := sq_at e j 0 3 (by omega); rw [add_zero, pow_zero, pow_one] at this t
    rw [w, vs_app, List.prod_append, ← this, vs_take, ← lp, ← len_vs (ρ := ρ), eqp_take, eqp_zip, Fr.eqT_fr, ← t, vs_cons, ← fn.eq_1, hu, trunc, if_pos c, List.zipWith_comm]
    simp only [vs, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right, ev_add, ev_O, List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_comm, add_left_comm]) with f, ⟨-, hf⟩
  wp wp_dot0 _ with a, ha; wp wp_mle .. with c, hc; wp wp_prod _ with v, hv
  refine (wp_dot0 _).mono fun y w => ⟨fun j m => j8 j (.tail _ m), .trans (congrArg (List.foldl _ · r) ?_) i⟩
  have w1 : mle (vs ρ x) ((wf N lt).Wt (fun a => iK ((gk ks a).v ρ)) θ · ^ 2 ^ j) = (∑ a ∈ range 8, fn ρ f a * mle (vs ρ ((gq.drop 7).take 3)) (cm be a · ^ 2 ^ j)) * mle (vs ρ (gq.take 6)) (be · ^ 2 ^ j) := by
    simp only [Wf.Wt, TowerProofs.fr_sum, mul_pow, b, Fr.eqT_fr j (kr (algebraMap _ _ _) _)]; rw [mle_s, sum_mul]; refine sum_congr rfl fun a m => ?_
    have m := mem_range.1 m
    rw [gt _ (by simp [TowerProofs.OracleLayers.kr_len]) (cm be a · ^ 2 ^ j) (be · ^ 2 ^ j), show fn ρ f a = _ from hf Z a m, Fin.val_ofNat, Nat.mod_eq_of_lt m, io_eq]; ring
  have w2 : mle (vs ρ (gq.take 6)) (be · ^ 2 ^ j) = (vs ρ (R 6 fun i => (g gq i).sc (1 ^^^ xp (2 ^ i) j) + O)).prod := by
    have t : ∀ s, be s ^ 2 ^ j = (be 1 ^ 2 ^ j) ^ s := fun s => by unfold be; ring
    rw [funext t, mle_pw, vs, vs, map_R, prod_R, show ((gq.take 6).map (ev ρ)).length = 6 by simp [lq]]; refine prod_congr rfl fun i m => ?_
    have m := mem_range.1 m
    rw [ev_add, ev_O, ev_sc, TowerProofs.HiddenFolds.ek_xor, ek_xp (Nat.pow_lt_pow_right one_lt_two m), ← t, ← vs, ← fn_vs, fn_take, trunc, if_pos m, show ek 1 = 1 from TowerProofs.HiddenFolds.ek_1]; rfl
  have w3 : ∑ d ∈ range 256, lcW.lag 8 z d * eqT (kr ((θ ^ 2 ^ 3) ^ 2 ^ 2) 8) d ^ 2 ^ j = ev ρ c := by
    rw [hc, l, sq_at e j 5 8 (by omega), mle_dot _ (by simp [TowerProofs.OracleLayers.kr_len]), ← pow_mul, ← pow_add]; simp only [Fr.eqT_fr, mul_comm]
  rw [w, ← hV]; dsimp only; rw [w1, w2, w3]
  simp only [dv_cons, dv_nil, hv, vs_cons, List.prod_cons, ha, dv_R, ev_add, ev_sc, ← fn.eq_1, ht, hj, sq_at e j 3 2 (by omega), Fr.eqT_fr, TowerProofs.mle_eq, TowerProofs.ip, show (vs ρ ((gq.drop 7).take 3)).length = 3 by simp [lq]]
  generalize (vs ρ (R 6 _)).prod = p, vs ρ ((gq.drop 7).take 3) = S, (kr (θ ^ 2 ^ 3) 2).map (· ^ 2 ^ j) = U
  simp [sum_range_succ, cm, trunc, ek_xp, lcW, show thK = thW from rfl]; ring
/-- words and blocks under the ring switch -/
theorem blkw {X L Y : List FF} (x : X.length = lt + 15) (l : L.length = 8) (y : Y.length = lt + 19) : mle Y (fun i => eqT L (i % 2 ^ 8) * (wf N lt).ω z X (i / 2 ^ 8)) =
    eqp (L ++ X.getD lt 0 :: X.take lt) (Y.take 9 ++ Y.drop 19) * (mle [Y.getD 10 0, Y.getD 11 0] lcW.RV * mle (Y.getD 9 0 :: (Y.drop 12).take 7) (trunc 256 (lcW.lag 8 z))) := by
  rw [ten Y (k := 8) (by omega) (eqT L) ((wf N lt).ω z X) fun a c b _ => by rw [(TowerProofs.dm c b).1, (TowerProofs.dm c b).2], Fr.mle_eqT _ _ (by simp [l, y]), List.take_add (i := 8) (j := 1), List.append_assoc, eqp_app _ _ (by simp [l, y]), mul_assoc]
  have d : ∀ i, Y.getD (8 + i) 0 = (Y.drop 8).getD i 0 := fun i => by simp
  rw [d 1, d 2, d 3, ← List.drop_drop (i := 4) (j := 8), ← List.drop_drop (i := 11) (j := 8)]; congr 1
  replace y : (Y.drop 8).length = lt + 11 := by simp [y]
  generalize Y.drop 8 = Y at y; obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, Y⟩⟩⟩⟩ := Y <;> simp only [List.length_cons, List.length_nil] at y <;> try omega
  have e : eqp (X.getD lt 0 :: X.take lt) (a :: Y.drop 7) = mle (Y.drop 7 ++ [a]) (eqT (X.take (lt + 1))) := by
    rw [Fr.mle_eqT _ _ (by simp; omega), List.take_add, take1 (by omega), eqp_app _ _ (by simp; omega)]; simp only [eqp]; ring
  refine .trans ?_ (congrArg (· * _) e.symm)
  show _ = _ * (mle [c, d] _ * mle (b :: Y.take 7) _)
  rw [mle_dot _ (by rw [show (b :: Y.take 7).length = 8 by simp; omega]; decide), TowerProofs.mle_eq, TowerProofs.ip, sum_congr rfl fun _ _ => mul_comm _ _, ← TowerProofs.dot, Wf.ω, TowerProofs.dot_push, sum_product, mul_comm, mul_comm (mle _ _), mul_assoc, sum_mul]
  refine sum_congr rfl fun p m => ?_
  rw [sum_product, TowerProofs.mle_eq, TowerProofs.ip, sum_mul, mul_sum]; refine sum_congr rfl fun i n => ?_
  rw [TowerProofs.mle_eq, TowerProofs.ip, show (Y.drop 7 ++ [a]).length = lt + 1 by simp; omega, mul_sum, mul_sum]; refine sum_congr rfl fun u v => ?_
  have := mem_range.1 m; have : i < 4 := mem_range.1 n; have t := Nat.mod_lt u (Nat.two_pow_pos lt); have w : u / 2 ^ lt < 2 := Nat.div_lt_of_lt_mul (mem_range.1 v)
  rw [Option.elim_some, trunc, if_pos (by simp only [List.length_cons, y, pow_add, Wf.bo, bk]; omega)]
  simp only [Wf.bo, bk]; rw [eq_bit _ _ w, eq_bit _ _ (by omega)]; erw [eqT_cut (c :: d :: Y) (k := 2) (by simp) this, eqT_cut Y (k := 7) (by omega) (by omega)]
  conv_rhs => rw [show eqT (Y.drop 7 ++ [a]) u = _ by rw [← Nat.mod_add_div u (2 ^ lt), eqT_cut _ (by simp; omega) t, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)], show eqT (b :: _) p = _ by rw [← Nat.mod_add_div p 2, eq_bit _ _ (by omega)]]
  simp only [List.take]; ring
variable {f : Fv} (h : FvOk ρ N lt f) {rw : List E} (l : rw.length = lt + 19)
include h l
theorem wp_rgW : ∀ n ≤ 64, ∀ y a, List.length y = lt + 19 → Wp ρ B (rgW lt f rw n y a) fun c => (0 < n → (vs ρ y).map (· ^ 2 ^ min n 63) = vs ρ rw) ∧
    ev ρ c = ev ρ a ^ 2 ^ n + ∑ j ∈ range n, mle (vs ρ rw) fun i => ((if j < 32 then ev ρ f.g0 else ev ρ f.g1) * (eqT (vs ρ f.rl) (i % 2 ^ 8) * (wf N lt).ω (ev ρ f.z) (vs ρ f.x) (i / 2 ^ 8))) ^ 2 ^ j
  | 0, _, _, _, _ => .pure ⟨nofun, by simp⟩
  | j + 1, m, y, a, n => by
    refine Wp.bind (Ψ := fun u => u.length = lt + 19 ∧ (j = 0 → u = rw) ∧ ((vs ρ u).map (· ^ 2 ^ j) = vs ρ rw → (vs ρ y).map (· ^ 2 ^ min (j + 1) 63) = vs ρ rw)) (.ite (fun e => (wp_mr _ fun i _ => wp_is ..).bind fun _ q => .pure ⟨l, fun _ => rfl, fun _ => ?_⟩)
      fun e => .ite (fun c => (wp_mp (Q := fun x y => ev ρ y = ev ρ x ^ 2) _ fun x _ => (wp_mul x x).mono fun _ e => e.trans (pow_two _).symm).mono fun u q => ⟨q.length_eq.symm.trans n, fun c => (e c).elim, Eq.trans ?_⟩) fun c => .pure ⟨n, fun c => (e c).elim, by rw [show min (j + 1) 63 = j by omega]; exact id⟩) fun u ⟨u1, u2, u3⟩ => ?_
    · rw [e, vs_eq, vs_eq rw, map_R, n, ← l]; exact R_cg fun i c => by simpa [fn, pow_two] using q.2 () i c
    · rw [show min (j + 1) 63 = j + 1 by omega]; clear n; induction q with | nil => rfl | cons a _ i => simp only [vs_cons, List.map_cons, i, a, ← pow_mul, ← pow_succ']
    wp wp_mad .. with p, e1; wp wp_mle .. with q, e2; wp wp_prod _ with r, e3; wp wp_dot0 _ with c, e4
    refine (wp_rgW j (by omega) u c u1).mono fun d ⟨d1, d2⟩ => ?_
    have t : (vs ρ u).map (· ^ 2 ^ j) = vs ρ rw := by
      rcases Nat.eq_zero_or_pos j with e | e; simp [u2 e, e]
      rw [← d1 e, min_eq_left (by omega)]
    refine ⟨fun _ => u3 t, ?_⟩
    rw [d2, sum_range_succ, e4]; conv_rhs => rw [add_comm (Finset.sum ..), ← add_assoc]; enter [1, 2]; rw [← t, mle_fr, mle_m, blkw (by simp [h.x]) (by simp [h.rl]) (by simp [u1])]
    have x : (f.rl ++ g f.x lt :: f.x.take lt).length = (u.take 9 ++ u.drop 19).length := by simp [h.x, h.rl, u1]; omega
    rw [vs_app, List.prod_append, eqPad_prod x.le, Fr.mle_eqT _ _ (by simpa only [len_vs] using x)] at e3
    rw [pow_succ' 2 j, pow_mul, ← add_pow_char_pow]; refine congrArg (· ^ 2 ^ j + _) ?_
    simp only [dv_cons, dv_nil, e3, e2, e1, h.lag, vs_app, vs_cons, vs_nil, vs_take, vs_drop, List.prod_cons, List.prod_nil, ← fn_vs, ← fn.eq_1, apply_ite (ev ρ), ev_add, ev_k, ev_sc, v_cs, TowerProofs.HiddenFolds.ek_xor]
    rw [show ∀ x y : FF, mle [x, y] lcW.RV = y * (ek (rvW 0) + (ek (rvW 0) + ek (rvW 1)) * x + (ek (rvW 2) + (ek (rvW 2) + ek (rvW 3)) * x)) + (ek (rvW 0) + (ek (rvW 0) + ek (rvW 1)) * x) from fun x y => by
      simp only [mle, TowerProofs.folds, List.foldl, TowerProofs.fold, CharTwo.sub_eq_add, lcW, show rvK = rvW from rfl]; ring]; ring
theorem wp_weightW (v2) : Wp ρ B (weightW lt f rw v2) fun a => V2W ρ N lt f rw v2 → ev ρ a = mle (vs ρ rw) (tabW ρ N lt f) := by
  have p : 21 < 2 ^ (lt + 19 - 3) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos (show 5 ≤ _ by omega))
  unfold weightW
  wp wp_prod _ with y1, e1; wp wp_eqAt _ (by rwa [List.length_drop, l]) with y2, e2; wp wp_mul .. with y3, e3; wp wp_mad .. with y4, e4; wp wp_mul .. with y5, e5
  wp wp_mp _ fun _ _ => wp_any _ with y, n
  wp wp_rgW h l 64 le_rfl y Z (n.length_eq.symm.trans l) with c, ⟨-, e6⟩
  refine .pure fun v => ?_
  have x1 : ev ρ y1 = eqp ((vs ρ f.xz).take 3) ((vs ρ rw).take 3) := by
    rw [e1, eqPad_eq, eqp_zip, ← vs_take, ← vs_take, vs_eq, vs_eq, show (rw.take 3).length = (f.xz.take 3).length by simp [l, h.xz], zw_R]; simp only [add_right_comm]
  have sm : ∀ G : ℕ → ℕ → FF, mle (vs ρ rw) (fun y => ∑ j ∈ range 64, G j y) = ∑ j ∈ range 64, mle (vs ρ rw) (G j) := fun G => by simpa using mle_s (range 64) 1 G _
  unfold tabW Wf.Ag
  rw [ev_add, e6, e5, e4, e3, x1, e2, v, h.a8, h.s0, vs_drop rw, ← Fr.mle_blk _ _ (by simp [h.xz]) (by simp [l]) (by rwa [len_vs, l]), mle_a, mle_m, mle_a, mle_m, ev_Z, zero_pow (by positivity), zero_add, sm, mul_comm, mul_comm _ (_ ^ 8), add_comm (_ ^ 8 * _)]
  refine congrArg (fun F => _ * (_ + _ * mle (vs ρ rw) F) + _) (funext fun Y => .symm ?_)
  split
  · rw [sum_eq_single (Y % 2 ^ 3) (fun j m n => if_neg (by have := mem_range.1 m; omega)) fun n => absurd (mem_range.2 (by omega)) n, if_pos (by omega)]
  · exact sum_eq_zero fun j m => if_neg (by have := mem_range.1 m; omega)
#print axioms wp_hfold
#print axioms wp_lag
#print axioms wp_omW
#print axioms wp_weightW
end RecursiveVerifier.NodeText
