import TowerZeroKnowledge.PaddedRoundProver
/-! The prover of the masked seal from the first stage to the ring switch. B = bits of the clients' units, C = bits of the whole table. -/
open Finset Classical
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier.Vs
open IndexMaps VP VO Vk Cx Fmt AP
attribute [local irreducible] instFintypeQ
/-- what the end batching leaves: value, coins, the two client points and coefficients -/
structure FO where
  (v : PX) (xr c c' : List Q) (c0 c1 : Q)
variable (s : Vs) (B C : T2 Q) (d : ℕ → Q)
noncomputable def headA (x : ℕ → Q) (y : List Q) : AP (List Q × En × PX) := let k := s.k; let g := k.f.gg; let az := k.P.az.toArray; let fa := k.P.fx.toArray; let nf := k.P.fx.length; let nu := monA (y.drop (g + 3)); let n := k.P.w.size; let na := k.P.az.length
  (stA d k (fun c => s.liv (k.unp c)) (n + nf) (fun l j t => s.lv (k.nat j) * k.tabl (s.ln B (k.nat j)) (pubK x (k.ni * k.nat j)) l t) k.DM (y.take (g + 3)) (acc (n + nf) ((List.range (na + nf)).map fun i => (if i < na then az.getD i 0 else n + (i - na), gd nu i))) ⟨0, 0, []⟩).bind fun o =>
  let p := k.pullA (k.cov 0 0).toList (0, o.2.1); let e := eqA o.1; let pm := tb (4 * k.ni) fun t => sm e.size fun j => if k.nat j / 2 ^ 7 < s.blk then gd e j * SlotProgramsModel.q2 (pubK x (k.ni * k.nat j) t) 0 else 0
  .ret (k.unp o.1, s.ents (k.ord.map (gd p.2)) ((R k.fx.size).map fun i => gd o.2.1 (n + i)),
    o.2.2.ad ((p.1 + sm nf fun i => (fa.getD i ([], [], 0)).2.2 * gd o.2.1 (n + i)) * s.liv (k.unp o.1) + ls k.ord fun i => match k.P.w[i]? with | some (KeccakPrograms.Wire.pub t) => gd p.2 i * gd pm t | _ => 0))
noncomputable def frA (c : List Q) (E : En) (v : PX) : AP FO := let n := 1600 * s.k.f.neu
  .rcv 1 (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * mle c fun J => ∑ z ∈ range 64, s.mp x.2.1 z * (s.lv J * bt (s.inL B J (x.2.2 / 2)) z)).sum + d (v.j + i)) fun v1 =>
  (qrA d (fun n rs => ∑ i : Fin E.length, TowerProofs.ip n (folds rs fun t => if E[i.1].2.2 / 50 = t then (if E[i.1].2.2 % 2 = 1 then E[i.1].1 else 0) else 0)
    (folds rs fun t => mle c fun J => ∑ z ∈ range 64, s.mp E[i.1].2.1 z * s.XJ B 24 (J + 2 ^ s.LN * t) (z + 64 * (E[i.1].2.2 / 2 % 25)))) (s.k.LC + 6) [] (v.tk 1 (v1 0))).bind fun b =>
  (layA d (fun c => s.liv ((IndexMaps.pick 0 c s.sY).take s.LN) * s.prX c) (fun l I => s.XJ B l (gath s.sY I)) 24 (IndexMaps.pick 0 (c ++ b.1) s.sX) (s.mkU E (eqA b.1)) b.2).bind fun y => .ch 0 fun mu =>
  let p := IndexMaps.pick 0 y.1 s.sY; let e := eqA (p.drop s.LN); let U := y.2.1
  (qrA d (fun m rs => ∑ b : Bool, TowerProofs.ip m (folds rs fun i => cond b (fun j => mu * ∑ i ∈ range n, eqT (p.drop s.LN) (i / 25) * if s.PS i = some (j / 64) then gd U (64 * (i % 25) + j % 64) else 0)
      (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * if s.PS (x.2.2 / 2) = some (i / 64) then s.mp x.2.1 (i % 64) else 0).sum) (gath s.κ i)) (folds rs fun i => mle (cond b (p.take s.LN) c) (s.WJ B · (gath s.κ i))))
    (s.PB + 6) [] ((((y.2.2.ad (s.liv (p.take s.LN) * sm n fun i => gd e (i / 25) * s.kb i fun z => gd U (64 * (i % 25) + z))).sc mu).on v.j 1).ad (v1 0 + s.liv c * ls E fun x => if x.2.2 % 2 = 0 then x.1 * s.kb (x.2.2 / 2) (s.mp x.2.1) else 0))).bind fun xi =>
  let xr := IndexMaps.pick 0 xi.1 s.κ; let ez := eqA (xr.take 6); let ep := eqA (xr.drop 6); let dm := tb s.nm fun m => sm 64 fun z => gd ez z * s.mp m z; let du := tb 25 fun l => sm 64 fun z => gd ez z * gd U (64 * l + z)
  .ret ⟨xi.2, xr, c, p.take s.LN, ls E fun x => if x.2.2 % 2 = 0 then x.1 * ((s.PS (x.2.2 / 2)).elim 0 (gd ep) * gd dm x.2.1) else 0, mu * sm n fun i => gd e (i / 25) * ((s.PS i).elim 0 (gd ep) * gd du (i % 25))⟩
noncomputable def hfA (x : ℕ → Q) (y : List Q) : AP FO := (s.headA B d x y).bind fun g => s.frA B d g.1 g.2.1 g.2.2
variable (o : FO)
def cls (n3 : Q) : List (List Q × Array Q) := [(s.pu o.xr o.c, s.hM n3 o.c0 (s.hj o.xr o.c)), (s.pu o.xr o.c', s.hM 0 o.c1 (s.hj o.xr o.c'))]
/-- the weight of symbol i in the ring words; the fold of the ring unit; the ring words -/
def XM (t : List (List Q × Array Q)) (i : ℕ) : Q := (t.map (s.Wg · i)).sum
def YR : Q := ∑ e ∈ range 32, eqT ((s.pt o.xr o.c).take 5) e * ∑ x ∈ range (2 ^ s.ub), eqT (s.pu o.xr o.c) x * C (x + 2 ^ s.ub * (s.MU - 1)) e
def SR (t : List (List Q × Array Q)) (e : ℕ) : Q := TowerProofs.ip (s.k.f.LN + 16) (s.XM t) (C · e)
def res (a n3 : Q) (w : ℕ → Q) (sg : Array Q) : ResM := let ec := eqA ((s.pt o.xr o.c).take 5); let TF := tb 32 s.k.f.TF
  ⟨(((o.v.tk n3 a).ad (sm 32 fun i => gd ec i * w i)).sc (gd sg 32)).ad (sm 32 fun j => gd sg j * sm 32 fun i => gd TF i * sq j (w i)), sg, s.cls o n3⟩
def enA : AP ResM := .rcv 1 (fun i => s.YR C o + d (o.v.j + i)) fun a => .ch 0 fun n3 => .rcv 32 (s.SR C (s.cls o n3)) fun w => .chv 33 fun sg => .ret (s.res o (a 0) n3 w (Array.ofFn sg))
attribute [local irreducible] stA qrA layA Vk.stM qrM layM sm ls VP.tb eqA acc IndexMaps.pick in
theorem hf_tri (x y) : ∃ V, Tri V (fun B d => s.hfA B d x y) 0 0 (·.v.j) ∧ ∀ C d, (V.bind fun o => er (s.enA C d o)) = (s.headY x y).bind fun g => s.backM g.1 g.2.1 g.2.2 := by
  refine ⟨_, .bind (nx := (·.2.2.j)) (.bind (st_tri ..) le_rfl fun _ => .ret rfl) le_rfl fun g => .pad 1 le_rfl (Nat.zero_le _) (fun _ _ _ _ _ _ => by simp only [CharTwo.add_cancel_right]) (by omega) fun _ =>
    .bind (qr_tri ..) (Nat.zero_le _) fun _ => .bind (lay_tri ..) (Nat.zero_le _) fun _ => .ch fun _ => .bind (qr_tri ..) (Nat.zero_le _) fun _ => .ret rfl, fun C d => ?_⟩
  simp only [headY, backM, VP.assoc, VP.bind]; rfl
/-- the truth at the end of the batching -/
def tru : Q := let S := fun c => ∑ e ∈ range 32, eqT ((s.pt o.xr o.c).take 5) e * ∑ y ∈ range (s.blk * s.NU), gd (s.hj o.xr c) y * ∑ x ∈ range (2 ^ s.ub), eqT (s.pu o.xr c) x * B (x + 2 ^ s.ub * y) e
  o.c1 * S o.c' + o.c0 * S o.c
variable {s B C o} (h : s.NumJ)
include h
set_option maxHeartbeats 400000 in
attribute [local irreducible] qrA layA in
theorem fr_cmp {A : T2 Q} (eB : B = fun i => A (s.ix i)) (hB : ∀ i c, Bit (B i c)) (hP : ∀ i, ∀ p ∈ s.PS i, p < 2 ^ s.PB)
    {E : En} (hE : ∀ x ∈ E, x.2.1 < s.nm ∧ x.2.2 / 50 < 2 ^ (s.k.LC + 6)) {c} {v : PX} (l : c.length = s.LN) (n : v.ev d = mle c fun J => (E.map fun x => x.1 * ∑ z ∈ range 64, s.mp x.2.1 z * (s.lv J * bt (s.ln B J x.2.2) z)).sum) :
    Cmp (fun o => o.v.ev d = s.tru A o) (s.frA B d c E v) := fun m hv => by
  obtain ⟨⟨p1, p2, -⟩, n1, n2, -, -, -, -, n7⟩ := id h
  have pκ : s.κ.Perm (List.range (s.PB + 6)) := by rw [add_comm, List.range_add, ← List.range'_eq_map_range]; exact (List.reverse_perm _).append (List.reverse_perm _)
  have lσ : s.sY.length = s.LN + (s.k.LC + 6) := by simpa using p1.length_eq
  have pm : ∀ ρ : List Q, ρ.length = s.LN + (s.k.LC + 6) → ∀ Y, (mle ρ fun I => Y (gath s.sY I)) = mle (IndexMaps.pick 0 ρ s.sY) Y := fun ρ e => mle_perm (e ▸ p1)
  replace hv := hv 0 one_pos; dsimp only at hv ⊢; generalize m 0 = w1 at hv ⊢; rw [add_zero] at hv
  refine Cmp.bind (φ := fun b => b.1.length = s.k.LC + 6 ∧ b.2.ev d = mle (c ++ b.1) fun m => ∑ x ∈ range 1600, gd (s.mkU E (eqA b.1)) x * s.XJ B 24 m x) ?_ fun b y =>
    Cmp.bind (φ := fun o => o.2.2.ev d = mle (IndexMaps.pick 0 o.1 s.sY) fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.XJ B 0 m x) ?_ fun o y mu => ?_
  · refine (qr_cmp d (univ : Finset (Fin E.length)) _ _ _ _ _ ?_).mono fun b z => ⟨by simpa using z.1, z.2.trans (Eq.symm ?_)⟩
    · rw [PX.ev_tk, one_mul, hv, CharTwo.add_cancel_right, n, Vk.mle_ls, ← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [folds_nil, TowerProofs.ip, ite_mul, zero_mul, sum_ite_eq, mem_range, (hE _ (List.getElem_mem i.2)).2, if_true, mle_cmul, ln, st_24]
      rcases Nat.mod_two_eq_zero_or_one E[i.1].2.2 with u | u <;> simp only [u, if_true, zero_ne_one, one_ne_zero, if_false, zero_add, add_zero, CharTwo.add_self_eq_zero]
      exact congrArg _ (mle_congr fun J a => sum_congr rfl fun z b => by rw [XJ, (dm (l ▸ a) _).1, (dm (l ▸ a) _).2, (dm (mem_range.mp b) _).1, (dm (mem_range.mp b) _).2]; split <;> simp [bt, toK])
    · rw [mle_sum, mkU_dot fun x m => (hE x m).1, ← Fin.sum_univ_fun_getElem]
      refine sum_congr rfl fun i _ => congrArg₂ _ ?_ (by simp only [mle_sum, mle_app, l])
      have := (hE _ (List.getElem_mem i.2)).2
      simp only [mle_eq, TowerProofs.ip, z.1, List.length_nil, zero_add, mul_ite, mul_zero, zero_mul, sum_ite_eq, mem_range, this, if_true, gd_eq, mul_comm]
  · have lp : (IndexMaps.pick 0 (c ++ b.1) s.sX).length = s.LN + (s.k.LC + 6) := by simpa [IndexMaps.pick, sY] using lσ
    refine (lay_cmp d (X := fun l I => s.XJ B l (gath s.sY I)) (lv := fun I => s.lv (gath s.sY I % 2 ^ s.LN) * if gath s.sY I / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0) (fun ρ e => ?_) 24 (fun k a I => XJ_step k a _) _ _ _ lp (y.2.trans (Eq.symm ?_))).mono
      fun o z => pm _ z.1 (fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.XJ B 0 m x) ▸ z.2
    · have lq : (IndexMaps.pick 0 ρ s.sY).length = s.LN + (s.k.LC + 6) := by simpa [IndexMaps.pick] using lσ
      rw [pm ρ e fun m => s.lv (m % 2 ^ s.LN) * if m / 2 ^ s.LN / 64 < s.k.f.neu then 1 else 0, mle_prod _ (show s.LN ≤ _ by omega) s.lv fun t => if t / 64 < s.k.f.neu then 1 else 0, liv_eq h (List.length_take_of_le (by omega)), prX, ← List.drop_drop]
      exact congrArg _ (pre_lt (a := 6) (by rw [List.length_drop]; omega) (by rwa [List.length_drop, lq, show s.LN + (s.k.LC + 6) - s.LN - 6 = s.k.LC by omega])).symm
    · rw [pm _ lp fun m => ∑ x ∈ range 1600, gd (s.mkU E (eqA b.1)) x * s.XJ B 24 m x]; congr
      conv_rhs => rw [← pick_id (c ++ b.1), List.length_append, l, y.1, ← p2]
      simp only [IndexMaps.pick, List.length_map, List.map_map] at lp ⊢
      exact List.map_congr_left fun t u => by have := List.mem_range.mp (p1.mem_iff.mp u); simp [lp, this]
  clear n; dsimp only; generalize hp : IndexMaps.pick 0 o.1 s.sY = p at y ⊢
  have lp : p.length = s.LN + (s.k.LC + 6) := by simpa [← hp, IndexMaps.pick] using lσ
  have l1 : (p.take s.LN).length = s.LN := List.length_take_of_le (by omega)
  have t2 : (mle p fun m => ∑ x ∈ range 1600, gd o.2.1 x * s.XJ B 0 m x) = ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * (s.lv J * bt (s.inL B J i) z) := by
    rw [mle_sp p (show s.LN ≤ _ by omega), mle_congr (g := fun t => if t < 64 * s.k.f.neu then ∑ i ∈ range 25, 1 * mle (p.take s.LN) fun J => ∑ z ∈ range 64, gd o.2.1 (64 * i + z) * (s.lv J * bt (s.inL B J (i + 25 * t)) z) else 0) fun t _ => by
      rw [mle_congr fun J a => by simp only [XJ, dm (l1 ▸ a), show t / 64 < s.k.f.neu ↔ t < 64 * s.k.f.neu by omega]; rfl]; split; swap; simp [mle_c]
      rw [← mle_sum]; congr; funext J; rw [sum_split 64 25]
      exact sum_congr rfl fun i a => by rw [one_mul]; exact sum_congr rfl fun z b => by rw [(dm (mem_range.mp b) i).1, (dm (mem_range.mp b) i).2, add_comm z, add_comm i]; exact congrArg (fun y => _ * (_ * bt y z)) (KeccakPerm.gm (fun i => s.inL B J (25 * t + i)) (mem_range.mp a)),
      mle_lt (by rw [List.length_drop, lp, Nat.add_sub_cancel_left, pow_add]; omega), show 1600 * s.k.f.neu = 25 * (64 * s.k.f.neu) by omega, sum_split 25]
    exact sum_congr rfl fun t _ => by rw [mul_sum]; exact sum_congr rfl fun i a => by rw [(dm (mem_range.mp a) t).1, (dm (mem_range.mp a) t).2, one_mul]
  rw [t2] at y
  have a0 : ∀ F, TowerProofs.ip (s.PB + 6) (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * if s.PS (x.2.2 / 2) = some (i / 64) then s.mp x.2.1 (i % 64) else 0).sum) F =
      (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * (s.PS (x.2.2 / 2)).elim 0 fun p => ∑ z ∈ range 64, s.mp x.2.1 z * F (z + 64 * p)).sum := fun F => by
    simp only [← pw_dot (hP _), TowerProofs.ip, ← List.sum_map_mul_right, Vk.ls_comm, mul_sum, mul_assoc]
  have a1 : ∀ F, TowerProofs.ip (s.PB + 6) (fun j => mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * if s.PS i = some (j / 64) then gd o.2.1 (64 * (i % 25) + j % 64) else 0) F =
      mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * (s.PS i).elim 0 fun q => ∑ z ∈ range 64, gd o.2.1 (64 * (i % 25) + z) * F (z + 64 * q) := fun F => by
    simp only [← pw_dot (hP _) fun z => gd o.2.1 (64 * (_ % 25) + z), TowerProofs.ip, mul_sum, sum_mul, mul_assoc]; exact sum_comm
  generalize (fun i => (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * if s.PS (x.2.2 / 2) = some (i / 64) then s.mp x.2.1 (i % 64) else 0).sum) = A0 at a0 ⊢
  generalize (fun j => mu * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * if s.PS i = some (j / 64) then gd o.2.1 (64 * (i % 25) + j % 64) else 0) = A1 at a1 ⊢
  refine (qr_cmp d univ (fun (b : Bool) i => cond b A1 A0 (gath s.κ i)) (fun b i => mle (cond b (p.take s.LN) c) (s.WJ B · (gath s.κ i))) _ _ _ ?_).bind fun xi z => ?_
  · have br := fun A S : ℕ → Q => sum_gath pκ fun i => A i * S i
    simp only [Fintype.sum_bool, folds_nil, cond, TowerProofs.ip] at a0 a1 ⊢
    rw [br A0 fun i => mle c (s.WJ B · i), br A1 fun i => mle (p.take s.LN) (s.WJ B · i)]
    simp only [a0, a1, ls_eq, VP.sm_eq, gd_eq, ← ite_zero_mul, PX.ev_ad, PX.ev_on, PX.ev_sc, y, hv]
    simp only [laneJ hB, mul_add, sum_add_distrib, List.sum_map_add, ← liv_eq h l, ← liv_eq h l1, mul_left_comm _ (s.liv _), List.sum_map_mul_left, ← mul_sum]
    linear_combination (d v.j + s.liv c * (E.map fun x => (if x.2.2 % 2 = 0 then x.1 else 0) * s.kb (x.2.2 / 2) (s.mp x.2.1)).sum + mu * s.liv (p.take s.LN) * ∑ i ∈ range (1600 * s.k.f.neu), eqT (p.drop s.LN) (i / 25) * s.kb i fun z => gd o.2.1 (64 * (i % 25) + z)) * two0 (K := Q)
  have lx : (IndexMaps.pick 0 xi.1 s.κ).length = s.PB + 6 := by simpa [IndexMaps.pick] using pκ.length_eq
  have rv := mle_perm (τ := s.κ) (P := xi.1) (by rw [z.1]; simpa using pκ)
  have z2 := z.2
  simp only [Fintype.sum_bool, cond, rv] at z2
  rw [rv fun i => mle c (s.WJ B · i), rv fun i => mle (p.take s.LN) (s.WJ B · i)] at z2
  generalize IndexMaps.pick 0 xi.1 s.κ = xr at *
  have ev : ∀ (A : ℕ → Q), mle xr A = TowerProofs.ip (s.PB + 6) A fun i => eqT (xr.drop 6) (i / 64) * eqT (xr.take 6) (i % 64) := fun A => by
    have := fun i => eqT_app (xr.take 6) (xr.drop 6) i
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at this
    rw [mle_eq, lx]; exact sum_congr rfl fun i _ => by rw [this]; ring
  have el : ∀ (o : Option ℕ) (g : ℕ → Q), (o.elim 0 fun q => ∑ z ∈ range 64, g z * (eqT (xr.drop 6) ((z + 64 * q) / 64) * eqT (xr.take 6) ((z + 64 * q) % 64))) = o.elim 0 (gd (eqA (xr.drop 6))) * sm 64 fun z => gd (eqA (xr.take 6)) z * g z := fun o g => by
    cases o; simp; simp only [Option.elim_some, VP.sm_eq, gd_eq, mul_sum]; exact sum_congr rfl fun z m => by rw [(dm (mem_range.mp m) _).1, (dm (mem_range.mp m) _).2]; ring
  rw [SJ_split h eB lx l, SJ_split h eB lx l1, show (s.pt xr (p.take s.LN)).take 5 = (s.pt xr c).take 5 by simp [pt, τ, IndexMaps.pick, List.getElem?_append_left, show ∀ i < 11, i < min (11 + s.hb) xr.length by omega], ev A0, ev A1, a0, a1] at z2
  simp only [el] at z2
  generalize h0 : ls E _ = c0; generalize h1 : mu * sm _ _ = c1
  rwa [show (List.map _ E).sum = c0 by rw [← h0, ls_eq]; exact congrArg _ (List.map_congr_left fun x m => by rw [gd_mk, if_pos (hE x m).1, ite_zero_mul]),
    show mu * ∑ _ ∈ _, _ = c1 by rw [← h1, VP.sm_eq]; exact congrArg _ (sum_congr rfl fun i _ => by rw [gd_mk, if_pos (by omega), gd_eq])] at z2
/-- the symbols of a table of bits -/
def sy (C : T2 Q) (i : ℕ) : Q := ∑ c ∈ range 32, tfQ c * C i c
theorem en_cmp (hT : ∀ i < 32, s.k.f.TF i = tfQ i) (hC : ∀ i c, Bit (C i c)) (z : o.v.ev d = s.tru (fun i => C (2 ^ s.ub * s.MU + i)) o) : Cmp (fun r => r.v.ev d = TowerProofs.ip (s.k.f.LN + 16) (s.AwM r) (sy C)) (s.enA C d o) := fun a ea n3 w ew sg => by
  have a0 := hM_sum h o.xr o.c n3 o.c0; have a1 := hM_sum h o.xr o.c' 0 o.c1
  have y : (o.v.tk n3 (a 0)).ev d = sm 32 fun i => gd (eqA ((s.pt o.xr o.c).take 5)) i * w i := by
    rw [PX.ev_tk, ea 0 one_pos, z, VP.sm_eq, sum_congr rfl fun i m => by rw [ew i (mem_range.1 m), gd_eq]]
    simp only [SR, XM, cls, tru, YR, TowerProofs.ip, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_mul, sum_add_distrib, a0, a1, mul_add (eqT _ _), zero_mul, add_zero, mul_left_comm _ o.c0, mul_left_comm _ o.c1, mul_left_comm _ n3, ← mul_sum, CharTwo.add_cancel_right]; ring
  simp only [Cmp, res, PX.ev_ad, PX.ev_sc, y, CharTwo.add_self_eq_zero, mul_zero, zero_add, TowerProofs.ip, AwM, cls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← sum_add_distrib, ← mul_add, ← add_pow_char_pow, sum_mul]
  rw [sum_comm (t := range 32), VP.sm_eq]; refine sum_congr rfl fun j _ => ?_
  rw [VP.sm_eq, sum_congr rfl fun i m => by rw [gd_mk, if_pos (mem_range.mp m), hT i (mem_range.mp m), Cx.sq_eq, ew i (mem_range.1 m)]]
  simp only [SR, XM, cls, TowerProofs.ip, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fr_sum, mul_pow _ (C _ _), (hC _ _).pow, mul_sum, sy]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
omit h
variable (s B) in
/-- every slot that is present meets the rows -/
def Hon (x : ℕ → Q) : Prop := ∀ J < 128 * s.blk, J < 2 ^ s.LN → s.k.P.Sat (s.ln B J) (pubK x (s.k.ni * J)) (s.k.wval (s.ln B J) (pubK x (s.k.ni * J)))
attribute [local irreducible] stA frA in
theorem hf_cmp (h : s.CoreJ) {A : T2 Q} (eB : B = fun i => A (s.ix i)) (hB : ∀ i c, Bit (B i c)) {x} (n : s.Hon B x) {y : List Q} (ly : s.LN ≤ y.length) : Cmp (fun o => o.v.ev d = s.tru A o) (s.hfA B d x y) := by
  have H := h.k.sch; have c : Coin (Q × (Fin 0 → Q)) := ⟨0, (·.1), (·.2), fun _ => le_rfl⟩
  have lu : ∀ c : List Q, c.length = s.k.f.gg + 3 → s.liv (s.k.unp c) = mle c fun j => s.lv (s.k.nat j) := fun c l => by rw [nat_mle l, liv_eq h.num (by simp [unp, l, LN]; omega)]
  unfold Hon at n; unfold hfA headA; dsimp only
  generalize hl : s.ln B = ln at n
  have E : ∀ j w, TowerProofs.dot (s.k.P.w.size + s.k.P.fx.length) w (s.k.tabl (ln (s.k.nat j)) (pubK x (s.k.ni * s.k.nat j)) 0) = (s.k.rk c id).pub x w j + ∑ L ∈ range (50 * 2 ^ (s.k.LC + 6)), ∑ z ∈ range 64, s.k.vw w L z * bt (ln (s.k.nat j) L) z := fun j w => by
    have ha := fun (b s' : ℕ) (y : Ix) => toK_bit (K := Q) ((ln (s.k.nat j) (50 * s' + 2 * y.1 + b)).getLsbD (brev 6 y.2))
    have := end_ok (c := c) id H (ha 0) (ha 1) x j w
    simp only [rk, id] at this ⊢
    rwa [reix (ha 0) (ha 1) _ (s.k.vw w), show lnOf _ _ = ln (s.k.nat j) from funext fun L => BitVec.eq_of_getLsbD_eq fun z v => by
      have e := lnOf_bit (ha 0) (ha 1) L v
      refine (show ∀ x y : Bool, (toK x : Q) = toK y → x = y from fun x y => by cases x <;> cases y <;> simp [toK]) _ _ (e.trans ?_)
      split <;> dsimp only <;> rw [brev_brev (n := 6) v] <;> congr <;> omega] at this
  refine Cmp.bind (φ := fun g => Cmp _ (s.frA B d g.1 g.2.1 g.2.2)) ((st_cmp d H (ln := fun j => ln (s.k.nat j)) (pub := fun j => pubK x (s.k.ni * s.k.nat j)) (fun _ => s.lv01 _) lu _ le_rfl _ _ _ (List.length_take_of_le ly) ((adda_sz ..).trans (Array.size_replicate ..)) ?_).bind fun a y => ?_) fun _ => id
  · have az := H.az
    refine (add_zero _).trans (Eq.symm ((mle_congr fun j _ => ?_).trans (mle_c _ 0)))
    have k : ∀ i < s.k.P.az.length + s.k.P.fx.length, let t := if i < s.k.P.az.length then s.k.P.az.toArray.getD i 0 else s.k.P.w.size + (i - s.k.P.az.length)
        t < s.k.P.w.size + s.k.P.fx.length ∧ s.lv (s.k.nat j) * s.k.tabl (ln (s.k.nat j)) (pubK x (s.k.ni * s.k.nat j)) s.k.DM t = 0 := fun i u => by
      have n := fun l => n (s.k.nat j) l (by have := brev_lt 3 (j / 2 ^ s.k.f.gg); have := Nat.mod_lt j (Nat.two_pow_pos s.k.f.gg); rw [nat, LN, pow_add]; omega)
      unfold lv; dsimp only; split
      · next v => have m := List.getElem_mem v; rw [show s.k.P.az.toArray.getD i 0 = s.k.P.az[i] by simp [v], tabl_val H _ _ (az.1 _ m) (by simp [Pl])]
                  exact ⟨(lt_size H (az.1 _ m)).trans_le (by omega), by split; rw [(n (by omega)).2.1 _ m, mul_zero]; exact zero_mul _⟩
      have v : i - s.k.P.az.length < s.k.P.fx.length := by omega
      refine ⟨by omega, ?_⟩; split; swap; exact zero_mul _
      simpa [tabl, v, CharTwo.add_eq_zero] using (n (by omega)).2.2 _ (List.getElem_mem v)
    refine (acc_dot _ _ (List.forall_mem_map.2 fun i u => (k i (List.mem_range.1 u)).1)).trans ?_
    rw [List.map_map]; exact List.sum_eq_zero (List.forall_mem_map.2 fun i u => mul_eq_zero_of_right _ (k i (List.mem_range.1 u)).2)
  obtain ⟨p1, p2⟩ := pullA_ok H (s.k.cov 0 0).toList (0, a.2.1) (by simp [y.2.1])
  have q1 : _ = (s.k.fw (gd a.2.1)).1 := congrArg Prod.fst p2; have q2 : gd _ = (s.k.fw (gd a.2.1)).2 := congrArg Prod.snd p2
  refine fr_cmp d h.num eB hB h.ps (ents_bd h.bd _ _) (by simp [unp, y.1, LN]; omega) ?_
  dsimp only at q1 ⊢
  rw [hl, ← nat_mle y.1, PX.ev_ad, q1, q2, show _ + ls s.k.ord _ = mle a.1 fun j => (s.k.rk c id).pub x (gd a.2.1) j * s.lv (s.k.nat j) by
    simp only [rk, id, add_mul _ (List.sum _), ← List.sum_map_mul_right]; rw [mle, mle_add, ← mle, ← mle, mle_cmul, Vk.mle_ls, VP.sm_eq, ls_eq, lu _ y.1]
    refine congrArg₂ _ (by simp) (congrArg _ (List.map_congr_left fun i u => ?_))
    obtain ⟨w, e, o⟩ := H.ord.2 i u; rw [e]; cases w <;> dsimp only; exacts [by simp [mle_c], by simp [mle_c], by simp only [mul_assoc]; rw [mle_cmul, gd_mk, if_pos o.2, VP.sm_eq, (eqA_ok _).1, mle_eq]; simp only [gd_eq, lv, TowerProofs.ip, mul_ite, mul_one, mul_zero]], y.2.2,
    mle_congr fun j l => (show _ = (s.k.rk c id).pub x (gd a.2.1) j * s.lv (s.k.nat j) + ∑ L ∈ range (50 * 2 ^ (s.k.LC + 6)), ∑ z ∈ range 64, s.k.vw (gd a.2.1) L z * (s.lv (s.k.nat j) * bt (ln (s.k.nat j) L) z) by
    rcases s.lv01 (s.k.nat j) with u | u <;> simp only [u, one_mul, mul_one, E]; simp [TowerProofs.dot]).trans (congrArg _ (ents_sum h.bd _ fun L z => s.lv (s.k.nat j) * bt (ln (s.k.nat j) L) z)), mle, mle_add, ← mle, ← mle, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
end TowerProofs.ReferenceVerifier.Vs
