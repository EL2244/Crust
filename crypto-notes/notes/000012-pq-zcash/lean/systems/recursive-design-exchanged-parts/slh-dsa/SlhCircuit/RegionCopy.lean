import SlhCircuit.HoareRules
namespace SlhRows
open Fast
open TowerField
variable {ρ : Nat → K} {u : Nat}
def evS (ρ : Nat → K) (s : St X) : St W := ⟨s.a.ev ρ, s.b.ev ρ, s.c.ev ρ, s.d.ev ρ, s.e.ev ρ, s.f.ev ρ, s.g.ev ρ, s.h.ev ρ⟩
def sm (ρ : Nat → K) : List X → W | [] => 0#32 | a :: t => a.ev ρ + sm ρ t
def T1 (s : St W) (v : W) := S1 s.e + ch s.e s.f s.g + v
def T2 (s : St W) := S0 s.a + maj s.a s.b s.c
def rn (s : St W) (v : W) : St W := ⟨T1 s v + T2 s, s.a, s.b, s.c, s.d + T1 s v, s.e, s.f, s.g⟩
theorem rnd_rn (s k w) : rnd s k w = rn s (s.h + (k + w)) := by simp only [rnd, rn, T1, T2]; congr 1 <;> ac_rfl
theorem ch_eq (x y z : W) : (x &&& (y ^^^ z)) ^^^ z = ch x y z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
theorem maj_eq (x y z : W) : ((x ^^^ y) &&& (x ^^^ z)) ^^^ x = maj x y z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
theorem sm_app (a b) : sm ρ (a ++ b) = sm ρ a + sm ρ b := by induction a <;> simp_all [sm, BitVec.add_assoc]
theorem sm_nz (a b) (h : a.ev ρ = 0#32 → b.ev ρ = 0#32) : sm ρ (nz a b) = b.ev ρ := by
  unfold nz; split
  · subst_vars; exact (h rfl).symm
  · simp [sm]
def stW (p : Nat → K) : St W := ⟨hf (p 0) 32, hf (p 0) 0, hf (p 1) 32, hf (p 1) 0, hf (p 2) 32, hf (p 2) 0, hf (p 3) 32, hf (p 3) 0⟩
def msgW (v : Nat → K) (i : Nat) : W := if i % 2 = 0 then hf (v (i / 2)) 16 else hf (v (i / 2)) 0 <<< 16 ^^^ hf (v (i / 2 + 1)) 48
def adW (m t : K) : Nat → W
  | 0 => (hf m 10 &&& 31) <<< 24 ^^^ hf t 40 | 1 => hf t 8 | 2 => hf t 0 <<< 24 | 3 => (hf m 15 &&& 7) <<< 16 | _ => (hf m 4 &&& 63) <<< 16
theorem adX_ev (m t i) : (adX m t i).ev ρ = adW (ρ m) (ρ t) i := by rcases i with _ | _ | _ | _ | i <;> simp only [adX, adW, X.ev]
theorem evS_mk (a b c d e f g h) : evS ρ ⟨a, b, c, d, e, f, g, h⟩ = ⟨a.ev ρ, b.ev ρ, c.ev ρ, d.ev ρ, e.ev ρ, f.ev ρ, g.ev ρ, h.ev ρ⟩ := (rfl)
def cs (h : St W) (w : Nat → W) : List W :=
  let s := [0, 1, 2, 3, 4].foldl (fun s t => rnd s (Kc t) (w t)) h
  let x := T1 s (s.h + Kc 5); let c11 := s1 816 + (s0 (w 2) + w 1); let c14 := s1 c11 + (s0 (w 4) + w 3)
  [x + T2 s, x + s.d, s.a, s.b, s.c, s.e, s.f, Kc 6 + s.g, Kc 7 + s.f, Kc 8 + s.e, s0 (w 1) + w 0, c11, Kc 17 + c11, s0 (w 3) + w 2, c14, Kc 19 + c14, w 4]
def fq (c : Nat → W) (w5 w6 w7 w8 w9 : W) : St W × List W :=
  let s := rn (rn (rn ⟨w5 + c 0, c 2, c 3, c 4, w5 + c 1, c 5, c 6, 0#32⟩ (c 7 + w6)) (c 8 + w7)) (c 9 + w8)
  let s := rnd (rnd ([10, 11, 12, 13, 14].foldl (fun s t => rnd s (Kc t) 0#32) (rnd s (Kc 9) w9)) (Kc 15) 816) (Kc 16) (w9 + c 10)
  let s := rnd (rn s (s.h + c 12)) (Kc 18) (s1 (w9 + c 10) + c 13)
  (rn s (s.h + c 15), [c 14, s1 (w9 + c 10) + c 13, c 11, w9 + c 10, 816, 0#32, 0#32, 0#32, 0#32, 0#32, w9, w8, w7, w6, w5, c 16])
def fo (h : St W) (hk : W) (q : St W × List W) : K × K :=
  ((T1 q.1 (q.1.h + (hk + nxt q.2)) + T2 q.1) ++ (h.b + q.1.a), (h.c + q.1.b) ++ (h.d + q.1.c))
def fnum (h : St W) (hk : W) (p : St W × List W) : K × K := fo h hk ((List.range' 20 43).foldl stp p)
theorem mux (b : Bool) (f x : K) : ((if b then (-1 : K) else 0#64) &&& (f ^^^ x)) ^^^ x = if b then f else x := by
  cases b
  · simp
  · have : (-1 : K) = BitVec.allOnes 64 := rfl
    rw [if_pos rfl, if_pos rfl, this, BitVec.allOnes_and, BitVec.xor_assoc]; simp
def shB (m : K) : List Nat → Nat | [] => 0 | b :: t => (if m.getLsbD (10 + b) then 3 * 2 ^ b else 0) + shB m t
def thr (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : K :=
  let g := fun (a b : Bool) (y g : K) => ((y ^^^ ((if a then 0xffff else 0#64) ^^^ (if b then 0xffff0000 else 0#64))) &&& (y ^^^ g)) ^^^ g
  g a3 b3 0xff00ff00 (g a2 b2 0xf0f0f0f0 (g a1 b1 0xcccccccc (0xffffffff ^^^ ((if a0 then 0x5555 else 0#64) ^^^ (if b0 then 0x55550000 else 0#64)))))
def thK (a b : K) := thr (a.getLsbD 0) (a.getLsbD 1) (a.getLsbD 2) (a.getLsbD 3) (b.getLsbD 0) (b.getLsbD 1) (b.getLsbD 2) (b.getLsbD 3)
def PF (hp : Nat → K) (tree : K) (p : Nat → K) (l : Nat) : Prop :=
  let m := if l = 0 then p 0 else p 1
  (List.range 17).map (fun i => hf (p (3 + i)) l) = cs (stW hp) (adW m (tree >>> shB m [0, 1, 2, 3, 4])) ∧ p 20 = thK (p 0) (p 1) ∧ p 20 &&& p 2 = 0#64
def FF (hp : Nat → K) (hk : W) (cp : Nat → K) (ctl x0 x1 y0 y1 : K) (l : Nat) : Prop :=
  (y0, y1) = if ctl.getLsbD (24 + l / 2) then fnum (stW hp) hk (fq (fun i => hf (cp i) l) ((hf ctl 0 &&& 15) <<< 16 ^^^ hf x0 48) (hf x0 16) (hf x0 0 <<< 16 ^^^ hf x1 48) (hf x1 16) (hf x1 0 <<< 16 ^^^ 0x8000)) else (x0, x1)
def GF (p : Nat → K) : Prop := stW (fun i => p (13 + i)) = comp (stW p) (msgW fun i => p (4 + i))
def f2 (k : W) (n : Nat) (x : W) := (x &&& k) + ((x >>> n) &&& k)
def csH (a b : W) := f2 0xffff 16 (f2 0xff00ff 8 (f2 0x0f0f0f0f 4 (a ^^^ -1) + f2 0x0f0f0f0f 4 (b ^^^ -1)))
def DF (p : Nat → K) : Prop := ∃ y : K, hf y 0 = csH (hf (p 0) 0) (hf (p 1) 0) + csH (hf (p 0) 32) (hf (p 1) 32) ∧
  ∀ i ∈ List.range 35, p (2 + i) = 0#32 ++ ((if i < 32 then hf (p (i / 16)) (60 - i % 16 * 4) else hf y (136 - 4 * i)) &&& 15)
variable (h1 : ρ u = -1#64) {l : Nat} (hl : l ≤ 32)
include h1
theorem barrel_ok (m bs) : ∀ t, Ok (Hs ρ) (barrel u m bs t) fun o => ρ o = ρ t >>> shB (ρ m) bs := by
  induction bs with
  | nil => intro t; exact .pure (by simp [shB])
  | cons b bs ih =>
    intro t; refine .bind (and64_ok h1) fun o h => (ih o).imp fun _ e => ?_
    simp only [Y.ev, BitVec.xor_comm (ρ t), mux] at h; rw [e, h, shB]; split <;> simp [BitVec.shiftRight_add]
theorem keeps_ok (p y t) : Ok (Hs ρ) (keeps u p y t) fun _ => ∀ i ∈ t, ρ (p (2 + i)) = 0#32 ++ ((if i < 32 then hf (ρ (p (i / 16))) (60 - i % 16 * 4) else hf (ρ y) (136 - 4 * i)) &&& 15) := by
  induction t with
  | nil => exact .pure (by simp)
  | cons i t ih =>
    refine .bind (and64_ok h1) fun o h => .bind need_ok fun _ e => ih.imp fun _ q => ?_
    rw [of_decide_eq_true e] at h; simp only [List.mem_cons, forall_eq_or_imp]; refine ⟨?_, q⟩
    rw [h]; split <;> simp [Y.ev, X.ev]
theorem dig_ok (p) : Ok (Hs ρ) (dig u p) fun _ => DF fun i => ρ (p i) := by
  refine .bind (add2_ok h1) fun a ha => .bind (add2_ok h1) fun b hb => .bind (add2_ok h1) fun c hc => .bind (add2_ok h1) fun d hd => .bind (add2_ok h1) fun e he => ?_
  refine .bind (nextR_ok (P := fun o => hf (ρ o) 0 = hf (ρ e) 0 + hf (ρ e) 32) fun r h hr => isSum_ok h1 (by omega) h hr) fun y hy => (keeps_ok h1 p y _).imp fun _ q => ⟨ρ y, ?_, q⟩
  simp only [X.ev] at *; simp only [hy, he, hd, hc, ha, hb, csH, f2]
include hl
theorem adds_ok (t) : ∀ c, Ok (Hs ρ) (adds u l t c) fun o => o.ev ρ = c.ev ρ + sm ρ t := by
  induction t with
  | nil => intro c; exact .pure (by simp [sm])
  | cons y t ih => intro c; exact .bind (add_ok h1 hl) fun o h => (ih o).imp fun _ e => by rw [e, h, sm]; ac_rfl
theorem t1_ok (s t) : Ok (Hs ρ) (t1 u l s t) fun o => o.ev ρ = T1 (evS ρ s) (sm ρ t) :=
  .bind (and_ok h1 hl) fun _ a => .bind (add_ok h1 hl) fun _ b => (adds_ok h1 hl _ _).imp fun _ e => by rw [e, b, a, X.ev, ch_eq]; rfl
theorem t2_ok (s) : Ok (Hs ρ) (t2 u l s) fun o => o.ev ρ = T2 (evS ρ s) :=
  .bind (and_ok h1 hl) fun _ a => (add_ok h1 hl).imp fun _ e => by rw [e, a, X.ev, X.ev, maj_eq]; rfl
theorem round_ok (s t) : Ok (Hs ρ) (round u l s t) fun o => evS ρ o = rn (evS ρ s) (sm ρ t) :=
  .bind (t1_ok h1 hl _ _) fun _ a => .bind (t2_ok h1 hl _) fun _ b => .bind (add_ok h1 hl) fun _ c => .bind (add_ok h1 hl) fun _ d => .pure (by simp only [evS, rn, c, d, a, b])
theorem round3 (s k w) : Ok (Hs ρ) (round u l s [s.h, .k k, w]) fun o => evS ρ o = rnd (evS ρ s) k (w.ev ρ) :=
  (round_ok h1 hl _ _).imp fun _ e => by rw [e, rnd_rn]; simp only [sm, BitVec.add_zero]; rfl
theorem round2 (s a b) : Ok (Hs ρ) (round u l s [a, b]) fun o => evS ρ o = rn (evS ρ s) (a.ev ρ + b.ev ρ) :=
  (round_ok h1 hl _ _).imp fun _ e => by rw [e]; simp only [sm, BitVec.add_zero]
theorem sched_ok (w : List X) : Ok (Hs ρ) (sched u l w) fun o => o.ev ρ = nxt (w.map (X.ev ρ)) := by
  have g : ∀ i, (w.map (X.ev ρ)).getD i 0 = (w.getD i (.k 0)).ev ρ := by intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases w[i]? <;> rfl
  have : nxt (w.map (X.ev ρ)) = sm ρ (nz (w.getD 6 (.k 0)) (w.getD 6 (.k 0)) ++ nz (w.getD 15 (.k 0)) (w.getD 15 (.k 0)) ++ nz (w.getD 14 (.k 0)) (xs0 (w.getD 14 (.k 0))) ++ nz (w.getD 1 (.k 0)) (xs1 (w.getD 1 (.k 0)))) := by
    rw [sm_app, sm_app, sm_app, sm_nz _ _ id, sm_nz _ _ id, sm_nz _ _ (fun e => by simp only [xs0, X.ev, e]; rfl), sm_nz _ _ (fun e => by simp only [xs1, X.ev, e]; rfl)]
    simp only [nxt, g, xs0, xs1, s0, s1, X.ev]; ac_rfl
  rw [this]; unfold sched; dsimp only; split
  · next e => rw [e]; exact adds_ok h1 hl _ _
  · next e => rw [e]; exact .pure rfl
theorem loop_ok (ts) : ∀ p, Ok (Hs ρ) (loop u l ts p) fun q => (evS ρ q.1, q.2.map (X.ev ρ)) = ts.foldl stp (evS ρ p.1, p.2.map (X.ev ρ)) := by
  induction ts with
  | nil => intro p; exact .pure rfl
  | cons t ts ih => intro p; exact .bind (sched_ok h1 hl _) fun _ a => .bind (round3 h1 hl _ _ _) fun _ b => (ih _).imp fun _ e => by rw [e, b, List.map_cons, a, List.map_take]; rfl
theorem first_ok (m ts) : ∀ s, Ok (Hs ρ) (first u l m ts s) fun o => evS ρ o = ts.foldl (fun s t => rnd s (Kc t) ((m t).ev ρ)) (evS ρ s) := by
  induction ts with
  | nil => intro s; exact .pure rfl
  | cons t ts ih => intro s; exact .bind (round3 h1 hl _ _ _) fun _ b => (ih _).imp fun _ e => by rw [e, b]; rfl
theorem idle_ok (ts) : ∀ s, Ok (Hs ρ) (idle u l ts s) fun o => evS ρ o = ts.foldl (fun s t => rnd s (Kc t) 0#32) (evS ρ s) := by
  induction ts with
  | nil => intro s; exact .pure rfl
  | cons t ts ih => intro s; exact .bind (round2 h1 hl _ _ _) fun _ b => (ih _).imp fun _ e => by rw [e, b, List.foldl_cons, rnd_rn, BitVec.add_zero]; rfl
theorem gen_ok (p) : Ok (Hs ρ) (gen u l p) fun _ => GF fun i => ρ (p i) := by
  have m : ∀ i, (msgX (fun i => p (4 + i)) i).ev ρ = msgW (fun i => ρ (p (4 + i))) i := by intro i; unfold msgX msgW; split <;> rfl
  refine .bind (first_ok h1 hl _ _ _) fun s a => .bind (loop_ok h1 hl _ _) fun q b => ?_
  refine .bind (outSum_ok h1 hl) fun _ c0 => .bind (outSum_ok h1 hl) fun _ c1 => .bind (outSum_ok h1 hl) fun _ c2 => .bind (outSum_ok h1 hl) fun _ c3 => .bind (outSum_ok h1 hl) fun _ c4 => .bind (outSum_ok h1 hl) fun _ c5 => .bind (outSum_ok h1 hl) fun _ c6 => .bind (outSum_ok h1 hl) fun _ c7 => .pure ?_
  simp only [a, List.map_reverse, List.map_map, Function.comp_def, m] at b
  unfold GF comp; rw [show stW (fun i => ρ (p i)) = evS ρ (stX p) from rfl, ← b]; exact St.ext c0 c1 c2 c3 c4 c5 c6 c7
theorem pre_ok (hp tree p) : Ok (Hs ρ) (pre u l hp tree p) fun _ => PF (fun i => ρ (hp i)) (ρ tree) (fun i => ρ (p i)) l := by
  refine .bind (barrel_ok h1 _ _ _) fun ta a => .bind (barrel_ok h1 _ _ _) fun tb b => ?_
  have w : ∀ i, ((if l = 0 then adX (p 0) ta else adX (p 1) tb) i).ev ρ = adW (if l = 0 then ρ (p 0) else ρ (p 1)) (ρ tree >>> shB (if l = 0 then ρ (p 0) else ρ (p 1)) [0, 1, 2, 3, 4]) i := by
    intro i; split
    · rw [← a, adX_ev]
    · rw [← b, adX_ev]
  generalize (if l = 0 then adX (p 0) ta else adX (p 1) tb) = v at *
  refine .bind (first_ok h1 hl _ _ _) fun s hs => .bind (t1_ok h1 hl _ _) fun _ x => .bind (t2_ok h1 hl _) fun _ y => ?_
  refine .bind (add_ok h1 hl) fun _ c0 => .bind (add_ok h1 hl) fun _ c1 => .bind (add_ok h1 hl) fun _ c7 => .bind (add_ok h1 hl) fun _ c8 => .bind (add_ok h1 hl) fun _ c9 => .bind (add_ok h1 hl) fun _ c10 => .bind (add_ok h1 hl) fun _ d => .bind (add_ok h1 hl) fun _ c11 => .bind (add_ok h1 hl) fun _ c12 => ?_
  refine .bind (add_ok h1 hl) fun _ c13 => .bind (add_ok h1 hl) fun _ e => .bind (add_ok h1 hl) fun _ c14 => .bind (add_ok h1 hl) fun _ c15 => .bind (and_ok h1 hl) fun _ c16 => .bind (and64_ok h1) fun _ g1 => .bind (and64_ok h1) fun _ g2 => .bind (and64_ok h1) fun g g3 => ?_
  refine .bind (nextR_ok (P := fun _ => ρ g &&& ρ (p 2) = 0#64) fun r h hr => ?_) fun _ cp => need_ok.imp fun _ k => ?_
  · simp only [Bool.and_eq_true] at h; unfold Row.Holds at hr; rw [eqY_ok h1 h.1.1, eqY_ok h1 h.1.2, eqY_ok h1 h.2] at hr; exact hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k; obtain ⟨rfl, k⟩ := k
  refine ⟨?_, by simp only [Y.ev] at g1 g2 g3; beta_reduce; rw [g3, g2, g1]; rfl, cp⟩
  have := congrArg (List.map (X.ev ρ)) k
  rw [List.map_map] at this; refine this.symm.trans ?_
  simp only [w] at hs; unfold cs; rw [show stW (fun i => ρ (hp i)) = evS ρ (stX hp) from rfl, ← hs]
  simp only [List.map, c0, c1, c7, c8, c9, c10, c12, c13, c15, c14, c11, c16, d, e, x, y, xs0, xs1, s0, s1, X.ev, w, sm, BitVec.add_zero, evS]; simp
theorem step_ok (hp hk cp ctl x0 x1 y0 y1) : Ok (Hs ρ) (step u l hp hk cp ctl x0 x1 y0 y1) fun _ => FF (fun i => ρ (hp i)) (hf (ρ hk) l) (fun i => ρ (cp i)) (ρ ctl) (ρ x0) (ρ x1) (ρ y0) (ρ y1) l := by
  refine .bind (add_ok h1 hl) fun _ a => .bind (add_ok h1 hl) fun _ e => .bind (round2 h1 hl _ _ _) fun _ r6 => .bind (round2 h1 hl _ _ _) fun _ r7 => .bind (round2 h1 hl _ _ _) fun _ r8 => .bind (round3 h1 hl _ _ _) fun _ r9 => .bind (idle_ok h1 hl _ _) fun s14 r14 => .bind (round2 h1 hl _ _ _) fun _ r15 => ?_
  refine .bind (add_ok h1 hl) fun _ w16 => .bind (round3 h1 hl _ _ _) fun s16 r16 => .bind (round2 h1 hl _ _ _) fun _ r17 => .bind (add_ok h1 hl) fun _ w18 => .bind (round3 h1 hl _ _ _) fun s18 r18 => .bind (round2 h1 hl _ _ _) fun _ r19 => .bind (loop_ok h1 hl _ _) fun q hq => ?_
  refine .bind (sched_ok h1 hl _) fun _ n => .bind (t1_ok h1 hl _ _) fun _ x => .bind (t2_ok h1 hl _) fun _ y => .bind (add_ok h1 hl) fun _ o0 => .bind (add_ok h1 hl) fun _ o1 => .bind (add_ok h1 hl) fun _ o2 => .bind (add_ok h1 hl) fun _ o3 => ?_
  refine .bind (skip_ok _) fun _ _ => .bind (and64_ok h1) fun _ p0 => .bind (and64_ok h1) fun _ p1 => .bind (skip_ok _) fun _ _ => need_ok.imp fun _ k => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k; obtain ⟨rfl, rfl⟩ := k
  simp only [Y.ev, mux] at p0 p1; unfold FF; rw [p0, p1]; split; swap; rfl
  rw [show s14.h.ev ρ = (evS ρ s14).h from rfl, X.ev, ← rnd_rn] at r15
  rw [show s16.h.ev ρ = (evS ρ s16).h from rfl] at r17; rw [show s18.h.ev ρ = (evS ρ s18).h from rfl] at r19
  simp only [evS_mk, a, e] at r6
  simp only [List.map, xs1, X.ev] at r6 r7 r8 r9 w16 r17 w18 r19 hq
  rw [r19, r18, r17, r16, w18, w16, r15, r14, r9, r8, r7, r6] at hq
  unfold fnum fq; refine Eq.trans ?_ (congrArg (fo _ _) hq); rw [o0, o1, o2, o3, x, y]; simp only [sm, n, BitVec.add_zero]; rfl
omit hl h1
def FF' (v : Nat → K) (a j l : Nat) : Prop := let x := a + 17 + 5 * j
  FF (fun i => v (1 + i)) (Kc 63 + hf (v 1) 32) (fun i => v (a + i)) (v (x + 4)) (v (x + l / 16)) (v (x + l / 16 + 1)) (v (x + 5 + l / 16)) (v (x + 6 + l / 16)) l
/-- what a copy of the region says of its io words v -/
structure RF (runs : List (Nat × Nat)) (v : Nat → K) : Prop where
  d : DF fun i => v (6 + i)
  f : ∀ r ∈ runs, ∀ j ∈ List.range r.2, FF' v r.1 j 0 ∧ FF' v r.1 j 32
  g : ∀ g < 22, GF fun i => v (43 + 17 * g + i)
  p : ∀ g ∈ List.range 16, PF (fun i => v (1 + i)) (v 5) (fun i => v (417 + 21 * g + i)) 0 ∧ PF (fun i => v (1 + i)) (v 5) (fun i => v (417 + 21 * g + i)) 32
attribute [local irreducible] step gen pre dig both each Ok FF PF GF DF add2
theorem region_ok (y : Lay) (h1 : ρ (y.ps 0) = -1#64) : Ok (Hs ρ) (region y) fun _ => RF y.runs fun i => ρ (y.ps i) := by
  unfold region
  refine .bind (add2_ok h1) fun hk k => .bind (dig_ok h1 _) fun _ d => ?_
  refine .bind (P := fun _ => ∀ r ∈ y.runs, ∀ j ∈ List.range r.2, FF' (fun i => ρ (y.ps i)) r.1 j 0 ∧ FF' (fun i => ρ (y.ps i)) r.1 j 32) ?_ fun _ f => ?_
  · refine each_ok (fun r => ?_) _; refine each_ok (fun j => ?_) _; refine both_ok (P := FF' (fun i => ρ (y.ps i)) r.1 j) ?_ ?_
    · exact (step_ok h1 (Nat.zero_le 32) _ hk _ _ _ _ _ _).imp fun _ e => by rw [k.1] at e; exact e
    · exact (step_ok h1 (Nat.le_refl 32) _ hk _ _ _ _ _ _).imp fun _ e => by rw [k.2] at e; exact e
  refine .bind (P := fun _ => ∀ g ∈ List.range 11, (GF fun i => ρ (y.ps (43 + 17 * (2 * g + 0 / 32) + i))) ∧ GF fun i => ρ (y.ps (43 + 17 * (2 * g + 32 / 32) + i))) ?_ fun _ g => ?_
  · refine each_ok (fun g => ?_) _; refine both_ok (P := fun l => GF fun i => ρ (y.ps (43 + 17 * (2 * g + l / 32) + i))) ?_ ?_
    · exact gen_ok h1 (Nat.zero_le 32) _
    · exact gen_ok h1 (Nat.le_refl 32) _
  refine Ok.imp ?_ fun _ p => ⟨d, f, fun a ha => ?_, p⟩
  · refine each_ok (fun g => ?_) _; refine both_ok (P := PF (fun i => ρ (y.ps (1 + i))) (ρ (y.ps 5)) fun i => ρ (y.ps (417 + 21 * g + i))) ?_ ?_
    · exact pre_ok h1 (Nat.zero_le 32) _ _ _
    · exact pre_ok h1 (Nat.le_refl 32) _ _ _
  have := g (a / 2) (List.mem_range.2 (by omega))
  rcases Nat.mod_two_eq_zero_or_one a with e | e
  · rw [show a = 2 * (a / 2) + 0 / 32 by omega]; exact this.1
  · rw [show a = 2 * (a / 2) + 32 / 32 by omega]; exact this.2
end SlhRows
