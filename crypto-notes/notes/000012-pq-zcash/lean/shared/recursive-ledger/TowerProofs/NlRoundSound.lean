import TowerProofs.NlRounds
/-! NL: treeK is round-by-round sound, given the value statements. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP CellTableRel NL
attribute [local irreducible] instFintypeQ
namespace NL
variable (s : NL)
def mid {α} (hd : LV) (gl : LV × LV) (sw : List LV) (K : FT → GK α) : GK α := do
  let c ← (R ((s.NI + 6) / (s.ML / 2))).mapM fun _ => s.step 0 (s.gx 10); let c := (gl :: c).flatMap fun y => (R (s.ML / 2)).map (co y); let y ← s.step 4 (s.gx 4); let et := co y 0; let m := fr et 1 * et + et + 1
  let a ← [3, 2, 1, 0].foldlM (s.layer c ((hd.take (4 + s.xq)).map (vm 0))) ⟨[m * ms y 0 + m * et * ms y 1], [m, m * et], c.take s.NI, [], Array.replicate 10496 0, [], [], [], []⟩
  let L0 ← s.RD.mapM (s.rnd · 2); let y0 ← s.step 32 (s.gx 2)
  for z in a.rs.getD 0 [] do ask (.nz (z * (z + 1)))
  let L ← s.RD.mapM (s.rnd · 2); let U ← s.MU.mapM (s.rnd · 2); let y ← s.step 6 (s.gx 3); let A ← s.rnd 4 2; let B ← s.rnd 4 2; let h ← s.step (2 * (s.kd / 16)) (s.gx (s.rho - 1 + s.kd / 16))
  ask (.chk (s.c1T a (s.vT a et L0 y0) (sgT y0) L0 L U y A B h)); ask (.nz (fr (co h 0) 64 + co h 0))
  let g2 ← s.step ((s.kd + 130) / 4) s.gq; ask (.chk (s.c2T h g2)); let M ← s.rnd 4 2; let N ← (R 4).mapM fun _ => s.rnd 4 2
  K ⟨hd.drop s.xq, sw.flatten, [], gl, g2, co y 0, co h 0, A, B, M, L, N, U⟩
def qE (z : LV) (i : ℕ) : GK LV := ev1 (fun _ => .qry (i, 16 * (i % 4), s.dd + s.cf) (match g z (6 + i / 4) with | .var n => n | _ => 0) s.nw (0, 0) [] 0 none) s.nw 0
def endG (z : FT) : GK Unit := do
  let W ← (R s.t).mapM (s.qE z.g2.2); let hn ← (fun v => (vars v.1 (2 * s.t), v, [], []) : GK LV)
  let ck ← W.zipIdx.mapM fun (w, i) => do ask (.chk (s.qT { z with hn := hn } w i).1); pure (s.qT { z with hn := hn } w i).2
  ask (.chk (sm (ipk ck (s.gaT z.g2) :: z.M.v :: z.N.map (·.v))))
def nc : ℕ := 4 + s.CK + s.xq + 4 * s.t * 2 ^ s.cf
def sE (j : ℕ) : GK LV := (·.take (s.ML + 4)) <$> ev1 (fun _ => .seed ((s.lanes 4 j 0 false).map (·.getD 0))) 25 0
def body (hd : LV) : GK Unit := s.step (s.kd + s.rho - 1) (s.gx 10) 4 >>= fun gl => (R ((2 * s.rho + s.ML + 3) / (s.ML + 4))).mapM s.sE >>= fun sw => s.mid hd gl sw s.endG
def capG (l : List ℕ) : GK PUnit := forIn l PUnit.unit fun j _ => do discard <| ev1 (fun z => .cap (s.lanes 1 z (min s.ML (s.nc - s.ML * j)) false)) 0 1; pure (.yield PUnit.unit)
attribute [local irreducible] layer step rnd NL.glue crf in
theorem run_eq : s.run = s.capG (R (s.nblk s.nc)) >>= fun _ => ev1 (fun _ => .stm (4 + s.CK + s.xq)) (4 + s.CK + s.xq) 0 >>= s.body := by
  unfold body sE; unfold mid endG; unfold qE; simp only [run, capG, qT, c1T, c2T, vT, sgT, gaT, nw, nc, vm, s4T]
  repeat' first | with_reducible rfl | with_reducible refine congrArg₂ Bind.bind ?_ (funext fun _ => ?_)
  all_goals rfl
theorem cap_eq : ∀ l n, ∃ A : List _, A.length = l.length ∧ s.capG l n = (PUnit.unit, (n.1, n.2 + l.length), A.map .cap, [])
  | [], _ => ⟨[], rfl, rfl⟩
  | j :: l, n => by
    obtain ⟨A, a, e⟩ := cap_eq l (n.1, n.2 + 1)
    have : s.capG (j :: l) n = (let y := s.capG l (n.1, n.2 + 1); (y.1, y.2.1, .cap (s.lanes 1 n.2 (min s.ML (s.nc - s.ML * j)) false) :: y.2.2.1, y.2.2.2)) := by rw [capG, List.forIn_cons]; rfl
    exact ⟨_ :: A, congrArg (· + 1) a, by rw [this, e, List.length_cons, add_assoc, add_comm 1]; rfl⟩
end NL
namespace GeneratorTree
open Cx
open FamilyFormats (Cell0 Bn)
open TowerProofs.KeccakPrograms (e lo lanes)
variable {π : FamilyFormats.Par} {α β γ : Type} {ρ : ℕ → Q} {sd : Bn π} {j : ℕ} {s : NL} {pm inst : ℕ → ℕ} {dU : List TowerField.K → ℕ → F16} {d0 : List TowerField.K → fix Q 64}
local notation "C0" => cx π ρ
theorem tk_nzs {F : PUnit → GK α} {P} {R : α → β → Prop} (f : Tm → Tm) : ∀ l : LV, ((∀ z ∈ l, (C0).D (f z) ≠ 0) → TK γ ρ sd j (F PUnit.unit) P R) →
    TK γ ρ sd j ((forIn l PUnit.unit fun z _ => do ask (.nz (f z)); pure (.yield PUnit.unit)) >>= F) P R
  | [], h => h nofun
  | z :: l, h => by rw [List.forIn_cons, bind_assoc, bind_assoc]; exact tk_nz fun n => tk_nzs f l fun k => h (List.forall_mem_cons.2 ⟨n, k⟩)
theorem tk_cks {ι} {P} {R : α → β → Prop} (f g : ι → Tm) : ∀ (l : List ι) {F : LV → GK α}, ((∀ z ∈ l, (C0).D (f z) = 0) → TK γ ρ sd j (F (l.map g)) P R) → TK γ ρ sd j ((l.mapM fun z => do ask (.chk (f z)); pure (g z)) >>= F) P R
  | [], _, h => h nofun
  | z :: l, _, h => by simp only [List.mapM_cons, bind_assoc, pure_bind]; exact tk_chk fun n => tk_cks f g l fun k => h (List.forall_mem_cons.2 ⟨n, k⟩)
theorem tk_qry {z} : ∀ t i (x : Fin t → ℕ), (∀ u : Fin t, ∃ r, g z (6 + (i + u) / 4) = .var r ∧ x u = KeccakPrograms.I (i + u, 16 * ((i + u) % 4), s.dd + s.cf) (lo (ρ r)) 0) →
    TK γ ρ sd j ((List.range' i t).mapM (s.qE z)) (readF 0 t x) fun W c => W.length = t ∧ ∀ u : Fin t, (W.getD u []).length = s.nw ∧ (C0).dl (W.getD u []) = ((c u).take s.nw).map e
  | 0, _, _, _ => fun _ _ _ _ _ y => y _ ⟨rfl, nofun⟩
  | t + 1, i, x, h => by
    rw [List.range'_succ, List.mapM_cons]
    refine TK.bind (P := IOP.read 0 (x 0)) (U := fun c k => readF 0 t (fun i => x i.succ) fun b => k (Fin.cons (α := fun _ => List TowerField.K) c b)) (R := fun (W : LV) (c : List TowerField.K) => W.length = s.nw ∧ (C0).dl W = (c.take s.nw).map e)
      (fun n l k o _ y => ?_) fun W c r => ?_
    swap; refine TK.bind (U := fun b k => k (Fin.cons (α := fun _ => List TowerField.K) c b)) (tk_qry t (i + 1) _ fun u => by simpa only [Fin.val_succ, add_assoc, add_comm 1] using h u.succ) fun _ _ q _ _ _ _ _ y => ?_
    · exact y _ ⟨congrArg (· + 1) q.1, Fin.cases r q.2⟩
    refine fun w a _ => ⟨k, ?_, y w ⟨by simp [qE, ev1, vars], (dl_vars (C := C0) ..).trans a.symm⟩⟩
    obtain ⟨r, a, b⟩ := h 0; rw [b]; simp only [Fin.val_zero, add_zero] at a ⊢; rw [a]
theorem run_seed (ml : s.ML = 16) {o : γ} {l p} : ∀ t i n, let x := (List.range' i t).mapM s.sE n
    x.2.2.2 = [] ∧ (((x.1.map (C0).dl = (List.range' i t).map fun u => (lanes (sd (.ofNat _ u))).take 20) → Run ρ sd o l x.2.1.1 (i + t) [] p) → Run ρ sd o (x.2.2.1 ++ l) n.1 i [] p)
  | 0, _, _ => ⟨rfl, fun h => h rfl⟩
  | t + 1, i, n => by
    obtain ⟨a, b⟩ := run_seed ml (o := o) (l := l) (p := p) t (i + 1) (n.1 + 25, n.2 + 0)
    have x : (List.range' i (t + 1)).mapM s.sE n = (let y := (List.range' (i + 1) t).mapM s.sE (n.1 + 25, n.2 + 0); ((vars n.1 25).take (s.ML + 4) :: y.1, y.2.1, .seed ((s.lanes 4 i 0 false).map (·.getD 0)) :: (y.2.2.1 ++ []), y.2.2.2 ++ [])) := by
      rw [List.range'_succ, List.mapM_cons]; rfl
    rw [x]; simp only [List.append_nil]
    exact ⟨a, fun h u => b fun w => by rw [add_assoc, add_comm 1]; exact h (by rw [List.range'_succ, List.map_cons, List.map_cons, w, u, ml, dl, List.map_take]; exact congrArg (·.take 20 :: _) (dl_vars (C := C0) ..))⟩
variable (π ρ s pm inst) in
/-- the top weight, and the value after the layers and the ring switch -/
def H0 : Prop := (∀ (c hp lp : LV) P, c.length = 8 * ((s.NI + 6) / 8 + 1) → (C0).Two hp lp P → (C0).D (s.uTop c hp lp) = TowerProofs.dot 4096 P fun p => ∑ h ∈ range (2 ^ (8 * ((s.NI + 6) / 8 + 1) - s.NI)), ten (mon (((C0).dl c).drop s.NI)) h * (N0 π s pm inst).uw h p) ∧
  ∀ x a a3 a2 a1 a0 X3 X2 X1 X0 et L0 o y m (c : Cell0 π) b, a.w = Array.replicate 10496 0 → a.rs = [] → RC π ρ s x 3 a a3 X3 → RC π ρ s x 2 a3 a2 X2 → RC π ρ s x 1 a2 a1 X1 → RC π ρ s x 0 a1 a0 X0 →
    (C0).RRs [5, 4, 4, 4] X0.v X0.l L0 o → Got ρ 32 b y m c → (∀ z ∈ a3.r, (C0).D (z * (z + 1)) ≠ 0) → let N := N0 π s pm inst
    o.2.1 + ∑ d ∈ range 16, TowerProofs.dot 320 (wt rad.P o.1) (fun u => N.nW 0 X0 u d + mle X0.r fun _ => N.nW 1 X1 u d + mle X1.r fun _ => N.nW 2 X2 u d + mle X2.r fun I => N.nW 3 X3 u d +
      (∑ k ∈ range 3, X3.k k * X3.fd (fun J p => N.gl k ((C0).D et) J p I u d) + X3.c2 * ∑ i ∈ range 16, X3.mo i * N.pf i I u d) / eqT X3.r I) * dK m d +
      ∑ j ∈ range 16, sgQ π c j * ∑ d ∈ range 16, cbQ d * dK m d ^ 2 ^ j = (C0).D (s.vT a0 et L0 y)
theorem ab {p : IP (List Q) (Cell0 π) α} {q : α → IP _ _ β} {k : β → AT π γ} : (p.bind q).andThen k = p.andThen fun a => (q a).andThen k := by induction p <;> simp only [IP.bind, andThen, *]
theorem cb0 {ζ} (φ : Cell0 π → Option ζ) (p : ζ → IP (List Q) _ α) (q : α → IP _ _ β) : (chal φ p).bind q = chal φ fun x => (p x).bind q := chal_bind ..
theorem vm0 (t u) (h : (C0).D t = e u) : (C0).D (vm 0 t) = TowerField.io thQ u := by
  have : ∀ i < 64, TH.getD i 0 = thQ ^ i := fun i => by
    induction i with
    | zero => exact fun _ => by decide +kernel
    | succ i ih => intro l; rw [pow_succ, ← ih (by omega)]; exact (by decide +kernel : ∀ i < 63, TH.getD (i + 1) 0 = TH.getD i 0 * thQ) i (by omega)
  rw [vm, show ((Array.range 10).map me).getD 0 #[] = me 0 by simp]; generalize hm : me 0 = M
  show Q.apl (M.getD · 0) ((C0).D t) 128 = _
  subst hm
  rw [h, KL.apl_eq, ← sum_subset (range_mono (show 64 ≤ 128 by omega)) fun i _ n => by rw [e, KL.q2_bit, if_neg (mt mem_range.mpr n)]; simp [toK]]
  exact sum_congr rfl fun i m => by have m := mem_range.mp m; rw [e, KL.q2_bit, if_pos m, ← this i m, show (me 0).getD i 0 = TH.getD i 0 by simp [me, mat, show i < 128 by omega]; rfl]; simp [toK]
theorem tr_MN (md : s.md = 15) (cb : s.CB = cbQ) {f : Rd → List Rd → GK α} (I : List ℕ) {v} {q : _ → IP _ _ β} {R} (h : ∀ M N o, (C0).RRs (4 :: I.map fun _ => 4) v [] (M :: N) o → Tr γ ρ sd j (f M N) (q o) R) :
    Tr γ ρ sd j (s.rnd 4 2 >>= fun M => (I.mapM fun _ => s.rnd 4 2) >>= f M) ((rr dK (ch π s.mx) rad 2 (4 :: I.map fun _ => 4) v []).bind q) R := by
  have := Tr.bind (f := fun L => f (L.headD ⟨0, [], [], []⟩) L.tail) (q := q) (R' := R) (rr_tr (γ := γ) (ρ := ρ) (sd := sd) (j := j) md cb 2 (fun _ => 4) (0 :: I) v [] (by simp)) fun L o r => by
    cases L; (have := r.2.2.2.length_eq.trans ((List.length_map _).symm.trans (congrArg _ r.1)); cases this); exact h _ _ _ r
  simpa only [List.mapM_cons, bind_assoc, pure_bind, List.headD_cons, List.tail_cons, List.map_cons] using this
theorem tr_AB (md : s.md = 15) (cb : s.CB = cbQ) {f : Rd → Rd → GK α} {v} {q : _ → IP _ _ β} {R} (h : ∀ A B o, (C0).RRs [4, 4] v [] [A, B] o → Tr γ ρ sd j (f A B) (q o) R) :
    Tr γ ρ sd j (s.rnd 4 2 >>= fun A => s.rnd 4 2 >>= f A) ((rr dK (ch π s.mx) rad 2 [4, 4] v []).bind q) R := by
  have := tr_MN (γ := γ) (ρ := ρ) (sd := sd) (j := j) md cb (f := fun a l => f a (l.headD ⟨0, [], [], []⟩)) [0] (v := v) (q := q) (R := R) fun M N o r => by
    obtain ⟨_, _, e⟩ := List.length_eq_two.mp (r.2.2.2.length_eq.trans ((List.length_map _).symm.trans (congrArg _ r.1))); cases e; exact h _ _ _ r
  simpa only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.headD_cons, List.map_cons, List.map_nil] using this
theorem co8 {L b y m} {c : Cell0 π} (G : Got ρ L b y m c) : (List.ofFn fun i : Fin 8 => (cA π).wd ((cA π).cw c) i) = (C0).dl ((NL.R 8).map (co y)) := by simp [NL.R, List.range_succ, dl, G.co]
theorem tr_tops (md : s.md = 15) : ∀ (I : List ℕ) n, n = I.length → Tr γ ρ sd j (I.mapM fun _ => s.step 0 (s.gx 10)) (tops ((cA π).rd (8 + s.mx) fun w (i : Fin 8) => w i) n) fun y l => y.length = n ∧ l = (C0).dl (y.flatMap fun y => (NL.R 8).map (co y))
  | [], _, rfl => tr_ret ⟨rfl, rfl⟩
  | _ :: I, _, rfl => by
    rw [List.mapM_cons, List.length_cons, tops]
    exact tr_step0 md (gx_ok (by decide +kernel)) fun y _ c G => Tr.bind (tr_tops md I _ rfl) fun _ _ r => tr_ret ⟨congrArg (· + 1) r.1, by rw [co8 G, r.2]; simp [dl]⟩
variable (h : s.Sh) (hD : (cx π ρ).HD s) (h0 : H0 π ρ s pm inst) (h1 : H1 π s ρ) (h2 : H2 π s dU d0 ρ)
attribute [local irreducible] NL.step gb gx NL.mx lgb Coin.rd cA pull uTop uLow layer rnd c1T c2T vT qT TowerProofs.NL.core rr push TowerProofs.dot Finset.range
include h hD h0 h1 h2
theorem mid_tr {hd gl sw gm} {c0 : Cell0 π} (G0 : Got ρ (16 * s.HH + s.r1) (8 + s.mx) gl gm c0) {px} (hx : ∀ i < 8, px i = (C0).D (g (1 :: ((hd.take (4 + s.xq)).map (vm 0)).take 4 ++ [.con (ek s.id)]) i) ∧ px (8 + i) = (C0).D (g (((hd.take (4 + s.xq)).map (vm 0)).drop 4) i)) : let P := P0 π s dU d0
    TK γ ρ sd j (s.mid hd gl sw pure) (fun k => adv gm c0 ((((N0 π s pm inst).front dK px).bind fun a => (P.gad a.2.1 a.2.2).bind fun b => chal P.qch fun q => (rr dK P.ch rad 2 [4, 4, 4, 4, 4] 0 []).bind fun o => .ret (a.1, b, q, o)).andThen k))
      fun z r => z.hd = hd.drop s.xq ∧ z.sw = sw.flatten ∧ z.gl = gl ∧ ∃ v l oL oU v' oA, ∃ c : Cell0 π, (C0).RRs [5, 4, 4, 4] v l z.L oL ∧ (C0).RRs s.MU oL.2.1 oL.2.2 z.U oU ∧ (C0).RRs [4, 4] v' [] [z.A, z.B] oA ∧ (C0).D z.ze ∉ fix Q 64 ∧ Got ρ (4 * s.HH + 32) s.gq z.g2 r.2.1.2.2 c ∧
        (C0).RRs [4, 4, 4, 4, 4] 0 [] (z.M :: z.N) r.2.2.2 ∧ r.1 = (N0 π s pm inst).co oL.1 oU.1 ((C0).D z.b) ∧ r.2.1.1 = oA.1 ∧ r.2.1.2.1 = (C0).D z.ze ∧ r.2.2.1 = (fun i => (cA π).wd ((cA π).cw c) (1 + i.1), (cA π).wd ((cA π).cw c) 0) := by
  intro P
  have md := h.md; have cb := h.cb; obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.num
  have ml : s.ML = 16 := by simp [NL.ML, md]
  have rd : s.RD = [5, 4, 4, 4] := by rw [NL.RD, if_neg (by omega)]
  have nt : (N0 π s pm inst).nt = (s.NI + 6) / 8 + 1 := Nat.add_comm _ _
  have rU := fun v l => rr_tr (γ := γ) (ρ := ρ) (sd := sd) (j := j) md cb 2 _root_.id s.MU v l (by unfold NL.MU; split; simp; simp [show s.cb = 1 by omega])
  rw [List.map_id] at rU
  have r5 := fun v l => rr_tr (γ := γ) (ρ := ρ) (sd := sd) (j := j) md cb 2 _root_.id [5, 4, 4, 4] v l (by simp)
  simp only [TowerProofs.NL.front, TowerProofs.NL.layers, TowerProofs.NL.back, SP.gad, nt, show (N0 π s pm inst).dp = 2 from rfl, TowerProofs.NL.down, tops, PrePcsSections.assoc, IP.bind, cb0, check_bind]
  erw [funext fun k => G0.chal (γ := γ) _ _ k]
  simp only [mid, ml, rd, show s.kd / 16 = s.HH from rfl, show s.rho - 1 = s.r1 from rfl, show (s.kd + 130) / 4 = 4 * s.HH + 32 by omega, Nat.reduceDiv, List.foldlM_cons, List.foldlM_nil, bind_assoc, pure_bind]
  refine Tr.bind (tr_tops md _ _ (List.length_range).symm) ?_
  rintro ys _ ⟨ly, rfl⟩
  refine tr_step md (gx_ok (by decide +kernel)) fun y m c G => ?_
  generalize hc : List.flatMap _ (gl :: ys) = cc
  have lc : cc.length = 8 * ((s.NI + 6) / 8 + 1) := by simp [← hc, NL.R, ly]; omega
  erw [co8 G0]
  rw [show (C0).dl ((NL.R 8).map (co gl)) ++ (C0).dl (ys.flatMap fun y => (NL.R 8).map (co y)) = (C0).dl cc by simp [← hc, dl], G.co (by omega), show List.take (N0 π s pm inst).NI ((C0).dl cc) = (C0).dl (cc.take s.NI) from List.map_take.symm,
    show [mY ((C0).D (co y 0)), mY ((C0).D (co y 0)) * (C0).D (co y 0)] = (C0).dl [fr (co y 0) 1 * co y 0 + co y 0 + 1, (fr (co y 0) 1 * co y 0 + co y 0 + 1) * co y 0] by simp [dl, mY, pow_succ]]
  refine Tr.bind (core_tr md cb _ _ (by simp [lc]; omega) (by simp [dl, mY, pow_succ, G.ms]) fun hp lp p t => h0.1 _ _ _ _ lc t) fun a3 X3 k3 => ?_
  refine tr_late ?_
  have U : ∀ l < 3, ∀ x a a' X, RC π ρ s x (l + 1) a a' X → a.w.size = 10496 → a'.w.size = 10496 ∧ ∀ hp lp P, (C0).Two hp lp P →
      (C0).D (if l = 3 then s.uTop cc hp lp else s.uLow l a'.w a'.hi a'.lo hp lp) = TowerProofs.dot 4096 P ((N0 π s pm inst).nU (l + 1) X) := fun l u x a a' X ⟨_, _, _, _, _, _, i, w, _⟩ z =>
    ⟨w ▸ (hD.W _ (by omega) _ _ _ _ _ _ z i).1, fun hp lp P t => by
      rw [if_neg (by omega), w, hD.U l u _ _ _ _ _ _ _ _ _ z i t]; simp only [TowerProofs.dot, TowerProofs.NL.nU, N0, nlQ, if_pos (show l + 1 < 4 by omega)]; rfl⟩
  have u3 := U 2 (by omega) _ _ _ _ k3 Array.size_replicate
  obtain ⟨pb, b1, b2, b3, b4, -, -, -, b5, -, -, b6⟩ := _root_.id k3
  rw [b2, b4]
  refine Tr.bind (core_tr md cb _ _ b1 (by
    rw [b6, if_pos rfl, D_ipk _ _ 8 (by simp; omega), D_ipk _ _ 8 (by simp; omega), mul_sum, sum_range_add _ 8 8]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun i u => ?_) (sum_congr rfl fun i u => ?_)) <;> have u := mem_range.mp u
    · rw [b5.2 i (by omega), if_pos (by omega), (hx i u).1, mul_assoc]
    · rw [show g (pb.drop 8) i = g pb (8 + i) by simp [g], b5.2 _ (by omega), (hx i u).2]; split; exact (mul_assoc ..).symm
      rw [show g (List.drop 4 _) i = 0 from List.getD_eq_default _ _ (by simp; omega)]; simp [Cx.D]) u3.2) fun a2 X2 k2 => ?_
  have u2 := U 1 (by omega) _ _ _ _ k2 u3.1
  obtain ⟨_, d1, d2, d3, d4, -, -, -, -, -, -, d6⟩ := _root_.id k2
  rw [d4]; nth_rw 1 [d2]
  refine Tr.bind (core_tr md cb _ _ d1 (by rw [d6]; simp) u2.2) fun a1 X1 k1 => ?_
  have u1 := U 0 (by omega) _ _ _ _ k1 u2.1
  obtain ⟨_, e1, e2, e3, e4, -, -, -, -, -, -, e6⟩ := _root_.id k1
  rw [e4]; nth_rw 1 [e2]
  refine Tr.bind (core_tr md cb _ _ e1 (by rw [e6]; simp) u1.2) fun a0 X0 k0 => ?_
  refine Tr.bind (r5 _ _) fun L0 o0 q0 => ?_
  refine tr_step md (gx_ok (by decide +kernel)) fun y0 m0 z0 G0 => ?_
  refine tk_nzs _ _ fun nz => ?_
  obtain ⟨_, f1, f2, f3, f4, f5, -⟩ := _root_.id k0
  rw [show a0.rs.getD 0 [] = a3.r by rw [f3, e3, d3, b3]; rfl] at nz
  have hv := h0.2 _ _ _ _ _ _ _ _ _ _ (co y 0) _ _ _ _ _ _ rfl rfl k3 k2 k1 k0 q0 G0 nz
  refine Tr.bind (r5 _ _) fun L o q => Tr.bind (rU _ _) fun U oU qU => ?_
  refine tr_step md (gx_ok (by decide +kernel)) fun y3 m3 c3 G3 => ?_
  replace q : (C0).RRs [5, 4, 4, 4] ((C0).D (s.vT a0 (co y 0) L0 y0)) o0.2.2 L o := by rw [← hv, b2]; exact q
  refine tr_AB md cb fun A B oA qA => ?_
  erw [G3.co (i := 0) (by omega)] at qA ⊢
  refine tr_stepc (b' := lgb (s.r1 + s.HH) + s.mx) md (gx_ok ((by decide +kernel : ∀ a < 400, gb a = lgb a ∧ lgb a ≤ 56) _ (by omega))) fun yh mh ch Gh => ?_
  refine tk_chk fun w => tr_ck ?_ (tk_nz fun zn => ?_)
  · rw [f2, show (N0 π s pm inst).RD.prod = 320 from rfl]; exact h1 a0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f1 f5 G0 (f4 ▸ q0) q qU G3 qA Gh w
  erw [Gh.co (i := 0) (by omega)]
  have zf : (C0).D (co yh 0) ∉ fix Q 64 := fun x => zn (by rw [D_add, D_fr, mem_fix.mp x, CharTwo.add_self_eq_zero])
  refine tr_ck zf ?_
  refine tr_stepc md ⟨rfl, n7⟩ fun g2 m2 c2 G2 => ?_
  refine tk_chk fun w => tr_ck (h2 _ _ _ _ _ _ _ _ Gh G2 w) ?_
  refine tr_MN md cb (NL.R 4) fun M N o5 q5 => ?_
  refine tr_ret ⟨⟨rfl, rfl, rfl, _, _, _, _, _, _, c2, q, qU, qA, zf, G2, q5, rfl, rfl, rfl, rfl⟩, fun x u => ?_⟩
  · obtain ⟨z, u', rfl⟩ := List.mem_map.mp u
    have := nz z u'; rw [D_mul, D_add, D_1] at this
    exact ⟨left_ne_zero_of_mul this, fun x => right_ne_zero_of_mul this (CharTwo.add_eq_zero.mpr x)⟩
end GeneratorTree
end TowerProofs.ReferenceVerifier
