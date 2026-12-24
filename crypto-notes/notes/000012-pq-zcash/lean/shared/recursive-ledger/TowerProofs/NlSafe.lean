import TowerProofs.NlRoundSound
/-! NL, closed over the value statements: Safe treeK. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier.GeneratorTree
open IP CellTableRel NL Cx
open FamilyFormats (Cell0 Bn)
open TowerProofs.KeccakPrograms (e lo hi lanes)
attribute [local irreducible] instFintypeQ
variable (π : FamilyFormats.Par) (s : NL) (pm inst : ℕ → ℕ) (dU : List Q → List TowerField.K → ℕ → F16) (d0 : List Q → List TowerField.K → fix Q 64)
def n1 : ℕ × ℕ := (0 + (4 + s.CK + s.xq), 0 + (NL.R (s.nblk s.nc)).length + 0)
def glT := s.step (s.kd + s.rho - 1) (s.gx 10) 4 (n1 s)
def swT := ((NL.R ((2 * s.rho + s.ML + 3) / (s.ML + 4))).mapM s.sE (glT s).2.1).1.flatten
/-- seeds and the message g, read off the variables -/
noncomputable def oOf (ρ : ℕ → Q) : (Fin (s.r1 + 1) → Sd × Sd) × List Q := (fun j => ((lo ((cx π ρ).D (g (swT s) (2 * j)))).toFin, (lo ((cx π ρ).D (g (swT s) (2 * j + 1)))).toFin), (cx π ρ).dl (glT s).1.1)
noncomputable def rOf (a : List Q) : ℕ → Q := ((a ++ (epsilon fun hs : List TowerField.K => hs.length = 2 * s.t ∧ Holds (fun _ _ => 0) ((a ++ hs.map e).getD · 0) s.cks).map e).getD · 0)
section
variable [s.Sh]
noncomputable def wOf (K : List Q) (T : List (Tab (List TowerField.K))) (o : (Fin (s.r1 + 1) → Sd × Sd) × List Q) : ℕ → TowerField.K := wd inst ((N0 π s pm inst).bits (8 * s.CX + 4 + 16) ((P0 π s (dU K) (d0 K)).ex T o))
/-- the extractor -/
noncomputable def exW (T : List (Tab (List TowerField.K))) (a : List Q × List Q) : ℕ → TowerField.K := wOf π s pm inst dU d0 (((a.2.take (4 + s.CK + s.xq)).drop s.xq).drop 4) T (oOf π s (rOf s a.2))
def HN : Prop := ∀ ρ K, (cx π ρ).HD s ∧ H0 π ρ s pm inst ∧ H1 π s ρ ∧ H2 π s (dU K) (d0 K) ρ ∧ H3 π s pm inst (dU K) (d0 K) ρ K
end
variable {π s pm inst dU d0}
section
variable {γ : Type} (P : SP F16 Q Sd (Fin 4 → Q) (List Q) (Cell0 π) (List TowerField.K)) (f : (Fin (P.r + 1) → Sd × Sd) × List Q → AT π γ)
def cV (sd : Fin (P.r + 1) → Sd × Sd) (gm : List Q) (r : (ℕ → Q) × (List (ℕ × Q) × Q × List Q) × ((Fin 4 → Q) × Q) × List (ℕ × Q) × Q × List Q) (cs : Fin P.t → List TowerField.K) : Prop :=
  r.2.2.2.2.1 = ∑ j : Fin P.t, r.2.2.1.2 ^ (j.1 + 1) * (P.d0 (cs j) + P.χ * algebraMap F16 Q (P.es r.2.1.1 r.1 r.2.1.2.1 (P.pt (P.ps r.2.2.1.1 j)) (cs j))) +
    ∑ k ∈ univ ×ˢ univ ×ˢ range P.nh, TowerProofs.dot 1024 (wt P.R.P r.2.2.2.1) (P.pu sd r.2.2.1.2 (fun j => P.pt (P.ps r.2.2.1.1 j)) k) * TowerProofs.dot 1024 (wt P.R.L r.2.2.2.1) (P.wi gm r.2.1.2.2 cs k)
noncomputable def eV (sd : Fin (P.r + 1) → Sd × Sd) (gm : List Q) (r : (ℕ → Q) × (List (ℕ × Q) × Q × List Q) × ((Fin 4 → Q) × Q) × List (ℕ × Q) × Q × List Q) : AT π γ := readF 0 P.t (fun j => P.ps r.2.2.1.1 j) fun cs => if cV P sd gm r cs then f (sd, gm) else .rej
noncomputable def pV (fr : IP (List Q) (Cell0 π) ((ℕ → Q) × (ℕ → Q) × Q)) (sd : Fin (P.r + 1) → Sd × Sd) : AT π γ := .send (16 * P.H + P.r) fun gm =>
  (fr.bind fun a => (P.gad a.2.1 a.2.2).bind fun b => chal P.qch fun q => (rr P.dK P.ch P.R 2 [4, 4, 4, 4, 4] 0 []).bind fun o => .ret (a.1, b, q, o)).andThen (eV P f sd gm)
theorem V_safe {ε Φ fr} (e0 : 0 ≤ ε) {φ : Cell0 π → _} (k : ∀ c, P.seed c = some (φ c)) (h : ((P.V fr).bind f).Safe ε Φ []) (u) : (IOP.coin 0 fun c => pV P f fr (φ c)).Safe ε Φ [u] := by
  have ob : ∀ {α β γ} (p : IP (List Q) (Cell0 π) α) (k : α → AT π β) (f : β → AT π γ), (p.andThen k).bind f = p.andThen fun a => (k a).bind f := fun p k f => by induction p <;> simp only [IOP.bind, andThen, *]
  have rb : ∀ {β γ} t x (k : _ → AT π β) (f : β → AT π γ), (readF 0 t x k).bind f = readF 0 t x fun a => (k a).bind f := fun t x k f => by induction t <;> simp only [readF, IOP.bind, *]
  have cq : ∀ {ζ α β δ γ} (φ : Cell0 π → Option ζ) (X : IP (List Q) _ α) (a : β) (b : δ) (k : _ → AT π γ), (chal φ fun q => X.bind fun o => .ret (a, b, q, o)).andThen k = (chal φ fun q => X.bind fun o => .ret (q, o)).andThen fun z => k (a, b, z) :=
    fun φ X a b k => by rw [show (chal φ fun q => X.bind fun o => .ret (a, b, q, o)) = (chal φ fun q => X.bind fun o => .ret (q, o)).bind fun z => .ret (a, b, z) by simp only [cb0, PrePcsSections.assoc, IP.bind], ab]; rfl
  have := h u []
  simp only [k, SP.fin, andThen, IOP.bind, ob, rb, ab, apply_ite (IOP.bind · f), List.nil_append] at this
  simp only [pV, eV, cV, ab, cq]; convert this
theorem ex_take (h : ∀ m n i, i < n → P.dG (m.take n) i = P.dG m i) (T o n) (e : n = 16 * P.H + P.r) : P.ex T (o.1, o.2.take n) = P.ex T o := by
  have : P.Ag o.1 (o.2.take n) = P.Ag o.1 o.2 := funext₂ fun _ _ => congrArg (Polynomial.eval _ · = _) (sum_congr rfl fun i m => by rw [h _ _ _ (e ▸ mem_range.mp m)])
  unfold SP.ex SP.Fit; dsimp only; rw [this]
end
theorem rd0 {ζ} (c : Coin (Cell0 π)) (φ : _ → ζ) (y) : c.rd 0 φ y = some (φ (c.wd (c.cw y))) := if_pos nofun
def fV (o : (Fin (s.r1 + 1) → Sd × Sd) × List Q) : AT π ((Fin (s.r1 + 1) → Sd × Sd) × List Q) := .ret (o.1, o.2.take (16 * s.HH + s.r1))
theorem hv (x : Q) : halves x = ((lo x).toFin, (hi x).toFin) := by
  have := BitVec.isLt x
  unfold halves; exact Prod.ext (Fin.ext (by show BitVec.toNat x % _ = (lo x).toNat; erw [lo, BitVec.extractLsb'_toNat]; rfl)) (Fin.ext (by show BitVec.toNat x / _ = (hi x).toNat; erw [hi, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega))
theorem flat20 (F : ℕ → List Q) (h : ∀ u, (F u).length = 20) : ∀ t i k, k < 20 * t → ((List.range' i t).map F).flatten.getD k 0 = (F (i + k / 20)).getD (k % 20) 0
  | t + 1, i, k, l => by
    rw [List.range'_succ, List.map_cons, List.flatten_cons]
    by_cases c : k < 20
    · rw [List.getD_append _ _ _ _ (h i ▸ c), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [List.getD_append_right _ _ _ _ (h i ▸ not_lt.mp c), h, flat20 F h t _ _ (by omega), show i + 1 + (k - 20) / 20 = i + k / 20 by omega, show (k - 20) % 20 = k % 20 by omega]
theorem pos_eq (h : s.Sh) {c : Cell0 π} {U V} (u : Fin s.t) : ((P0 π s U V).ps (fun i => (cA π).wd ((cA π).cw c) (1 + i.1)) u : ℕ) = KeccakPrograms.I (0 + u, 16 * ((0 + u) % 4), s.nb) (c.1 ⟨6 + (0 + u) / 4, by have := h.num; omega⟩) 0 := by
  have n := h.num
  refine Nat.eq_of_testBit_eq fun b => ?_
  show (Nat.ofBits _ + 2 ^ s.nb * u.1).testBit b = _
  rw [add_comm, Nat.testBit_two_pow_mul_add _ (Nat.ofBits_lt_two_pow _), KeccakPrograms.I, Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  split_ifs with l
  · have : ∀ u : Fin 32, (cA π).wd ((cA π).cw c) (1 + (Fin.ofNat 4 (u / 8)).1) = SlotProgramsModel.q2 (c.1 ⟨6 + u / 8 * 2, by omega⟩) (c.1 ⟨7 + u / 8 * 2, by omega⟩) := fun u => by fin_cases u <;> rfl
    replace this := this ⟨u, by omega⟩; dsimp only at this
    simp only [Nat.testBit_ofBits, l, dif_pos, this, KL.q2_bit, BitVec.testBit_toNat]
    simp [l, l.not_ge]; split_ifs <;> exact congrArg₂ (fun i => (c.1 i).getLsbD) (Fin.ext (by dsimp only; omega)) (by omega)
  · simp [l, not_lt.mp l]
theorem mapM_all {ι α} {F : ι → GK α} {P : α → Prop} (h : ∀ i n, P (F i n).1) : ∀ (I : List ι) n, ∀ x ∈ (I.mapM F n).1, P x
  | [], _ => nofun
  | i :: I, n => by rw [List.mapM_cons]; exact List.forall_mem_cons.2 ⟨h i n, mapM_all h I _⟩
theorem step_var {L b lag n} : ∀ t ∈ (s.step L b lag n).1.1, ∃ v, .var v = t := fun t m => by
  obtain ⟨x, a, b⟩ := List.mem_flatMap.mp m
  exact mapM_all (P := fun x : LV × LV => ∀ t ∈ x.1, ∃ v, .var v = t) (fun i n t m => (List.mem_map.mp (List.mem_of_mem_take m)).imp fun _ y => y.2) _ _ x a t b
theorem th_pow : ∀ i < 64, TH.getD i 0 = thQ ^ i
  | 0, _ => by decide +kernel
  | i + 1, l => by rw [pow_succ, ← th_pow i (by omega)]; exact (by decide +kernel : ∀ i < 63, TH.getD (i + 1) 0 = TH.getD i 0 * thQ) i (by omega)
theorem ek_eq (w) : TowerField.io thQ (.ofNat 64 w) = ek w := by
  rw [ek, qs_eq]; exact (sum_congr rfl fun i m => by have m := mem_range.mp m; rw [th_pow i m, BitVec.getLsbD_ofNat, decide_eq_true m, Bool.true_and]).trans (sum_R 64 _).symm
theorem tk_hn {α β γ ρ j} {sd : Bn π} {t} {F : LV → GK α} {P} {R : α → β → Prop} (h : ∀ x, TK γ ρ sd j (F x) P R) : TK γ ρ sd j (Bind.bind (m := GK) (fun v => (vars v.1 t, v, [], [])) F) P R := fun n => h _ n
theorem tk_cks' {ι α β γ ρ j} {sd : Bn π} {P} {R : α → β → Prop} {H : ι → GK Tm} {l : List ι} {F : LV → GK α} (f : ι → Tm × Tm) (e : ∀ z, H z = ask (.chk (f z).1) >>= fun _ => pure (f z).2)
    (h : (∀ z ∈ l, (cx π ρ).D (f z).1 = 0) → TK γ ρ sd j (F (l.map fun z => (f z).2)) P R) : TK γ ρ sd j (l.mapM H >>= F) P R := by rw [funext e]; exact tk_cks _ _ l h
theorem run_adv {γ ρ sd} {o : γ} {p : AT π γ} : ∀ l v j b, Run ρ sd o l v j b (.send 0 fun m => .coin 0 fun c => adv m c p) → Run ρ sd o l v j b p
  | [], _, _, _, h => by cases h
  | .step a _ :: l, _, _, _, h => by simp only [Run] at h ⊢; split_ifs at h ⊢; exacts [h, run_adv l _ _ _ h]
  | .seed _ :: l, _, _, _, h => fun x => run_adv l _ _ _ (h x)
  | .qry .. :: l, _, _, _, h => fun w x y => by obtain ⟨k, e, -⟩ := h w x y; cases e
  | .ar _ :: _, _, _, _, h | .cap _ :: _, _, _, _, h | .stm _ :: _, _, _, _, h => h
variable (h : s.Sh) (H : HN π s pm inst dU d0) (J : 25 ≤ π.J)
attribute [local irreducible] NL.step gb gx NL.mx lgb mid qT gaT rr TowerProofs.NL.front SP.gad readF cmb
include h H J
theorem body_run {ρ} (c : Cell0 π) {px} (L : ∀ i, ∃ u, ρ i = e u) (hx : ∀ i < 8, px i = (cx π ρ).D (g (1 :: (((vars 0 (4 + s.CK + s.xq)).take (4 + s.xq)).map (vm 0)).take 4 ++ [.con (ek s.id)]) i) ∧ px (8 + i) = (cx π ρ).D (g ((((vars 0 (4 + s.CK + s.xq)).take (4 + s.xq)).map (vm 0)).drop 4) i)) {K} (hK : K = (cx π ρ).dl (((vars 0 (4 + s.CK + s.xq)).drop s.xq).drop 4))
    (x : Holds (fun _ _ => 0) ρ (s.body (vars 0 (4 + s.CK + s.xq)) (n1 s)).2.2.2) :
    Run ρ c.2 (oOf π s ρ) (s.body (vars 0 (4 + s.CK + s.xq)) (n1 s)).2.2.1 (n1 s).1 0 [] (pV (P0 π s (dU K) (d0 K)) fV ((N0 π s pm inst).front dK px) fun j : Fin (s.r1 + 1) => halves ((cS π).wd ((cS π).cw c) j)) := by
  obtain ⟨hD, h0, h1, h2, h3⟩ := H ρ K
  have n := h.num; have ml : s.ML = 16 := by simp [NL.ML, h.md]
  have k1 : s.kd + s.rho - 1 = 16 * s.HH + s.r1 := by omega
  have me : ∀ gl sw, s.mid (vars 0 (4 + s.CK + s.xq)) gl sw s.endG = s.mid (vars 0 (4 + s.CK + s.xq)) gl sw pure >>= s.endG := fun _ _ => by unfold mid; simp only [bind_assoc, pure_bind]
  have st := fun p => tk_step (ρ := ρ) (sd := c.2) (j := 0) h.md (L := s.kd + s.rho - 1) (b := s.gx 10) (lag := 4) (f := pure) (P := fun k => .send 0 fun m => .coin 0 fun c => k (m, c)) (R := fun y (z : _ × Cell0 π) => Got ρ (s.kd + s.rho - 1) (s.gx 10) y z.1 z.2)
    (gx_ok (b := 8) (by decide +kernel)).2 (fun y m c G _ _ _ _ _ u => u _ G) (n1 s) ((((NL.R ((2 * s.rho + s.ML + 3) / (s.ML + 4))).mapM s.sE >>= fun sw => s.mid (vars 0 (4 + s.CK + s.xq)) (glT s).1 sw s.endG) (glT s).2.1).2.2.1) (fun z => adv z.1 z.2 p) (oOf π s ρ)
  simp only [bind_pure] at st
  refine run_adv _ _ _ _ (st _ (holds_app x).1 fun z G => ?_); clear st
  obtain ⟨gm, c0⟩ := z; dsimp only at G ⊢
  replace G : Got ρ (16 * s.HH + s.r1) (8 + s.mx) (glT s).1 gm c0 := by rw [← k1, ← (gx_ok (a := 10) (b := 8) (by decide +kernel)).1]; exact G
  replace x := (holds_app (holds_app x).2).2
  obtain ⟨ns, t20, hns⟩ : ∃ ns, NL.R ((2 * s.rho + s.ML + 3) / (s.ML + 4)) = List.range' 0 ns ∧ 2 * s.rho ≤ 20 * ns := ⟨_, List.range_eq_range', by rw [ml]; omega⟩
  have sw : swT s = _ := rfl
  rw [swT] at sw; rw [t20] at x ⊢; nth_rw 2 [t20] at sw
  refine (run_seed ml ns 0 _).2 fun w => ?_
  replace w : ∀ k < 20 * ns, (cx π ρ).D (g (swT s) k) = e (c.2 (.ofNat _ (k / 20)) (.ofNat 25 (k % 20))) := fun k l => by
    rw [D_g, swT, t20, dl, List.map_flatten, show List.map (List.map _) _ = _ from w, flat20 _ (by simp [KeccakPrograms.lanes]) ns 0 k l, zero_add]
    have : k % 20 < 20 := by omega
    simp [KeccakPrograms.lanes, List.getD, -List.ofFn_succ, List.getElem?_take_of_lt this, show k % 20 < 25 by omega, Fin.ofNat, Nat.mod_eq_of_lt (show k % 20 < 25 by omega)]
  have sv : ∀ j : Fin (s.r1 + 1), halves ((cS π).wd ((cS π).cw c) j) = (oOf π s ρ).1 j := fun j => by
    rw [hv, oOf, Coin.wd, dif_pos (show j.1 < (cS π).n from show j.1 < 10 * (π.J + 1) by omega)]; dsimp only
    rw [w _ (by omega), w _ (by omega), KeccakPrograms.lo_e, KeccakPrograms.lo_e, show 2 * j.1 / 20 = j / 10 by omega, show (2 * j.1 + 1) / 20 = j / 10 by omega, show 2 * j.1 % 20 = 2 * (j % 10) + 0 by omega, show (2 * j.1 + 1) % 20 = 2 * (j % 10) + 1 by omega]
    exact congrArg₂ _ (congrArg _ (SlotProgramsModel.lo_q2 ..)) (congrArg _ (SlotProgramsModel.hi_q2 ..))
  beta_reduce at x ⊢; rw [← glT] at x; rw [me] at x ⊢
  have mt := mid_tr (γ := (Fin (s.r1 + 1) → Sd × Sd) × List Q) (sd := c.2) (j := 0 + ns) (sw := ((List.range' 0 ns).mapM s.sE (glT s).2.1).1) h hD h0 h1 h2 G hx
  rw [funext sv]; refine mt _ _ (eV (P0 π s (dU K) (d0 K)) fV (oOf π s ρ).1 gm) _ (holds_app x).1 fun r q => ?_
  obtain ⟨z1, z2, z3, v, l, oL, oU, v', oA, c2, q1, qU, q2, q3, q4, q5, r1, r2, r3, r4⟩ := q
  replace x := (holds_app x).2
  generalize s.mid _ _ _ pure _ = y at *
  obtain ⟨z, ⟨n2, _⟩⟩ := y; obtain ⟨_, ⟨_, _, m2⟩, _, o⟩ := r
  dsimp only at *; subst r1 r2 r3 r4
  rw [← List.append_nil (s.endG z n2).2.2.1]
  unfold endG at x ⊢; unfold eV; rw [show NL.R s.t = List.range' 0 s.t from List.range_eq_range'] at x ⊢
  refine TK.bind (τ := Unit) (R' := fun _ _ => True) (U := fun cs k => if cV (P0 π s (dU K) (d0 K)) (oOf π s ρ).1 gm ((N0 π s pm inst).co oL.1 oU.1 ((cx π ρ).D z.b), (oA.1, (cx π ρ).D z.ze, m2), (fun i => (cA π).wd ((cA π).cw c2) (1 + i.1), (cA π).wd ((cA π).cw c2) 0), o) cs then k () else .rej) (tk_qry s.t 0 _ fun u => ?_) (fun W cs a => ?_) n2 [] (fun _ => fV ((oOf π s ρ).1, gm)) _ x fun _ _ => ?_
  · obtain ⟨v, a, -⟩ := q4.ans
    have e : g z.g2.2 (6 + (0 + u) / 4) = .var (v + (6 + (0 + u) / 4)) := by simp [a, g, vars, show 6 + u.1 / 4 < 25 by omega]
    refine ⟨_, e, pos_eq h u |>.trans ?_⟩
    rw [show s.dd + s.cf = s.nb from rfl, show ρ _ = (cx π ρ).D (g z.g2.2 (6 + (0 + u) / 4)) by rw [e]; rfl, show (cx π ρ).D (g z.g2.2 _) = _ from q4.ln ⟨_, by omega⟩, KeccakPrograms.lo_e]
  · refine tk_hn fun hn => ?_
    beta_reduce
    refine tk_cks' (fun x : LV × ℕ => s.qT { z with hn := hn } x.1 x.2) ?_ fun b => ?_
    · rintro ⟨_, _⟩; with_reducible rfl
    intro n4 l k o x y
    beta_reduce; rw [if_pos]; exact y () trivial
    refine h3 { z with hn := hn } W _ gm c0 m2 c2 _ _ oL oU v' oA _ cs _ _ (by simp [z1, vars]) (z1 ▸ hK) (z3 ▸ G) (z3 ▸ ?_) (fun j => ?_) q1 qU q2 q3 q4 q5 a.1 a.2 (fun i u => b (_, i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [a.1, u]))) (x.1 _ (.head _))
    · intro y m; obtain ⟨t, m', rfl⟩ := List.mem_map.mp m; obtain ⟨v, rfl⟩ := step_var t m'; exact L v
    · rw [show FT.sw _ = swT s from z2.trans sw.symm, oOf]; dsimp only; rw [w _ (by omega), w _ (by omega), KeccakPrograms.lo_e, KeccakPrograms.lo_e]; exact ⟨rfl, rfl⟩
  · obtain ⟨t, rfl⟩ := G.msg; exact congrArg (IOP.ret <| Prod.mk _ ·) (List.take_left' ((dl_len _).trans G.len))
omit h H J in
attribute [local irreducible] body in
theorem evs_eq : ∃ A : List _, A.length = (NL.R (s.nblk s.nc)).length ∧ s.evs = A.map .cap ++ .stm (4 + s.CK + s.xq) :: (s.body (vars 0 (4 + s.CK + s.xq)) (n1 s)).2.2.1 ∧ s.cks = (s.body (vars 0 (4 + s.CK + s.xq)) (n1 s)).2.2.2 := by
  obtain ⟨A, la, ea⟩ := s.cap_eq (NL.R (s.nblk s.nc)) (0, 0)
  have gen : ∀ (r : GK Unit) (X : GK PUnit) (B : LV → GK Unit) n A m n', r = (X >>= fun _ => ev1 (fun _ => .stm n) n 0 >>= B) → X (0, 0) = (PUnit.unit, (0, m), A, []) → n' = (0 + n, m + 0) →
      (r (0, 0)).2.2.1 = A ++ .stm n :: (B (vars 0 n) n').2.2.1 ∧ (r (0, 0)).2.2.2 = (B (vars 0 n) n').2.2.2 := by
    rintro _ X B n A m _ rfl e rfl
    show (X _).2.2.1 ++ ((_ >>= B) (X _).2.1).2.2.1 = _ ∧ (X _).2.2.2 ++ ((_ >>= B) (X _).2.1).2.2.2 = _
    rw [e]; exact ⟨rfl, rfl⟩
  rw [show NL.evs = fun s => (s.run (0, 0)).2.2.1 from rfl, show NL.cks = fun s => (s.run (0, 0)).2.2.2 from rfl]
  exact ⟨A, la, gen _ _ _ _ _ _ _ s.run_eq ea rfl⟩
omit H in
theorem nl_safe (K) (x : Leaf.Dg) (z : List TowerField.K) (u)
    (col : ∀ c, (∃ k sl I, c ∈ (s.G pm k sl I).map (·.1)) ∨ (256 * pm 0 + 168 ≤ c ∧ c < 256 * pm 0 + 168 + 16) → inst (c / 256) < 2 ^ s.NI ∧ c % 256 < 200) {zb cap n} (hn : n ≤ 2 ^ s.NI) (hb : ∀ b < cap, inst b < 2 ^ s.NI)
    (lin : ∀ I sl, 36 ≤ sl → s.G pm 0 sl I = []) : (IOP.coin 0 fun c => pV (P0 π s (dU K) (d0 K)) fV ((N0 π s pm inst).front dK fun i => TowerField.io thQ ((1#64 :: Leaf.D.l x ++ [BitVec.ofNat 64 s.id, 0#64, 0#64] ++ z).getD i 0#64)) fun j : Fin (s.r1 + 1) => halves ((cS π).wd ((cS π).cw c) j)).Safe (1 / 2 ^ (132 + s.mx))
    (fun T o => let w := wOf π s pm inst dU d0 K T o; Leaf.Sat Leaf.RealLg (256 * pm 0 + 168) zb cap (CellTableRel.glue n (s.G pm)) w ∧ Leaf.d4 w (256 * pm 0 + 168 + 1) = x ∧ w (256 * pm 0 + 168 + 5) = .ofNat 64 s.id ∧ ∀ i < 8, i < s.xq → w (256 * pm 0 + 168 + (8 + i)) = z.getD i 0#64) [u] := by
  have S := nlS (c := cA π) (c' := cS π) (cb := s.cb) (nr := s.CLB) (ZN := s.ZN) (xq := s.xq) dK (fun m i => lo (m.getD i 0)) dF (dU K) (d0 K) (Nat.find_spec h.cert)
    ⟨le_rfl, show s.r1 < 10 * (π.J + 1) by have := h.num; omega⟩ mx8 (by have := h.num; omega) col (zb := zb) hn hb lin x (.ofNat 64 s.id) z
  replace S := (IOP.safe_bind (Φ := fun T o => let w := wOf π s pm inst dU d0 K T o
    Leaf.Sat Leaf.RealLg (256 * pm 0 + 168) zb cap (CellTableRel.glue n (s.G pm)) w ∧ Leaf.d4 w (256 * pm 0 + 168 + 1) = x ∧ w (256 * pm 0 + 168 + 5) = .ofNat 64 s.id ∧ ∀ i < 8, i < s.xq → w (256 * pm 0 + 168 + (8 + i)) = z.getD i 0#64) _ fV _).mpr (S.mono le_rfl fun T o _ y => by
      have : wOf π s pm inst dU d0 K T (o.1, o.2.take (16 * s.HH + s.r1)) = wOf π s pm inst dU d0 K T o := congrArg (fun f => wd inst ((N0 π s pm inst).bits (8 * s.CX + 4 + 16) f))
        (ex_take (P0 π s (dU K) (d0 K)) (fun m n i l => congrArg (fun x => TowerField.io thQ (lo x)) (by simp [List.getD, List.getElem?_take_of_lt l])) T o _ rfl)
      show _ ∧ _; rw [this]; exact y)
  exact V_safe (P0 π s (dU K) (d0 K)) fV (by positivity) (φ := fun c (j : Fin (s.r1 + 1)) => halves ((cS π).wd ((cS π).cw c) j)) (fun c => rd0 (cS π) (fun w (j : Fin (s.r1 + 1)) => halves (w j)) c) S u
attribute [local irreducible] pV body ek vm in
/-- soundness of treeK for NL, given the value statements -/
theorem safeK (ok : Ok (s.evs.drop (s.nblk s.nc + 1)) (4 + s.CK + s.xq))
    (col : ∀ c, (∃ k sl I, c ∈ (s.G pm k sl I).map (·.1)) ∨ (256 * pm 0 + 168 ≤ c ∧ c < 256 * pm 0 + 168 + 16) → inst (c / 256) < 2 ^ s.NI ∧ c % 256 < 200) {zb cap n} (hn : n ≤ 2 ^ s.NI) (hb : ∀ b < cap, inst b < 2 ^ s.NI)
    (lin : ∀ I sl, 36 ≤ sl → s.G pm 0 sl I = []) : (treeK (π := π) (s.nblk s.nc) s.evs (2 * s.t) s.cks).Safe (1 / 2 ^ (132 + s.mx)) (fun T a => let w := exW π s pm inst dU d0 T a
      Leaf.Sat Leaf.RealLg (256 * pm 0 + 168) zb cap (CellTableRel.glue n (s.G pm)) w ∧ (Leaf.d4 w (256 * pm 0 + 168 + 1)).l.map e = a.1 ∧ w (256 * pm 0 + 168 + 5) = .ofNat 64 s.id ∧
        4 + s.xq ≤ a.2.length ∧ ∀ i < 8, i < s.xq → e (w (256 * pm 0 + 168 + (8 + i))) = a.2.getD (4 + i) 0) [] := by
  obtain ⟨A, la, e1⟩ := evs_eq (s := s)
  have br := fun ρ c px L hx K hK => body_run (ρ := ρ) h H J c (px := px) L hx (K := K) hK
  generalize s.body (vars 0 (4 + s.CK + s.xq)) (n1 s) = yb at e1 br
  replace la : A.length = s.nblk s.nc := by simpa [NL.R] using la
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ (132 + s.mx) := by positivity
  rw [e1.1, List.drop_append, List.drop_of_length_le (by simp [la]), List.length_map, la, Nat.add_sub_cancel_left] at ok
  rw [treeK, IOP.safe_bind, e1.1]
  refine cap_safe e0 (fun cp u lc => ?_) A 0 [] _ (by rintro rfl; simp [nblk] at la; omega) (by omega) nofun
  simp only [KeccakPrograms.iop]; split_ifs with f; exact coin_all e0 fun _ => trivial
  obtain ⟨cp, rfl⟩ := lc.ex
  obtain ⟨x, r, rfl⟩ : ∃ (x : Leaf.Dg) (r : List _), cp = x.l ++ r := by
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ := cp <;> first | exact ⟨⟨a, b, c, d⟩, r, rfl⟩ | (simp at f; try omega)
  generalize hv : (#[] : Array Q) ++ ((x.l ++ r).map e).take (4 + s.CK + s.xq) = v
  have vl : v.toList = ((x.l ++ r).map e).take (4 + s.CK + s.xq) := by simp [← hv]
  have vs : v.size = 4 + s.CK + s.xq := by rw [← Array.length_toList, vl, List.length_take_of_le (not_lt.mp f)]
  refine le_trans (Nat.cast_le.mpr (card_le_card fun c m => ?_)) (nl_safe (dU := dU) (d0 := d0) (zb := zb) h J ((v.toList.drop s.xq).drop 4) x (r.take s.xq) u col hn hb lin)
  simp only [mem_filter, mem_univ, true_and] at m ⊢
  refine fun y => m ((run_safe e0 _ v _ 0 [] _ (vs ▸ ok) (vl ▸ fun z k => lc z (List.mem_of_mem_take k)) y).mono le_rfl fun T a _ q => ?_)
  obtain ⟨a1, ⟨t, a2⟩, a3, a4⟩ := q
  unfold finK; split_ifs with k; swap; trivial
  have ex : Ext a.2 (rOf s a.2) := fun i l => List.getD_append _ _ _ _ l
  have dv : (cx π (rOf s a.2)).dl (vars 0 (4 + s.CK + s.xq)) = v.toList := (dl_vars ..).trans (Ext.vals (v := #[]) ex ⟨t, by simpa using a2⟩ vs).symm
  rw [show v.size = (n1 s).1 from vs.trans (zero_add _).symm] at a4
  have vr : ∀ i < s.xq, v.toList.getD (4 + i) 0 = e ((r.take s.xq).getD i 0#64) := fun i l => by
    rw [vl, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getD_eq_getElem?_getD, List.getElem?_take_of_lt l, List.getElem?_map, List.getElem?_append_right (Nat.le_add_right 4 i), show 4 + i - x.l.length = i from Nat.add_sub_cancel_left ..]; cases r[i]? <;> rfl
  refine (fun this => ?_) (a4 _ _ ex (br (rOf s a.2) c _ (fun i => ?_) (fun i l => ⟨?_, ?_⟩) ((v.toList.drop s.xq).drop 4) (by rw [← dv]; simp only [dl, List.map_drop]) (by rw [← e1.2]; exact (epsilon_spec k).2)))
  · show _ ∧ _; rw [exW, show a.2.take _ = v.toList by rw [← a2]; exact List.take_left' vs]
    exact ⟨this.1, by rw [this.2.1, a1]; rfl, this.2.2.1, by rw [← a2, List.length_append, Array.length_toList]; omega, fun i l k => by rw [this.2.2.2 i l k, ← vr i k, ← a2, List.getD_append _ _ _ _ (by rw [Array.length_toList]; omega)]⟩
  · rw [rOf, List.getD_eq_getElem?_getD]; cases q : (_ ++ _ : List Q)[i]?; exact ⟨0, rfl⟩
    exact (List.mem_append.mp (List.mem_of_getElem? q)).elim (a3 _) fun m => let ⟨u, _, e⟩ := List.mem_map.mp m; ⟨u, e.symm⟩
  · have : ∀ i < 4, (cx π (rOf s a.2)).D (vm 0 (.var i)) = TowerField.io thQ (x.l.getD i 0) := fun i l => vm0 _ _ (by
      rw [show Tm.var i = g (vars 0 (4 + s.CK + s.xq)) i by simp [g, vars, show i < 4 + s.CK + s.xq by omega], D_g, dv, vl, add_assoc, add_comm]; interval_cases i <;> rfl)
    rw [← List.map_take, List.take_take, min_eq_left (Nat.le_add_right ..), show (vars 0 (4 + s.CK + s.xq)).take 4 = [.var 0, .var 1, .var 2, .var 3] by rw [add_assoc, add_comm]; rfl]
    interval_cases i
    exacts [TowerField.io_one _, (this 0 (by omega)).symm, (this 1 (by omega)).symm, (this 2 (by omega)).symm, (this 3 (by omega)).symm, ek_eq s.id, TowerField.io_zero _, TowerField.io_zero _]
  · rw [show List.getD _ (8 + i) 0#64 = (r.take s.xq).getD i 0#64 by rw [add_comm]; rfl]
    by_cases k : i < s.xq
    · rw [show g (List.drop 4 _) i = vm 0 (g (vars 0 (4 + s.CK + s.xq)) (4 + i)) by simp [g, vars, List.getElem?_take_of_lt (show 4 + i < 4 + s.xq by omega), show 4 + i < 4 + s.CK + s.xq by omega]]
      exact (vm0 _ _ (by rw [D_g, dv, vr i k])).symm
    · rw [show g (List.drop 4 _) i = 0 from List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]; exact TowerField.io_zero _
#print axioms safeK
end TowerProofs.ReferenceVerifier.GeneratorTree
