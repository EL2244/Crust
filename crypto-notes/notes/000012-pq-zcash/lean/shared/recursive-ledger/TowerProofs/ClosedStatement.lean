import TowerProofs.UniformCellCoins
import TowerProofs.KeccakLaneJoin
import TowerProofs.SuccinctWeights
/-! The closed statement over Q: built constants, built coins, certified levels, built layout; conclusion = SlotProgramsModel.Prog.Rows for every client. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps
attribute [local irreducible] instFintypeQ
theorem Sys.plain_safe' {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] (dK : Msg → ℕ → K) {s : Src K Cell} {ε} (hs : s.OK ε) {Y : Sys K} {ni fi nJ W}
    (hf : ∀ l, ∀ i < 4, ∀ d < 128, ∀ e < 2 ^ Y.ne, Y.low nJ W l i d e ≠ 0 → ∃ I < 2 ^ ni, fi I = (i, d, e)) {top : Cell → Option (Fin (ni + 13) → K)} (ht : Draw ε ((ni + 13 : ℕ) / Fintype.card K) top) {n}
    (h : ¬ Y.Rows nJ W n) : Safe ε (fun c => ∃ j ≤ n, (c j).False nJ W) (chal top fun c => Y.players dK s ni fi n (List.ofFn c) 0) := by
  have nz : ∀ l T, (∀ i d e x, T i d e x ≠ 0 → Y.low nJ W l i d e x ≠ 0) → Y.Nz T → ∃ y < 2 ^ (ni + 13), Sys.fT ni fi T y ≠ 0 := fun l T t ⟨i, hi, d, hd, e, he, x, hx, h⟩ => by
    obtain ⟨I, a, q⟩ := hf l i hi d hd e he fun z => t _ _ _ _ h (congrFun z x)
    exact ⟨I + 2 ^ ni * x, by rw [pow_add]; nlinarith, by rwa [Sys.fT, (dm a x).1, (dm a x).2, q]⟩
  by_cases lo : ∃ j ≤ n, Y.Nz (Y.outs (Y.low nJ W j))
  · exact safe_chal0 hs.1 fun c => Sys.players_safe dK hs _ _ _ (by simp) (.inr (lo.imp fun j a => ⟨a.1, nz j _ (fun _ _ _ _ y z => y (by simp [Sys.outs, z])) a.2⟩))
  exact safe_chal ht _ (eq_nz (nz _ _ (fun _ _ _ _ => id) (by by_contra y; exact h ⟨y, fun l hl z => lo ⟨l, hl, z⟩⟩))) fun c y => Sys.players_safe dK hs _ _ _ (by simp)
    (.inl fun e => y (by simpa [mle_eq, ip] using e.symm))
namespace Coin
variable {Cell S Msg : Type} [Fintype Cell] (c : Coin Cell)
noncomputable def lv (X R nv k t dp gq gf a0 d D G np : ℕ) (H : Type) [Fintype H] (π : (ℕ → Q) → H) (eta : H → ℕ → List Q) (dec : S → ℕ → Q) : LvX Q Cell S :=
  { c := rs cbQ (2 ^ dp) k nv, R, nv, np, t, a0, d, D, G, H, Q := Fin ((t + 3) / 4) → Q, pin := c.rd (gf + X) π, eta, fch := c.rd (gf + X) (· 0), ps := psQ t dp, dec,
    qch := c.rd gq fun w => (fun i => w (t + i), fun j => w (if j < np then t + (t + 3) / 4 + j else j - np)),
    lp := gf + X + 64 * (np * (R + nv)), lf := gf + X + 64, lq := gq + 64 * (t + (t + 3) / 4 + np), ge := fun x => tenE 0 ((List.range nv).map fun b => (1, om cbQ (x / 2 ^ b))) }
/-- uniform pins, coded pins (level 0), no pins -/
noncomputable def lvU (p : LvC) (dp : ℕ) := c.lv (S := S) p.X p.R p.nv p.k p.t dp p.gq p.gf p.a0 p.d p.D 0 (p.R + 3) (Fin (p.R + 3) → Fin (p.R + p.nv) → Q) (fun w a i => w (i + (p.R + p.nv) * a)) (etaU (p.R + 3) (p.R + p.nv))
noncomputable def lvC (p : LvC) (dp : ℕ) := c.lv (S := S) p.X p.R (8 + 2 + (p.nv - 10)) p.k p.t dp p.gq p.gf p.a0 p.d p.D 0 (p.R + 6) (Fin (p.R + 6) → (Fin (p.R + 8) → Q) × (Fin (p.nv - 10) → Q))
  (fun w a => (fun i => w (i + (p.R + p.nv) * a), fun i => w (p.R + 10 + i + (p.R + p.nv) * a))) (etaC (p.R + 6) (p.R + 8) (p.nv - 10) (om cbQ))
noncomputable def lvF (p : UdC) (dp : ℕ) := c.lv (S := S) p.X p.R p.nv p.k p.t dp p.gq p.gf p.a0 p.d 0 p.G 0 Unit (fun _ => ()) fun _ _ => []
def Fit (X R nv n k t gq gf dp : ℕ) : Prop := n = 2 ^ dp ∧ 10 ≤ dp ∧ dp ≤ 32 ∧ 1 < k ∧ k ≤ 2 ^ nv ∧ t < 2048 ∧ gq ≤ 128 ∧ gf + X ≤ 128 ∧ R + nv ≤ 64 ∧ 4096 ≤ c.n ∧ R ≤ 16
theorem dq {X t np gq} (h : t < 2048 ∧ np ≤ 32 ∧ gq ≤ 128 ∧ 4096 ≤ c.n) : Draw (1 / 2 ^ (128 + X)) (2 ^ gq / 2 ^ (128 + X))
    (c.rd gq fun w => ((fun i : Fin ((t + 3) / 4) => w (t + i)), fun j : Fin (np + t) => w (if j < np then t + (t + 3) / 4 + j else j - np))) :=
  c.draw2 (t + ·) (fun j => if j < np then t + (t + 3) / 4 + j else j - np) (by
    rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> (try split_ifs at e) <;> first | omega | (congr; omega))
    ⟨fun _ _ => by omega, fun _ _ => by split_ifs <;> omega⟩ h.2.2.1 (by positivity) (by rw [mul_one_div])
theorem df (g X : ℕ) : (2 : ℝ) ^ g / 2 ^ 128 ≤ 2 ^ (g + X) * (1 / 2 ^ (128 + X)) := by simpa only [card_Q, Nat.cast_pow, Nat.cast_ofNat] using dd g X le_rfl
theorem ix {m a b i j : ℕ} (h : i < m) (l : j < m) (e : i + m * a = j + m * b) : a = b ∧ i = j := by
  have := congrArg (· % m) e; simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt l] at this
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega), this⟩
variable {c} {dp : ℕ} (dec : S → ℕ → Q)
theorem lvU_ok {p : LvC} (o : p.ok = true) (m : p.mn = 1 ∧ p.md = p.n) (f : c.Fit p.X p.R p.nv p.n p.k p.t p.gq p.gf dp) :
    (∃ θ, (c.lvU p dp dec).toLv.OK (1 / 2 ^ (128 + p.X)) θ) ∧ (c.lvU p dp dec).Exact := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, fa, fb⟩ := f
  have n : 2 ^ dp ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos f3
  have len : ∀ η, ∀ q < p.R + 3, (etaU (K := Q) (p.R + 3) (p.R + p.nv) η q).length = p.R + p.nv := fun η q l => by simp [etaU, l]
  have pin := (c.draw (π := fun w (a : Fin (p.R + 3)) (i : Fin (p.R + p.nv)) => w (i + (p.R + p.nv) * a)) (fun x : Fin (p.R + 3) × Fin (p.R + p.nv) => x.2 + (p.R + p.nv) * x.1) (Equiv.curry _ _ _) (fun _ => rfl) (fun a b e => by have := ix a.2.2 b.2.2 e; exact Prod.ext (Fin.ext this.1) (Fin.ext this.2))
      (fun x => by have := x.1.2; have := x.2.2; nlinarith) f8 (by positivity) (df _ _))
  exact ⟨⟨_, Lv.ok_of_cert card_Q p o (c.lvU p dp dec).toLv ⟨rfl, rfl, f1.symm, rfl, rfl, rfl, rfl, rfl⟩ (Nat.succ_ne_zero _) (rs_dist cantorQ n f5) len (psQ_len f6) (fun h l g s z => kill_U (np := p.R + 3) (R := p.R) f5 l s z)
    (fun a l I i => by rw [m.1, m.2, f1, Nat.cast_one, mul_one_div]; exact psQ_pr f6 ⟨f2, f3⟩ a l I i) f4
    pin (c.one (by omega) f8 (by positivity) (df _ _)) (c.dq ⟨f6, by omega, f7, fa⟩)⟩,
    fun x l => ge_ext _ _ _ _ (l.trans_le n), len⟩
theorem lvC_ok {p : LvC} (o : p.ok = true) (m : p.mn = 1 ∧ p.md = p.n) (v : 10 ≤ p.nv) (f : c.Fit p.X p.R p.nv p.n p.k p.t p.gq p.gf dp) :
    (∃ θ, (c.lvC p dp dec).toLv.OK (1 / 2 ^ (128 + p.X)) θ) ∧ (c.lvC p dp dec).Exact := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, fa, fb⟩ := f
  have n : 2 ^ dp ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos f3
  have e : 8 + 2 + (p.nv - 10) = p.nv := by omega
  have len : ∀ η, ∀ q < p.R + 6, (etaC (p.R + 6) (p.R + 8) (p.nv - 10) (om cbQ) η q).length = p.R + (8 + 2 + (p.nv - 10)) := fun η q l => by simp [etaC, l]; omega
  have pin := (c.draw (π := fun w (a : Fin (p.R + 6)) => ((fun i : Fin (p.R + 8) => w (i + (p.R + p.nv) * a)), fun i : Fin (p.nv - 10) => w (p.R + 10 + i + (p.R + p.nv) * a))) (fun x : Fin (p.R + 6) × (Fin (p.R + 8) ⊕ Fin (p.nv - 10)) => x.2.elim (·.1) (p.R + 10 + ·.1) + (p.R + p.nv) * x.1)
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _)) (fun _ => rfl) (by
        rintro ⟨a, i | i⟩ ⟨b, j | j⟩ e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> have := ix (by omega) (by omega) e <;> first | omega | (congr <;> omega))
      (by rintro ⟨a, i | i⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> have := Nat.mul_le_mul f9 a.2.le <;> omega) f8 (by positivity) (df _ _))
  exact ⟨⟨_, Lv.ok_of_cert card_Q p o (c.lvC p dp dec).toLv ⟨rfl, e, f1.symm, rfl, rfl, rfl, rfl, rfl⟩ (Nat.succ_ne_zero _) (rs_dist cantorQ n (e.symm ▸ f5)) len (psQ_len f6)
    (fun h l g s z => kill_C (np := p.R + 6) (R := p.R) (a := 8) (b := p.nv - 10) (w := om cbQ) (fun a x b y => om_inj cantorQ 5 (by norm_num) a (by simp at x; omega) b (by simp at y; omega)) (e.symm ▸ f5) l (by rw [card_Q]; show p.R - 1 + _ ≤ _; omega) s z)
    (fun a l I i => by rw [m.1, m.2, f1, Nat.cast_one, mul_one_div]; exact psQ_pr f6 ⟨f2, f3⟩ a l I i) f4
    pin
    (c.one (by omega) f8 (by positivity) (df _ _)) (c.dq ⟨f6, by omega, f7, fa⟩)⟩, fun x l => ge_ext _ _ _ _ (l.trans_le n), len⟩
theorem lvF_ok {p : UdC} (o : p.ok) (f : c.Fit p.X p.R p.nv p.n p.k p.t p.gq p.gf dp) : (∃ θ, (c.lvF p dp dec).toLv.OK (1 / 2 ^ (128 + p.X)) θ) ∧ (c.lvF p dp dec).Exact := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, fa, fb⟩ := f
  exact ⟨⟨_, Lv.ok_of_ud card_Q p o cantorQ _ ⟨by rw [f1]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (psQ_len f6) (fun a l I i => by rw [f1]; exact psQ_pr f6 ⟨f2, f3⟩ a l I i)
    (c.one (by omega) f8 (by positivity) (df _ _)) (c.dq ⟨f6, by omega, f7, fa⟩)⟩, fun x l => ge_ext _ _ _ _ (l.trans_le (Nat.pow_le_pow_right two_pos f3)), fun _ _ l => absurd l (Nat.not_lt_zero _)⟩
@[irreducible] noncomputable def cdQ := (span_of_indep tfQ_indep fun c _ => tfQ_fix c).choose
theorem cdQ_ok : (∀ a c, Bit (cdQ a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, tfQ c * cdQ a c := by unfold cdQ; exact (span_of_indep tfQ_indep fun c _ => tfQ_fix c).choose_spec
variable (c)
noncomputable def top (X ne : ℕ) : Cell → Option (Sys.Top Q ne) := c.rd (8 + X) fun w => (w 16, fun i => w (9 + i), fun i => w (17 + i), fun i => w (1 - i), fun i => w (8 - i))
noncomputable def core (X : ℕ) (dK : Msg → ℕ → Q) (Y : Sys Q) (nJ : ℕ) (L0 : LvX Q Cell S) (Ls : List (LvX Q Cell S)) : Core Q Msg Cell S :=
  ⟨dK, c.src X, lcQ, split, tfQ, cdQ, Y, c.top X Y.ne, 3, 1, nJ, L0.toLv, Ls.map (·.toLv)⟩
theorem top_ok {X ne : ℕ} (x : X ≤ 12) (m : 4096 ≤ c.n) (y : ne ≤ 114) : Draw (1 / 2 ^ (128 + X)) ((142 + ne) / Fintype.card Q) (c.top X ne) := by
  have := c.draw (g := 8 + X) (π := fun w => ((w 16, fun i => w (9 + i), fun i => w (17 + i), fun i => w (1 - i), fun i => w (8 - i)) : Sys.Top Q ne)) (Sum.elim (fun _ : Unit => 16) (Sum.elim (fun i : Fin 6 => 9 + i) (Sum.elim (fun i : Fin ne => 17 + i) (Sum.elim (fun i : Fin 2 => 1 - i) fun i : Fin 7 => 8 - i))))
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr
        ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))))))) (fun _ => rfl)
      (by rintro (a | a | a | a | a) (b | b | b | b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega))
      (by rintro (a | a | a | a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega) (by omega) (by positivity) (dd 8 X (a := 142 + ne) (by exact_mod_cast (by omega : 142 + ne ≤ 2 ^ 8)))
  unfold top; convert this
theorem core_ok {X} {dK : Msg → ℕ → Q} {Y : Sys Q} {nJ} {L0 : LvX Q Cell S} {Ls n k nv} (x : X ≤ 12) (m : 4096 ≤ c.n) (y : Y.Bits ∧ Y.ne ≤ 114) (e : L0.c = rs cbQ n k nv ∧ L0.R + L0.nv = 6 + nJ)
    (d : ∀ t ρ, L0.dec t ρ ^ 2 ^ 32 = L0.dec t ρ) (o : ∃ θ, L0.toLv.OK (1 / 2 ^ (128 + X)) θ) (h : Chain (1 / 2 ^ (128 + X)) L0.toLv (Ls.map (·.toLv))) :
    (c.core X dK Y nJ L0 Ls).OK (1 / 2 ^ (128 + X)) :=
  ⟨c.src_ok x (by omega), lcQ_ok, y.1, c.top_ok x m y.2,
    by show 1 + (3 + 1) ≤ 9; norm_num, tfQ_indep, cdQ_ok.1, cdQ_ok.2, by show ∀ x I, L0.c.gen x I ^ _ = L0.c.gen x I; rw [e.1]; exact rs_fix cantorQ _ _ _, d, e.2, o, h⟩
/-- A merge node with skip layers. Remaining hypotheses: decidable facts on format and program, and that the evaluators are the exact table values. -/
theorem mergeQ {X} (dK : Msg → ℕ → Q) (pub : S → ℕ → ℕ → Q) {L : KL} {P : SlotProgramsModel.Prog} {A : Clms Q} {TB : T2 Q} {L0 : LvX Q Cell S} {Ls} (lag)
    (h : (c.core X dK (L.sys P) L.nJ L0 Ls).OK (1 / 2 ^ (128 + X))) (hL : ∀ l ∈ L0 :: Ls, l.Exact) (x : X ≤ 12 ∧ 64 ≤ c.n ∧ A.kv + L.g ≤ 16 ∧ L.n ≤ 30) (hP : L.OK P A TB) (hA : A.OK)
    {e : SysE Q} (he : e.Exact (L.sys P) lcQ L.nJ) {g : S → SlotE Q} (hg : ∀ s, (g s).Exact (L.slot P) (L.x (pub s)) L.nJ ∧ (g s).ExactA A L.n) :
    IOP.Safe (1 / 2 ^ (128 + X)) (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ ∀ al < 2 ^ L.g, P.Rows (KL.tv A TB) (pub o.1 al) (L.cl ((c.core X dK (L.sys P) L.nJ L0 Ls).X T o) al))
      (VF dK (c.src X) X (runX dK (c.src X) X lcQ L.ne ns e (c.top X L.ne) 3) 3 1 lag (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ L0 Ls fun s =>
        (klaneX dK (c.src X) X L.g L.n (10 + L.ub) (g s) A (c.rd (4 + X) fun w => (fun i => w (L.g + i), fun i => w i)) (c.rd (5 + X) fun w => (fun i => w i, w L.n))).bind fun k => .ret fun _ => k) [] :=
  vf_sim h (fun _ _ => rfl) rfl rfl hL (run_sim he) (fun s => (klane_sim (hg s).1 (hg s).2).bind fun _ _ y => sim_ret fun _ => y) _ _ _
    (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨y.1, fun _ a => KL.join _ hP (fun _ _ => h.cd _ _) a y.2.1 y.2.2.1 y.2.2.2⟩)
      (Core.soundS h (fun _ w n => Sys.run_safe _ h.Y w h.C h.s h.top n) (R := fun s W => (L.slot P).Rows (L.x (pub s)) L.nJ W ∧ ∀ j < 2 ^ L.g, A.Holds L.n ((L.slot P).val ((L.slot P).env (L.x (pub s)) L.nJ W j) 3))
        fun W _ s n => ((L.slot P).klane_safe _ _ _ _ _ h.s hA
          (c.draw2 (b := L.g) (L.g + ·) id (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e <;> first | omega | (congr; omega)) ⟨fun _ _ => by omega, fun i (_ : i < L.g) => by show i < _; omega⟩
            (by omega) (by positivity) (dd 4 X (by show (A.kv : ℝ) + L.g ≤ _; exact_mod_cast x.2.2.1)))
          (c.draw (Sum.elim (fun i : Fin L.n => i.1) fun _ : Unit => L.n) ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.funUnique _ _))) (fun _ => rfl)
            (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
            (by omega) (by positivity) (dd 5 X (by show (L.n : ℝ) + 2 ≤ _; exact_mod_cast (by omega : L.n + 2 ≤ 2 ^ 5)))) n).bind fun _ a => ⟨0, one_pos, a⟩))
theorem fiP_surj {ne nt} (h : 4 ≤ ne) : ∀ i < 4, ∀ d < 128, ∀ e < 2 ^ ne, eN ne e < 2 ^ nt → ∃ I < 2 ^ (9 + nt), fiP ne (9 + nt) I = (i, d, e) := fun i a d b e l m => by
  obtain ⟨k, rfl⟩ : ∃ k, ne = k + 4 := ⟨ne - 4, by omega⟩
  have a1 := brev_lt 3 ((i + 4 * d) % 8); have a2 := brev_lt nt (eN (k + 4) e); have a3 := brev_lt 6 ((i + 4 * d) / 8)
  refine ⟨brev 3 ((i + 4 * d) % 8) + 8 * (brev nt (eN (k + 4) e) + 2 ^ nt * brev 6 ((i + 4 * d) / 8)), by rw [pow_add]; nlinarith, ?_⟩
  simp only [fiP, Nat.add_sub_cancel_left, Nat.add_sub_cancel, show 9 + nt - 6 = 3 + nt by omega, pow_add 2 3, ← Nat.div_div_eq_div_mul, show 2 ^ 3 = 8 from rfl, dm (show _ < 8 from a1), dm a2,
    brev_brev m, brev_brev (show (i + 4 * d) % 8 < 2 ^ 3 by omega), brev_brev (show (i + 4 * d) / 8 < 2 ^ 6 by omega)]
  refine Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) ?_)
  simp only
  rw [eN, Nat.add_sub_cancel, add_comm (_ * 2 ^ k), mul_comm _ (2 ^ k), (dm (brev_lt _ _) _).1, (dm (brev_lt _ _) _).2, brev_brev (Nat.mod_lt _ (by positivity)),
    brev_brev (Nat.div_lt_of_lt_mul (by rwa [← pow_add])), Nat.mod_add_div]
/-- Any layer argument (lay refines lay', which is sound), a lane with claims or without. -/
theorem nodeQ {X} (dK : Msg → ℕ → Q) (pub : S → ℕ → ℕ → Q) {L : KL} {P : SlotProgramsModel.Prog} {A : Clms Q} {TB : T2 Q} {L0 : LvX Q Cell S} {Ls} (lag) {lay lay'}
    (h : (c.core X dK (L.sys P) L.nJ L0 Ls).OK (1 / 2 ^ (128 + X))) (hL : ∀ l ∈ L0 :: Ls, l.Exact) (x : X ≤ 12 ∧ 64 ≤ c.n ∧ A.kv + L.g ≤ 16 ∧ L.n ≤ 30) (hP : L.OK P A TB) (hA : A.OK)
    (h1 : Sim (fun a b => ∀ j, (a j).Rep L.nJ (b j).v (b j).U (b j).w 0) lay lay')
    (h2 : ∀ W, (∀ J u, Bit (W J u)) → ¬ (L.sys P).Rows L.nJ W 3 → Safe (1 / 2 ^ (128 + X)) (fun c : ℕ → Claim Q => ∃ j ≤ 3, (c j).False L.nJ W) lay')
    {g : S → SlotE Q} (hg : ∀ s, (g s).Exact (L.slot P) (L.x (pub s)) L.nJ ∧ (g s).ExactA A L.n) (z : P.clm = [] → L.n + L.g ≤ 32) :
    IOP.Safe (1 / 2 ^ (128 + X)) (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ ∀ al < 2 ^ L.g, P.Rows (KL.tv A TB) (pub o.1 al) (L.cl ((c.core X dK (L.sys P) L.nJ L0 Ls).X T o) al))
      (VF dK (c.src X) X lay 3 1 lag (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ L0 Ls fun s =>
        (if P.clm = [] then plainX dK (c.src X) X L.g L.n (10 + L.ub) (g s) (c.rd (5 + X) fun w => (fun i => w i, fun i => w (L.n + i))) else
        klaneX dK (c.src X) X L.g L.n (10 + L.ub) (g s) A (c.rd (4 + X) fun w => (fun i => w (L.g + i), fun i => w i)) (c.rd (5 + X) fun w => (fun i => w i, w L.n))).bind fun k => .ret fun _ => k) [] := by
  by_cases e : P.clm = [] <;> simp only [e, if_true, if_false]
  · have hP' : L.OK P { A with Tb := 0, vs := fun _ => none } TB := ⟨hP.inb, hP.nu, hP.ne, hP.ct, hP.term, hP.cls, by simp [e]⟩
    exact vf_sim h (fun _ _ => rfl) rfl rfl hL h1 (fun s => (plain_sim (hg s).1).bind fun _ _ y => sim_ret fun _ => y) _ _ _
      (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨y.1, fun _ a => have r := KL.join _ hP' (fun _ _ => h.cd _ _) a y.2.1 y.2.2 (fun _ _ _ _ => by simp [rd1, TowerProofs.rd, ip]); ⟨r.1, r.2.1, by simp [SlotProgramsModel.Prog.Tru, e]⟩⟩)
        (Core.soundS h h2 (R := fun s W => (L.slot P).Rows (L.x (pub s)) L.nJ W) fun W _ s n => ((L.slot P).plain_safe _ _ _ _ h.s
          (c.draw2 (a := L.n) (b := L.g) id (L.n + ·) (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e <;> first | omega | (congr; omega))
            ⟨fun i (_ : i < L.n) => by show i < _; omega, fun _ _ => by have := z e; omega⟩ (by omega) (by positivity) (dd 5 X (by show (L.n : ℝ) + L.g ≤ _; exact_mod_cast z e))) (by simpa [Slot.Rows, core] using n)).bind fun _ a => ⟨0, one_pos, a⟩))
  exact vf_sim h (fun _ _ => rfl) rfl rfl hL h1 (fun s => (klane_sim (hg s).1 (hg s).2).bind fun _ _ y => sim_ret fun _ => y) _ _ _
    (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨y.1, fun _ a => KL.join _ hP (fun _ _ => h.cd _ _) a y.2.1 y.2.2.1 y.2.2.2⟩)
      (Core.soundS h h2 (R := fun s W => (L.slot P).Rows (L.x (pub s)) L.nJ W ∧ ∀ j < 2 ^ L.g, A.Holds L.n ((L.slot P).val ((L.slot P).env (L.x (pub s)) L.nJ W j) 3))
        fun W _ s n => ((L.slot P).klane_safe _ _ _ _ _ h.s hA
          (c.draw2 (b := L.g) (L.g + ·) id (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e <;> first | omega | (congr; omega)) ⟨fun _ _ => by omega, fun i (_ : i < L.g) => by show i < _; omega⟩
            (by omega) (by positivity) (dd 4 X (by show (A.kv : ℝ) + L.g ≤ _; exact_mod_cast x.2.2.1)))
          (c.draw (Sum.elim (fun i : Fin L.n => i.1) fun _ : Unit => L.n) ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.funUnique _ _))) (fun _ => rfl)
            (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
            (by omega) (by positivity) (dd 5 X (by show (L.n : ℝ) + 2 ≤ _; exact_mod_cast (by omega : L.n + 2 ≤ 2 ^ 5)))) n).bind fun _ a => ⟨0, one_pos, a⟩))
/-- h1, h2 of nodeQ for plain layers on 9 + nt instance bits; instances outside the cube carry no false row -/
theorem plainQ {X} (dK : Msg → ℕ → Q) {L : KL} {P : SlotProgramsModel.Prog} {nt} (x : X ≤ 12 ∧ 64 ≤ c.n ∧ nt ≤ 10 ∧ 4 ≤ L.ne ∧ L.C * 2 ^ L.g ≤ 2 ^ nt ∧ P.ct.size ≤ 128 * L.C) {e : PlE Q}
    (he : e.Exact (L.sys P) (9 + nt) (fiP L.ne (9 + nt)) L.nJ) (lab) : ∃ lay', Sim (fun a b => ∀ j, (a j).Rep L.nJ (b j).v (b j).U (b j).w 0)
      (chalL lab (c.rd (5 + X) fun w (i : Fin (9 + nt + 13)) => w i) fun k => playersX dK (c.src X) X (9 + nt) ns e 3 (List.ofFn k) 0) lay' ∧
    ∀ W, (∀ J u, Bit (W J u)) → ¬ (L.sys P).Rows L.nJ W 3 → Safe (1 / 2 ^ (128 + X)) (fun c : ℕ → Claim Q => ∃ j ≤ 3, (c j).False L.nJ W) lay' := by
  refine ⟨_, sim_chal fun _ => players_sim he _ _ _, fun W _ n => Sys.plain_safe' dK (c.src_ok x.1 x.2.1) (fun l i a d b y m z => fiP_surj x.2.2.2.1 i a d b y m (by_contra fun q => z ?_)) ?_ n⟩
  · have dead : ¬ eN L.ne y / 2 ^ L.g < L.C := fun t => q (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).mp t) x.2.2.2.2.1)
    have w : ∀ l, (L.sys P).wv L.nJ W l i d y = 0 ∧ (L.sys P).ct l i d y = 0 := fun l => ⟨funext fun _ => by simp only [Sys.wv, KL.sys, n4, if_neg dead]; rfl, funext fun u => by
      simp only [KL.sys, n4]; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; split_ifs <;> simp [Rows.plane, toK]⟩
    clear z
    induction l with
    | zero => rfl
    | succ l ih => funext u; simp only [Sys.low, Sys.form, w, ih, ip, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  · have := c.draw (g := 5 + X) (π := fun w (i : Fin (9 + nt + 13)) => w i) (fun i : Fin (9 + nt + 13) => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity)
      (dd 5 X (a := (9 + nt + 13 : ℕ)) (by exact_mod_cast (by omega : 9 + nt + 13 ≤ 2 ^ 5)))
    convert this
end Coin
#print axioms Coin.nodeQ
#print axioms Coin.plainQ
#print axioms Coin.core_ok
#print axioms Coin.lvC_ok
end TowerProofs
