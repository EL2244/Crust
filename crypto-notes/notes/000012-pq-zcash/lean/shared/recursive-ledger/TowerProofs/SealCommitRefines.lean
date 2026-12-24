import TowerProofs.SealCommitment
import TowerProofs.PlainSealSoundness
/-! The commitment on values refines opnA, and follows its schedule. -/
open Finset Polynomial
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier.VO
open IP VP IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell α β γ : Type} [Fintype Cell] (c : Coin Cell) (dK : Msg → ℕ → Q)
def cnT (g : ℕ) (F : (ℕ → Q) → IOP Msg Cell Msg γ) : IOP Msg Cell Msg γ := .send 0 fun _ => .coin 0 fun y => if ∀ i < g, (c.tw y).bit i = false then F (c.wd (c.cw y)) else .rej
def rdl (l nw : ℕ) : List ℕ → (List (ℕ → Q) → IOP Msg Cell Msg γ) → IOP Msg Cell Msg γ
  | [], k => k []
  | x :: s, k => .read l x fun m => rdl l nw s fun u => k (tr dK nw m :: u)
def tree (x : Msg) : VO → IOP Msg Cell Msg (Msg × List (List Q) × (ℕ → Q))
  | ret z y => .ret (x, z, y) | rej => .rej
  | rcv n k => .send (2 * n) fun m => tree x (k (tr dK n m))
  | cn g n k => cnT c g fun w => tree x (k (trunc n w))
  | com k => .commit 0 (tree x (k ()))
  | rds l nw s k => rdl dK l nw s fun u => tree x (k u)
theorem rd_then {g} (π : (ℕ → Q) → α) (k : α → IP Msg Cell β) (F : β → IOP Msg Cell Msg γ) : (chal (c.rd g π) k).andThen F = cnT c g fun w => (k (π w)).andThen F := by
  simp only [chal, andThen, cnT, Coin.rd]; congr; funext _; congr; funext y; split_ifs <;> rfl
theorem tree_lift {X x} (p : VP α) (F : α → VO) : tree c dK x (lift X p F) = (VP.ip dK (c.src X) p).andThen fun a => tree c dK x (F a) := by
  induction p <;> simp only [lift, tree, VP.ip, andThen, Coin.src, rd_then, trunc, Nat.one_pos, if_true, Fin.is_lt, zero_ne_one, if_false, *] <;> rfl
theorem run_tree {C : Cx Msg Cell} (tv : ∀ t, C.tv (4 + t) = tb4 t) {x Z v} : ∀ (p : VO) l o, (∀ i < o + len l, Z i = C.ρ (v + i)) → run Z p l o = true → ∃ a, C.Run (tree C.c C.dK x p) (ins l (v + o)) (x, a) := fun p => by
  have ct : ∀ {o n m}, (∀ i < m, Z i = C.ρ (v + i)) → o + n ≤ m → tr C.dK n (C.enc (C.vals (v + o) n)) = cut Z o n := fun z h => funext fun i => by
    unfold tr trunc cut; split; swap; rfl
    rw [z _ (by omega)]; simp [C.dec, Cx.vals, add_assoc, *]
  induction p with
  | ret => rintro (_ | _) _ _ ⟨⟩; exact ⟨_, .ret⟩
  | rej => rintro _ _ _ ⟨⟩
  | rcv n _ ih =>
    rintro (_ | ⟨_ | _ | _ | _, l⟩) o z e <;> simp only [run, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at e
    obtain ⟨rfl, e⟩ := e; rw [len, ← add_assoc] at z
    exact (ih _ _ _ z e).imp fun _ r => .snd (by rwa [ct z (by omega), add_assoc])
  | cn g n _ ih =>
    rintro (_ | ⟨_ | _ | _ | _, l⟩) o z e <;> simp only [run, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at e
    obtain ⟨⟨rfl, rfl⟩, e⟩ := e; rw [len, ← add_assoc] at z
    exact (ih _ _ _ z e).imp fun _ r => .nonce (.coin fun y t w => by
      rw [if_pos t]; dsimp only; rw [add_assoc]; convert r using 3; funext i; unfold trunc cut; split; exacts [by rw [w i ‹_›, z _ (by omega), add_assoc], rfl])
  | com _ ih =>
    rintro (_ | ⟨_ | _ | _ | _, l⟩) o z e <;> simp only [run, Bool.false_eq_true] at e
    exact (ih _ l _ z e).imp fun _ => .com
  | rds a nw s k ih =>
    rintro (_ | ⟨_ | _ | _ | ⟨_, _, t, N, dp, b⟩, l⟩) o z e <;> simp only [run, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at e
    obtain ⟨⟨rfl, rfl, rfl, e1, e2, e3, e4⟩, e⟩ := e; rw [len, ← add_assoc] at z
    refine (ih _ _ _ z e).imp fun y r => ?_
    rename_i a nw
    have : ∀ (q : List (ℕ × LV)) u (F : List (ℕ → Q) → _) R, C.Run (F ((List.range q.length).map fun i => tr C.dK nw (C.enc (C.vals (u + nw * i) nw)))) R (x, y) → C.Run (rdl C.dK a nw (q.map C.pos) F) (.opn a nw q u :: R) (x, y) := fun q => by
      induction q with
      | nil => exact fun _ _ _ => .opn0
      | cons _ _ ih => exact fun u F R r => .opn (ih _ _ _ (by simpa [List.range_succ_eq_map, Function.comp_def, mul_add, add_assoc, add_comm nw] using r))
    rw [tree, ins]
    convert this _ _ _ _ ?_ using 2
    · rw [List.map_map]; refine List.map_congr_left fun i m => ?_
      have m := List.mem_range.mp m
      simp only [Function.comp, Cx.pos, mul_zero, add_zero]
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases u : j < dp
      · rw [Nat.testBit_ofBits_lt _ _ (by simpa), Cx.g_map _ u, Cx.D_tab, tv, tb4, show (j + 64 * (i % 2 + 2 * N)) / 64 % 2 = i % 2 by omega, show (j + 64 * (i % 2 + 2 * N)) / 128 = N by omega, show (j + 64 * (i % 2 + 2 * N)) % 64 = j by omega,
          z _ (by omega), show v + (o - b + i / 2) = v + o - b + i / 2 by omega]
        simp [Cx.dl, den, ev2]
      · rw [Nat.testBit_ofBits_ge _ _ (by simpa using u), Nat.testBit_lt_two_pow (((Nat.mod_lt _ N.succ_pos).trans_le e3).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp u)))]
    · rw [add_assoc, List.length_map, List.length_range]
      rwa [List.map_congr_left fun i m => by rw [add_assoc, ct z (by have := Nat.mul_le_mul_left nw (Nat.succ_le_of_lt (List.mem_range.mp m)); rw [Nat.mul_succ] at this; omega)]]
theorem te (H : ℕ → Q) (p l i) : ten (p :: l) (2 * i) * H (2 * i / 2 ^ (l.length + 1)) = p.1 * (ten l i * H (i / 2 ^ l.length)) ∧ ten (p :: l) (2 * i + 1) * H ((2 * i + 1) / 2 ^ (l.length + 1)) = p.2 * (ten l i * H (i / 2 ^ l.length)) := by
  rw [ten, ten, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, if_pos (by omega), if_neg (by omega), mul_assoc, mul_assoc]; exact ⟨rfl, rfl⟩
theorem f1 (p D i) : gd (fT [p] D) i = p.1 * gd D (2 * i) + p.2 * gd D (2 * i + 1) := by
  have : ∀ j, D.size ≤ j → gd D j = 0 := fun j h => by simp [gd, h]
  rw [fT, fT]; split <;> rw [gd_mk] <;> split
  exacts [by rw [‹p.1 = 1›, one_mul], by rw [this _ (by omega), this _ (by omega)]; simp, rfl, by rw [this _ (by omega), this _ (by omega)]; simp]
theorem ten_ip (H : ℕ → Q) (n) : ∀ (l : List (Q × Q)) (z : List Q) D m, z.length + m = l.length + n → TowerProofs.ip m (folds z fun i => ten l i * H (i / 2 ^ l.length)) (gd D) =
    p2 l z * ∑ h ∈ range (2 ^ n), H h * (eqT (z.drop l.length) (h % 2 ^ (z.length - l.length)) * gd (fT (l.drop z.length) D) (h / 2 ^ (z.length - l.length)))
  | [], z, D, m, e => by
    obtain rfl : n = z.length + m := by simpa using e.symm
    simp only [p2, ten, List.length_nil, pow_zero, Nat.div_one, one_mul, List.drop_zero, List.drop_nil, Nat.sub_zero, fT, pow_add, sum_split, TowerProofs.ip, folds_eq, sum_mul]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i a => by rw [(dm (mem_range.mp a) j).1, (dm (mem_range.mp a) j).2]; ring
  | p :: l, [], D, m, e => by
    obtain rfl : m = l.length + n + 1 := by simp at e; omega
    refine Eq.trans ?_ ((ten_ip H n l [] (fT [p] D) _ (zero_add _)).trans (by simp only [List.length_nil, Nat.zero_sub, List.drop_nil, List.drop_zero]; cases l <;> rfl))
    rw [TowerProofs.ip, sum_pow]; exact sum_congr rfl fun i _ => by simp only [folds_nil, List.length_cons, te, f1]; ring
  | p :: l, r :: z, D, m, e => by
    rw [p2, mul_assoc, List.length_cons, List.length_cons, Nat.add_sub_add_right, List.drop_succ_cons, List.drop_succ_cons, ← ten_ip H n l z D m (by simp at e; omega), folds_cons, TowerProofs.ip, TowerProofs.ip, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [folds_eq, folds_eq, ← mul_assoc, mul_sum]
    exact congrArg (· * _) (sum_congr rfl fun _ _ => by simp only [fold, te, CharTwo.sub_eq_add]; ring)
def Rep (n : ℕ) (A : ℕ → Q) (F : Fn) : Prop := ∀ z D m, z.length + m = n → F z D = TowerProofs.ip m (folds z A) (gd D)
theorem tn_rep (l) {H : ℕ → Q} (h : H 0 = 1) : Rep l.length (fun i => ten l i * H (i / 2 ^ l.length)) (tn l) := fun z D m e => by
  rw [ten_ip H 0 l z D m e, List.drop_eq_nil_of_le (by omega)]; simp [tn, h, eqT]
theorem eq_rep (r : List Q) : Rep r.length (eqT r) (tn (eqL r)) := by
  have := tn_rep (eqL r) (H := eqT []) rfl
  rwa [show (eqL r).length = r.length from List.length_map _, show (fun i => _) = eqT r from funext fun i => by have := ten_eq r [] i; rw [List.append_nil, ten, mul_one] at this; rw [show eqL r = eqP r from rfl, this, ← eqT_app, List.append_nil]] at this
variable {f : Fmt} (cb : f.CB = cbQ)
include cb
theorem gen_rep (n k nv) {x} (h : x < 2 ^ 32) : Rep nv ((rs cbQ n k nv).gen x) (tn (gen f nv x)) := by
  have t : ∀ nv (f : ℕ → Q) I, ten ((List.range nv).map fun b => (1, f b)) I = ∏ b ∈ range nv, if I.testBit b then f b else 1 := fun nv => by
    induction nv with
    | zero => simp [ten]
    | succ n ih =>
      intro f I; rw [List.range_succ_eq_map, List.map_cons, List.map_map, ten, prod_range_succ', mul_comm]
      exact congrArg₂ _ ((ih (fun b => f (b + 1)) _).trans (by simp only [Nat.testBit_succ])) (by rcases Nat.mod_two_eq_zero_or_one I with e | e <;> simp [e])
  have := tn_rep (gen f nv x) (H := 1) rfl
  simpa only [gen, t, List.length_map, List.length_range, Pi.one_apply, mul_one, WeightExact.f_om, cb, rs, if_pos h] using this
theorem gen_ev {nv k x} (h : x < 2 ^ 32) (l : k ≤ 2 ^ nv) (g) : tn (gen f nv x) [] (tb k g) = (cmb XP k g).eval (om cbQ x) := by
  rw [gen_rep cb 0 0 nv h [] _ nv (zero_add _), cmb, eval_finset_sum, TowerProofs.ip, ← sum_subset (range_mono l) fun i _ m => by rw [gd_mk, if_neg (mt mem_range.mpr m), mul_zero]]
  exact sum_congr rfl fun i m => by rw [gd_mk, if_pos (mem_range.mp m), eval_C_mul, XP_om cantorQ nv i ((mem_range.mp m).trans_le l) _ h, mul_comm]; exact congrArg _ (if_pos h)
theorem dc_fix (w j) : gd (dc (SY f) 7 w) j ^ 2 ^ 32 = gd (dc (SY f) 7 w) j := by
  have z : (0 : Q) ^ 2 ^ 32 = 0 := zero_pow (by positivity)
  simp only [dc, sym, SY, gd_mk, VP.sm_eq, if_true, apply_ite (· ^ 2 ^ 32), fr_sum, z, show ∀ i, f.TF i ^ 2 ^ 32 = f.TF i from fun i => by rw [Fmt.TF, cb]; exact tfQ_fix i]
omit cb
theorem hor_eq (a) : ∀ n (g : ℕ → Q), hor a n g = ∑ i ∈ range n, a ^ i * g i
  | 0, _ => rfl
  | n + 1, g => by rw [sum_range_succ', hor, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, ← hor.eq_1 a n fun i => g (i + 1), hor_eq, mul_sum, add_comm]; simp [pow_succ', mul_assoc]
variable (f) (L : Lu) (p : LvC)
@[reducible] noncomputable def lvG (H : Type) [Fintype H] (π : (ℕ → Q) → H) (e : H → ℕ → List Q) : TowerProofs.Lv Q Cell Msg :=
  { c := rs cbQ (L.N + 1) L.k L.nv, R := L.R, nv := L.nv, np := L.np, t := L.t, a0 := p.a0, d := p.d, D := p.D, G := 0, H, Q := Fin ((L.t + 1) / 2) → Q, pin := c.rd (L.gf + f.X) π, eta := e, fch := c.rd (L.gf + f.X) (· 0),
    qch := c.rd L.gq fun w => (fun i => w (L.t + i), fun j => w (if j < L.np then L.t + (L.t + 1) / 2 + j else j - L.np)), ps := psU L.t L.N, dec m := gd (dc (SY f) L.R (tr dK L.nw m)) }
noncomputable abbrev lvU := lvG c dK f L p (Fin L.np → Fin (L.R + L.nv) → Q) (fun w a i => w (i + (L.R + L.nv) * a)) (etaU _ _)
noncomputable abbrev lvC := lvG c dK f L p (Fin L.np → (Fin (L.R + 8) → Q) × (Fin (L.nv - 10) → Q)) (fun w a => (fun i => w (i + (L.R + L.nv) * a), fun i => w (L.R + 10 + i + (L.R + L.nv) * a))) (etaC _ _ _ (om cbQ))
/-- the last level; As = p.a0 -/
@[reducible] noncomputable def sp : Sp Cell Msg := { lvG c dK f { L with gf := 2 } p Unit (fun _ => ()) fun _ _ => [] with r := L.r, As := p.a0, sd := c.rd (L.gf + f.X) fun w j => (w j, w (L.r + 1 + j)), qc := c.rd L.gq fun w i => w i }
def Nm : Prop := L.N < 2 ^ 32 ∧ 1 < L.k ∧ L.k ≤ 2 ^ L.nv ∧ L.t < 2048 ∧ L.gq ≤ 128 ∧ L.gf + f.X ≤ 128 ∧ L.R + L.nv ≤ 64 ∧ L.R ≤ 16
def Ct : Prop := Nm f L ∧ LvC.ok { p with X := f.X, R := L.R, nv := L.nv, n := L.N + 1, k := L.k, t := L.t, gq := L.gq, gf := L.gf, mn := 2 ^ 64 + (L.N + 1), md := (L.N + 1) * 2 ^ 64 } = true
def Cs : Prop := Nm f L ∧ f.X ≤ 12 ∧ L.r < 64 ∧ L.k + L.r ≤ 2 ^ 14 ∧ L.k + 2 * L.r + 1 ≤ p.a0 ∧ L.k + 3 * L.r ≤ p.a0 ∧ ((p.a0 - 1) * (2 ^ 64 + (L.N + 1))) ^ L.t * 2 ^ (128 + f.X) ≤ 2 ^ L.gq * ((L.N + 1) * 2 ^ 64) ^ L.t ∧
  (2 ^ L.R) ^ (L.r + 1) * (L.N + 1).fast_choose (L.k + 2 * L.r + 1) * 2 ^ 128 ≤ 2 ^ L.gf * ((2 ^ 128) ^ (L.r + 1) * (p.a0 - (L.r + 1)).fast_choose (L.k + L.r))
variable {c f L p} (m : 4096 ≤ c.n)
include m
theorem lvG_ok {H} [Fintype H] {π e} (h : Ct f L p) (np : L.np ≠ 0 ∧ L.np ≤ 32) (len : ∀ η, ∀ p < L.np, (e η p).length = L.R + L.nv) (pin : Draw (1 / 2 ^ (128 + f.X)) (2 ^ L.gf / 2 ^ 128) (c.rd (L.gf + f.X) π))
    (kill : ∀ h < L.R, ∀ g, Sup (2 ^ h * L.k) g → g ≠ 0 → (pr fun η => ∀ p < L.np, mle ((e η p).drop (L.R - h)) g = 0) ≤ ((L.R - 1 + L.nv : ℕ) / Fintype.card Q) ^ (L.R + 3)) : ∃ θ, (lvG c dK f L p H π e).OK (1 / 2 ^ (128 + f.X)) θ :=
  have ⟨⟨f1, f4, f5, _, f7, f8, _⟩, o⟩ := h
  ⟨_, Lv.ok_of_cert card_Q _ o _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ np.1 (rs_dist cantorQ f1 f5) len (fun _ => List.length_ofFn.le) kill (fun a _ => psU_pr a) f4 pin (c.one (by omega) f8 (by positivity) (Coin.df _ _))
    (c.draw2 (L.t + ·) (fun j => if j < L.np then L.t + (L.t + 1) / 2 + j else j - L.np) (by
      rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> (try split_ifs at e) <;> first | omega | (congr; omega)) ⟨fun _ _ => by omega, fun _ _ => by split_ifs <;> omega⟩ f7 (by positivity) (by rw [mul_one_div]))⟩
theorem lvU_ok (h : Ct f L p) (np : L.np = L.R + 3) : ∃ θ, (lvU c dK f L p).OK (1 / 2 ^ (128 + f.X)) θ := have ⟨_, _, f5, _, _, f8, _, _⟩ := h.1
  lvG_ok dK m h (by omega) (fun η q l => by simp [etaU, l]) (c.draw (fun x : Fin L.np × Fin (L.R + L.nv) => x.2 + (L.R + L.nv) * x.1) (Equiv.curry _ _ _) (fun _ => rfl) (fun a b e => by have := Coin.ix a.2.2 b.2.2 e; exact Prod.ext (Fin.ext this.1) (Fin.ext this.2))
    (fun x => by have := x.1.2; have := x.2.2; nlinarith) f8 (by positivity) (Coin.df _ _)) fun h l g s z => np ▸ kill_U (np := L.np) f5 l s z
theorem lvC_ok (h : Ct f L p) (np : L.np = L.R + 6) (v : 10 ≤ L.nv) : ∃ θ, (lvC c dK f L p).OK (1 / 2 ^ (128 + f.X)) θ := by
  have ⟨_, _, f5, _, _, f8, f9, _⟩ := h.1
  have e : 8 + 2 + (L.nv - 10) = L.nv := by omega
  refine lvG_ok dK m h (by omega) (fun η q l => by simp [etaC, l]; omega) (c.draw (fun x : Fin L.np × (Fin (L.R + 8) ⊕ Fin (L.nv - 10)) => x.2.elim (·.1) (L.R + 10 + ·.1) + (L.R + L.nv) * x.1)
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _)) (fun _ => rfl) (by
        rintro ⟨a, i | i⟩ ⟨b, j | j⟩ e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> have := Coin.ix (by omega) (by omega) e <;> first | omega | (congr <;> omega))
      (by rintro ⟨a, i | i⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> have := Nat.mul_le_mul f9 a.2.le <;> omega) f8 (by positivity) (Coin.df _ _)) fun h l g s z => ?_
  have := kill_C (np := L.np) (R := L.R) (a := 8) (b := L.nv - 10) (w := om cbQ) (fun a x b y => om_inj cantorQ 5 (by norm_num) a (by simp at x; omega) b (by simp at y; omega)) (e.symm ▸ f5) l (by rw [card_Q]; omega) s z
  rwa [e, show L.np - 3 = L.R + 3 by omega] at this
omit m in
theorem pr_inst {C : Type} (a b : Fintype C) (p : C → Prop) : @pr C a p = @pr C b p := Subsingleton.elim a b ▸ rfl
theorem sp_ok (h : Cs f L p) : (sp c dK f L p).OK (1 / 2 ^ (128 + f.X)) := by
  obtain ⟨⟨f1, _, f5, _, f7, f8, _⟩, x, r, -, a1, a2, q, s⟩ := h
  have d1 := c.draw (π := fun w (j : Fin (L.r + 1)) => (w j, w (L.r + 1 + j))) (fun x : Fin (L.r + 1) ⊕ Fin (L.r + 1) => x.elim (·.1) (L.r + 1 + ·.1)) ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | omega | (congr; omega)) (by rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega) f8 (by positivity) (Coin.df _ _)
  have d2 := c.draw (π := fun w (i : Fin ((L.t + 1) / 2)) => w i) (ε := 1 / 2 ^ (128 + f.X)) (fun i : Fin ((L.t + 1) / 2) => i) (.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) f7 (by positivity) le_rfl
  refine ⟨by positivity, ⟨rfl, f1, f5⟩, ⟨a1, a2⟩, fun b y => d1 b (le_trans (le_of_eq (pr_inst _ _ b)) (y.trans ?_)), c.one (by omega) (by show 2 + _ ≤ _; omega) (by positivity) (Coin.dd 2 _ (by norm_num)), _, psU_pr p.a0, fun b y => d2 b (le_trans (le_of_eq (pr_inst _ _ b)) (y.trans ?_))⟩
  · have : 0 < (p.a0 - (L.r + 1)).choose (L.k + L.r) := Nat.choose_pos (by omega)
    simp only [← Nat.choose_eq_fast_choose] at s
    rw [card_Q, div_pow, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [rs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr s
  · rw [← mul_div_assoc, div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr q
omit m
variable {ε : ℝ} {x : Msg} {T : List (Tab Msg)} {Φ : List (Tab Msg) → β → Prop} {Ψ : List (Tab Msg) → γ → Prop}
theorem cn_sim {g} {F F'} (h : ∀ w, IOP.Safe ε Φ (F' w) T → IOP.Safe ε Ψ (F w) T) (s : IOP.Safe ε Φ (cnT c g F') T) : IOP.Safe ε Ψ (cnT c g F) T := fun m =>
  le_trans (Nat.cast_le.mpr (card_le_card fun y => by simp only [mem_filter, mem_univ, true_and]; refine mt fun t => ?_; split_ifs at t ⊢; exacts [h _ t, trivial])) (s m)
variable {H : Type} [Fintype H] {π : (ℕ → Q) → H} {e : H → ℕ → List Q}
theorem rds_sim {l} : ∀ (s : List (Fin (L.N + 1))) {F : _ → IOP Msg Cell Msg γ} {F' : _ → IOP Msg Cell Msg β}, (∀ u : List (ℕ → Q), u.length = s.length → IOP.Safe ε Φ (F' (u.map fun w => gd (dc (SY f) L.R w))) T → IOP.Safe ε Ψ (F u) T) →
    IOP.Safe ε Φ ((lvG c dK f L p H π e).reads l s F') T → IOP.Safe ε Ψ (rdl dK l L.nw (s.map (·.1)) F) T
  | [], _, _, h => h [] rfl
  | _ :: s, _, _, h => fun a m y => rds_sim s (fun u l => h (_ :: u) (congrArg (· + 1) l)) (a m y)
theorem xs_eq {t N n o} (w : ℕ → Q) (h : o + (t + 1) / 2 ≤ n) : xs t N (trunc n w) o = (psU t N fun i => w (o + i)).map (·.1) :=
  List.ext_getElem (by simp [xs, psU]) fun i a _ => by have : o + i / 2 < n := by simp [xs] at a; omega
                                                       simp [xs, psU, trunc, this]
def pd (P : Pv) : Pd Q := ⟨P.1, P.2.1, P.2.2⟩
def Ln (L : Lu) (P : Pv) : Prop := ∀ j < L.np, (P.1 j).length = L.R + L.nv
theorem pv_ln (w m) : Ln L (pv f L w m) := fun j h => by simp only [pv, eta, if_pos h]; split <;> simp
theorem com_sim (he : ∀ w, e (π w) = eta f L (trunc (L.np * (L.R + L.nv)) w)) (np : L.np ≠ 0) {F : Pv → IOP Msg Cell Msg γ} {F'} (h : ∀ P T, Ln L P → IOP.Safe ε Φ (F' (pd P)) T → IOP.Safe ε Ψ (F P) T)
    (s : IOP.Safe ε Φ ((lvG c dK f L p H π e).com (tr dK (2 * L.np)) F') T) : IOP.Safe ε Ψ (.commit 0 (cnT c (L.gf + f.X) fun w => .send (2 * (2 * L.np)) fun m => F (pv f L (trunc (L.np * (L.R + L.nv)) w) (tr dK (2 * L.np) m)))) T := fun u => by
  have := s u; rw [if_neg np, rd_then] at this
  exact cn_sim (fun w a m => h _ _ (pv_ln _ _) (by have := a m; dsimp only at this; rwa [he] at this)) this
theorem fold_sim (P : Pv) : ∀ n rs v a, Sim (fun a b => a = b ∧ a.1.length = rs.length + n) (VP.ip dK (c.src f.X) (foldV L P n rs v a)) (rounds (c.rd (L.gf + f.X) (· 0)) 0 (fun rs s m r => (quad s.1 (tr dK (2 + L.np) m 0) (tr dK (2 + L.np) m 1) r,
    fun j => s.2 j + (r - (P.1 j).getD rs.length 0) * if rs = [] then P.2.2 j else tr dK (2 + L.np) m (2 + j))) n rs (v, a))
  | 0, _, _, _ => sim_ret ⟨rfl, rfl⟩
  | n + 1, rs, v, a => sim_send fun m => sim_chal (n := 0) fun r => by
    have := fold_sim P n (rs ++ [r]); rw [List.length_append, add_assoc, add_comm _ n] at this
    convert this _ _ using 3
    · split <;> simp [quad, tr, trunc, Cx.tw, CharTwo.sub_eq_add, show 1 < 2 + L.np by omega]
    · funext j; split <;> simp [tr, trunc, CharTwo.sub_eq_add]
theorem q2_sim : ∀ n rs v, Sim (fun a b => a = b ∧ a.1.length = rs.length + n) (VP.ip dK (c.src f.X) (q2 n rs v)) (rounds (c.rd (2 + f.X) (· 0)) 32 (fun _ v m r => quad v (tr dK 2 m 0) (tr dK 2 m 1) r) n rs v)
  | 0, _, _ => sim_ret ⟨rfl, rfl⟩
  | n + 1, rs, v => sim_send fun m => sim_chal (n := 0) fun r => by
    have := q2_sim n (rs ++ [r]); rw [List.length_append, add_assoc, add_comm _ n] at this
    convert this _ using 2; simp [quad, tr, trunc, Cx.tw, CharTwo.sub_eq_add]
theorem lift_sim {δ} {R : α → δ → Prop} {u : VP α} {q F F'} {Ψ} (s : Sim R (VP.ip dK (c.src f.X) u) q) (h : ∀ a b, R a b → IOP.Safe ε Φ (F' b) T → IOP.Safe ε Ψ (tree c dK x (F a)) T) (y : IOP.Safe ε Φ (q.andThen F') T) :
    IOP.Safe ε Ψ (tree c dK x (lift f.X u F)) T := tree_lift c dK u F ▸ (s _ _ ((safe_andThen _ _).mp y)).andThen fun a ⟨b, r, z⟩ => h a b r z
theorem ev_eq (z : List Q) (d) : (sm (eqA z).size fun i => gd (eqA z) i * gd d i) = mle z (gd d) := by simp only [VP.sm_eq, (eqA_ok z).1, gd_eq, mle_eq, TowerProofs.ip]
include cb
theorem qry_sim (n : L.N < 2 ^ 32) {l P z A F v a k Ψ} {k' : _ → _ → IOP Msg Cell Msg β} (hP : Ln L P) (hz : z.length = L.R) (hA : Rep (L.R + L.nv) A F) (h : ∀ A F v, Rep L.nv A F → IOP.Safe ε Φ (k' A v) T → IOP.Safe ε Ψ (tree c dK x (k F v)) T)
    (s : IOP.Safe ε Φ ((lvG c dK f L p H π e).qry l (pd P) z (folds z A) v a k') T) : IOP.Safe ε Ψ (tree c dK x (qryV f L (SY f) l P z F v a k)) T := by
  rw [TowerProofs.Lv.qry, rd_then] at s
  refine cn_sim (fun w s => ?_) s
  have sp : ∀ {ι : Type} (y : List ι) (G : ℕ → Q) (g : ℕ → Q) (u : ι → Q), y.length = L.t → (∀ j < L.np, G j = g j) → (∀ j (h : j < y.length), G (L.np + j) = u y[j]) →
      ∑ j : Fin (L.np + L.t), w (if j.1 < L.np then L.t + (L.t + 1) / 2 + j else j - L.np) * G j = (sm L.np fun j => trunc (L.t + (L.t + 1) / 2 + L.np) w (L.t + (L.t + 1) / 2 + j) * g j) + ls y.zipIdx fun y => trunc (L.t + (L.t + 1) / 2 + L.np) w y.2 * u y.1 := fun y G g u l a b => by
    rw [← sum_range fun j => w (if j < L.np then L.t + (L.t + 1) / 2 + j else j - L.np) * G j, sum_range_add, VP.sm_eq, ls_eq, ← Fin.sum_univ_fun_getElem, ← l, ← List.length_zipIdx (i := 0), sum_range (n := y.zipIdx.length)]
    exact congrArg₂ _ (sum_congr rfl fun j m => by have := mem_range.mp m; simp [trunc, *]) (sum_congr rfl fun j _ => by have : j.1 < y.length := by simpa using j.2
                                                                                                                         simp [trunc, b j this, show j.1 < y.length + (y.length + 1) / 2 + L.np by omega])
  dsimp only [tree]; rw [xs_eq w (by omega)]
  refine rds_sim dK _ (fun u lu s => h _ _ _ (fun r D m t => ?_) (sp u ((lvG c dK f L p H π e).vl z a (u.map fun w => gd (dc (SY f) L.R w))) a (fun y => sm (eqA z).size fun i => gd (eqA z) i * gd (dc (SY f) L.R y) i) (by simpa [psU] using lu) (fun j m => if_pos m) (fun j m => by rw [ev_eq]; simp [TowerProofs.Lv.vl, m]) ▸ s)) s
  rw [← sp ((psU L.t L.N fun i => w (L.t + i)).map (·.1)) (fun j => TowerProofs.ip m (folds r ((lvG c dK f L p H π e).wt (pd P) (psU L.t L.N fun i => w (L.t + i)) j)) (gd D)) (fun j => tn (eqL ((P.1 j).drop L.R)) r D) (fun y => tn (gen f L.nv y) r D) (by simp [psU]) (fun j m' => (congrArg (fun A => TowerProofs.ip m (folds r A) (gd D)) (if_pos m')).trans (eq_rep _ r D _ (by simp [pd, hP j m', t])).symm)
    fun j m => by rw [List.getElem_map, gen_rep cb (L.N + 1) L.k _ (by omega) r D _ t]; simp only [TowerProofs.Lv.wt, add_lt_iff_neg_left, not_lt_zero, if_false, Nat.add_sub_cancel_left]; erw [List.getElem?_eq_getElem (m.trans_eq (List.length_map _))]; rfl, hA _ _ m (by simp; omega), folds_append]
  simp only [TowerProofs.ip, folds_eq, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  exact congrArg _ (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)))
omit cb in
def uy (Z : Lu) (y : ℕ → Q) : (Fin (Z.r + 1) → Q × Q) × (ℕ → Q) := (fun j => (y j, y (Z.r + 1 + j)), fun i => y (2 * (Z.r + 1) + i))
theorem last_sim (o : Cs f L p) {l u s g A F v} {Φ} (hA : Rep (L.R + L.nv) A F) (y : IOP.Safe ε Φ ((sp c dK f L p).last dK l (fun j => (s j, s (L.r + 1 + j)), g) A v) T) :
    IOP.Safe ε (fun T a => a.1 = x ∧ a.2.1 = u ∧ uy L a.2.2 = (fun j => (s j, s (L.r + 1 + j)), g) ∧ Φ T ()) (tree c dK x (lastV f L (SY f) l u s g F v)) T := by
  refine lift_sim dK (q2_sim dK _ _ _) ?_ y
  rintro a _ ⟨rfl, z⟩ y m
  have y := y m; dsimp only at y; rw [rd_then] at y
  refine cn_sim (fun w y => ?_) y
  dsimp only [tree]; rw [xs_eq w (by omega)]; simp only [zero_add]
  refine rds_sim dK (L := { L with gf := 2 }) _ (fun cs _ y => ?_) y
  split; swap; trivial
  next t =>
  have D : gd (tb L.k (tr dK L.k m)) = tr dK L.k m := funext fun i => by rw [gd_mk, tr, trunc]; split <;> rfl
  refine ⟨rfl, rfl, Prod.ext (funext fun j => by simp only [uy]; rw [if_pos (by omega), if_pos (by omega)]) (funext fun i => by simp [uy]), (congrArg (IOP.Safe ε Φ · T) (if_pos ⟨fun q k => ?_, by rw [t.2, hA _ _ L.nv (by simpa using z), D]; rfl⟩)).mp y⟩
  erw [List.zip_map_right] at k; obtain ⟨⟨q, d⟩, k', rfl⟩ := List.mem_map.1 k
  have := of_decide_eq_true (List.all_eq_true.1 t.1 (q.1, d) (by rw [List.zip_map_left]; exact List.mem_map.2 ⟨(q, d), k', rfl⟩))
  have n : q.1 < 2 ^ 32 := q.2.trans_le o.1.1
  rw [gen_ev cb n o.2.2.2.1, gen_ev cb n (nv := 6) o.2.2.1, gen_ev cb n o.1.2.2.1, ev_eq] at this
  refine ⟨this.1.trans ?_, this.2.trans ?_⟩
  · simp only [cmb, eval_finset_sum, eval_C_mul, hor_eq, zv, sum_mul, mul_sum, sum_range (n := L.r + 1)]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring
  · rw [cmb, eval_finset_sum]; exact sum_congr rfl fun i m => by rw [eval_C_mul, XP_om cantorQ L.nv i ((mem_range.mp m).trans_le o.1.2.2.1) _ n]; exact congrArg _ (if_pos n).symm
omit cb in
theorem etaU_eq (h : L.R ≠ 7) (w) : etaU L.np (L.R + L.nv) (fun a i => w (i + (L.R + L.nv) * a)) = eta f L (trunc (L.np * (L.R + L.nv)) w) := funext fun j => by
  unfold etaU eta; dsimp only; split; swap; rfl
  exact List.ext_getElem (by simp) fun i a _ => by simp at a; simp [trunc, show i + (L.R + L.nv) * j < L.np * (L.R + L.nv) by nlinarith]
theorem etaC_eq (h : L.R = 7 ∧ 10 ≤ L.nv ∧ L.np ≤ 32) (w) : etaC L.np (L.R + 8) (L.nv - 10) (om cbQ) (fun a => (fun i => w (i + (L.R + L.nv) * a), fun i => w (L.R + 10 + i + (L.R + L.nv) * a))) = eta f L (trunc (L.np * (L.R + L.nv)) w) := funext fun j => by
  unfold etaC eta; dsimp only; split; swap; rfl
  rw [if_pos h.1, List.map_congr_left (l := List.range _) (f := fun i => trunc _ w (i + (L.R + L.nv) * j)) (g := fun i => w (i + (L.R + L.nv) * j)) fun i a => if_pos (by have := List.mem_range.mp a; nlinarith)]
  obtain ⟨R, nv⟩ := L; obtain ⟨rfl, a, b⟩ := h; dsimp only at *
  obtain ⟨x, rfl⟩ : ∃ x, nv = x + 10 := ⟨nv - 10, by omega⟩
  rw [show List.range (7 + (x + 10)) = List.range (17 + x) by congr 1; omega, List.range_add]
  simp [List.range_succ, List.ofFn_succ, WeightExact.f_om, cb, ← om_shift cantorQ (show j < 2 ^ 32 by omega), sq]
  exact List.ext_getElem (by simp) fun i _ _ => by simp
omit cb
variable (f) in
def Up (Z : Lu) : Lu → List (Lu × LvC) → Prop
  | L, [] => L.k = 2 ^ Z.R * Z.k ∧ L.nv = Z.R + Z.nv
  | L, u :: r => (L.k = 2 ^ u.1.R * u.1.k ∧ L.nv = u.1.R + u.1.nv ∧ Ct f u.1 u.2 ∧ u.1.np = u.1.R + 3 ∧ u.1.R ≠ 7) ∧ Up Z u.1 r
theorem up_ok (m : 4096 ≤ c.n) {Z q} : ∀ r {L p} {H} [Fintype H] {π e}, Up f Z L r → ChainA (sp c dK f Z q) (1 / 2 ^ (128 + f.X)) (lvG c dK f L p H π e) (r.map fun u => lvU c dK f u.1 u.2)
  | [], _, _, _, _, _, _, h => h
  | _ :: r, _, _, _, _, _, _, h => ⟨h.1.1, h.1.2.1, lvU_ok dK m h.1.2.2.1 h.1.2.2.2.1, up_ok m r h.2⟩
include cb
attribute [local irreducible] TowerProofs.Lv.qry TowerProofs.Sp.last qryV lastV SY in
theorem opn_sim {Z q} (o : Cs f Z q) : ∀ r {L p} {H} [Fintype H] {π e l n u P A F v T Φ}, Up f Z L r → L.N < 2 ^ 32 → Ln L P → Rep (L.R + L.nv) A F →
    IOP.Safe ε Φ (opnA dK (sp c dK f Z q) (r.map fun u => lvU c dK f u.1 u.2) (lvG c dK f L p H π e) l n (pd P) A v) T →
    IOP.Safe ε (fun T a => a.1 = x ∧ ∃ z, a.2.1 = u ++ z ∧ Φ T (z, uy Z a.2.2)) (tree c dK x (opnV f (SY f) Z (r.map (·.1)) L l n u P F v)) T := fun r => by
  induction r with
  | nil =>
    intro L p H _ π e l n u P A F v T Φ h N hP hA
    refine lift_sim dK (fold_sim dK P _ _ _ _) ?_
    rintro a _ ⟨rfl, z⟩ y t
    have y := y t; rw [rd_then] at y
    refine cn_sim (fun w y m => ?_) y
    refine qry_sim dK cb (Φ := Φ) (p := p) (π := π) (e := e) (k' := fun A v => ((sp c dK f Z q).last dK n (fun j => (w j, w (Z.r + 1 + j)), tr dK (Z.k + Z.r) m) A v).bind fun _ => .ret ([a.1], fun j => (w j, w (Z.r + 1 + j)), tr dK (Z.k + Z.r) m)) N hP (by simpa using z) hA (fun A F v r y => ?_) (y m)
    rw [show (fun j : Fin (Z.r + 1) => (w j, w (Z.r + 1 + j))) = fun j : Fin (Z.r + 1) => (trunc (2 * (Z.r + 1)) w j, trunc (2 * (Z.r + 1)) w (Z.r + 1 + j)) from funext fun j => by rw [trunc, trunc, if_pos (by omega), if_pos (by omega)]] at y
    exact IOP.Safe.mono le_rfl (fun _ _ _ k => ⟨k.1, _, k.2.1, k.2.2.1 ▸ k.2.2.2⟩) (last_sim dK cb o (h.2 ▸ r) ((IOP.safe_bind _ _ _).mp y))
  | cons U r ih =>
    intro L p H _ π e l n u P A F v T Φ h N hP hA
    refine lift_sim dK (fold_sim dK P _ _ _ _) ?_
    rintro a _ ⟨rfl, z⟩ y
    refine com_sim dK (F := fun P' => tree c dK x (qryV f L (SY f) l P a.1 F a.2.1 a.2.2 (opnV f (SY f) Z (r.map (·.1)) U.1 n (n + 1) (u ++ [a.1]) P'))) (etaU_eq h.1.2.2.2.2) (by have := h.1; omega) (fun P' _ l y => ?_) y
    refine qry_sim dK cb N hP (by simpa using z) hA (fun A F v t y => ?_) y
    exact IOP.Safe.mono le_rfl (fun _ _ _ ⟨k, z, a, b⟩ => ⟨k, _, a.trans (List.append_assoc ..), b⟩) (ih h.2 h.1.2.2.1.1.1 l (h.1.2.1 ▸ t) ((IOP.safe_bind _ _ _).mp y))
#print axioms opn_sim
#print axioms run_tree
end TowerProofs.ReferenceVerifier.VO
