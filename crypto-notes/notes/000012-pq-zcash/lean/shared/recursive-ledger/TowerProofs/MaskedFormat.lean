import TowerProofs.VerifierTermSafe
import TowerProofs.MaskTheorem
/-! The statement for the concrete masked format (g = 0, plain layers, blocks moved up by 4; any decoding un of a column). -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt IP
attribute [local irreducible] instFintypeQ
def shS (P : Slot Q) : Slot Q := { P with pl := fun j c => (P.pl j c).map (· + 2048) }
def shY (Y : Sys Q) : Sys Q := { Y with pl := fun l i d e s => (Y.pl l i d e s).map (· + 2048) }
def shW (n : ℕ) (W : T2 Q) : T2 Q := fun J => rd n W (some (J + 2048))
theorem rd_sh (n) (W : T2 Q) (o u) : rd n W (o.map (· + 2048)) u = rd n (shW n W) o u := by
  cases o with
  | none => rfl
  | some J => simp only [Option.map_some, rd, shW]; split_ifs <;> first | rfl | omega
theorem low_sh (Y n W) : ∀ l, (shY Y).low n W l = Y.low n (shW n W) l
  | 0 => rfl
  | l + 1 => by
    have : (shY Y).wv n W l = Y.wv n (shW n W) l := by funext _ _ _ _; exact rd_sh ..
    funext i d e x; simp only [Sys.low, Sys.form, this, low_sh Y n W l]; rfl
theorem val_sh (P x n W j) : (shS P).val ((shS P).env x n W j) = P.val (P.env x n (shW n W) j) := by
  rw [show (shS P).env x n W j = P.env x n (shW n W) j by funext _ _; exact congrArg (· + _) (rd_sh ..)]; funext k p; rw [Slot.val_eq, Slot.val_eq]; rfl
def pix (nv i : ℕ) : ℕ := if i < 7 then i else if i = 7 then 7 + nv else i - 1
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK un : Msg → ℕ → Q) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q)
noncomputable def lvM (q : Lv) (p : LvC) : LvX Q Cell Msg := c.lv p.X 8 (8 + 2 + (p.nv - 10)) p.k p.t (q.lk + lg q.nco) p.gq p.gf p.a0 p.d p.D 0 14 (Fin 14 → (Fin (8 + 8) → Q) × (Fin (p.nv - 10) → Q))
  (fun w a => (fun i => w (pix p.nv i + (8 + p.nv) * a), fun i => w (17 + i + (8 + p.nv) * a))) (etaC 14 (8 + 8) (p.nv - 10) (om cbQ))
  fun s k => if k < 128 then decQ f 0 7 (un s) k else un s 32
/-- slots of pad i and of the product of pads i, j; word that re-pads a prefix of factors; bits of beta -/
structure Pads where
  lw : ℕ → ℕ
  lp : ℕ → ℕ → ℕ
  ui : List ℕ → ℕ
  gb : ℕ
  rl : List (ℕ × ℕ × ℕ)
variable (D : Pads)
def chain (pre : List ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: l => (x, D.ui (pre ++ [x])) :: chain (pre ++ [x]) l
def facs (k : ℕ) : List ℕ := [2, 0, 3, 1, 5, 4, 7, 6].filterMap ((clms f TB).fa k)
def klp (l : ℕ) : ℕ := (3 - l) * (2 * (9 + f.NT) + 57) + if l < 3 then 4 else 0
noncomputable def mkV : Mk Q Cell (shS ((kl f).slot P)) (clms f TB) where
  ni := 9 + f.NT
  k1 := klp f 0 + 2 * (9 + f.NT) + 33
  k2 := klp f 0 + 2 * (9 + f.NT) + 34 + 2 * (clms f TB).off 8
  k3 := 26 + 3 * f.sp + 2 * lg f.nu
  k4 := 54 + 3 * f.sp + 2 * lg f.nu
  nr := 2 ^ D.gb
  fi := fiP f.NE (9 + f.NT)
  sw i := brev f.sp (D.lw i)
  sp i j := brev f.sp (D.lp i j)
  sq i := 256 * (f.nU - 1) + i
  kl := klp f
  fl k := ((facs f TB k).headD 0, chain D ((facs f TB k).take 1) (facs f TB k).tail)
  zc k pt := mle pt ((clms f TB).Tb k) * ∏ i ∈ range 8, ((clms f TB).fa k i).elim (mle ((clms f TB).chunk pt i) (eqT [])) fun _ => 1
  w1 r := push (range 128) (fun a => et (r.take 9) (384 + a)) fun a => some (blk 0 (384 + a) 0 (f.nU - 1))
  top := c.rd (5 + f.X) fun w i => w i
  c0 := c.rd (4 + f.X) fun w => (fun i => w (f.gg + i), fun i => w i)
  c1 := c.rd (5 + f.X) fun w => (fun i => w i, w f.sp)
  cb := c.rd (D.gb + f.X) (· 0)
  cb2 := c.rd (2 + f.X) (· 0)
  rl := D.rl
/-- the program has the row of the leaf of pads i, j -/
def Leaf (i j : ℕ) : Prop := let F := fun k s => P.form.getD ((KL.sel P k).getD s 0) []
  D.lw i < 2 ^ f.sp ∧ D.lw j < 2 ^ f.sp ∧ D.lp i j < 2 ^ f.sp ∧ ∃ q, P.cls.getD 0 0 ≤ q ∧ q < P.ns ∧ F 2 q = F 3 (D.lp i j) ∧ (F 0 q = F 3 (D.lw i) ∧ F 1 q = F 3 (D.lw j) ∨ F 0 q = F 3 (D.lw j) ∧ F 1 q = F 3 (D.lw i))
def Leafs (k : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | i, x :: l => Leaf f P D (k + i) (k + x.1) ∧ Leafs k x.2 l
structure GoodM (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) : Prop where
  lv : p.ok = true ∧ (p.mn = 1 ∧ p.md = p.n) ∧ 10 ≤ p.nv ∧ Num f q p.X p.R p.nv p.n p.k p.t p.gq p.gf ∧ p.R = 8 ∧ p.nv = f.LN + 9 ∧ Up f p.k p.nv (u :: r) (v :: s)
  two : p.n + (p.D + 4 + ∑ h ∈ range p.R, max 1 (p.th.getD h 1)) * (p.d + 1) ≤ 2 ^ p.gf * (p.d + 1)
  ok : f.CB = cbQ ∧ (kl f).OK P (clms f TB) TB ∧ (clms f TB).OK
  num : f.gg = 0 ∧ f.X ≤ 12 ∧ lg f.clm.length ≤ 16 ∧ f.sp ≤ 30 ∧ f.NT ≤ 10 ∧ f.C ≤ 2 ^ f.NT ∧ D.gb ≤ 8 ∧ 0 < f.fac.length
  cov : ∀ k, Cov D.rl ((facs f TB k).headD 0) (chain D ((facs f TB k).take 1) (facs f TB k).tail)
  ne : ∀ k, facs f TB k = [] → (clms f TB).Tb k = 0
  lf : (∀ l < 4, Leaf f P D (klp f l + 2 * (9 + f.NT + 13)) (klp f l + 2 * (9 + f.NT + 13) + 1)) ∧
    ∀ k, Leafs f P D (klp f 0 + 2 * (9 + f.NT) + 34 + 2 * (clms f TB).off 8) ((facs f TB k).headD 0) (chain D ((facs f TB k).take 1) (facs f TB k).tail)
variable {c f P TB D}
theorem leaf_err {A} (h : (kl f).OK P A TB) {i j} (l : Leaf f P D i j) {ρ} (z : ∀ q < 2 ^ f.sp, (shS ((kl f).slot P)).err ((shS ((kl f).slot P)).val ρ) q = 0) :
    AV.err f.sp (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) ((shS ((kl f).slot P)).val ρ 3) i j = 0 := by
  obtain ⟨a, b, d, q, q1, q2, e, e'⟩ := l
  have ql : q < 2 ^ f.sp := q2.trans_le h.cls.1
  have rq := (KL.row_eq h (s := 0) q1 q2 12 le_rfl (by omega)).2
  have := z _ (brev_lt _ q)
  unfold Slot.err at this
  change ∑ p ∈ range (2 ^ f.sp), _ = _ at this
  rw [sum_eq_single (brev f.sp q) (fun p m n => if_neg fun y => n ?_) (fun n => absurd (mem_range.mpr (brev_lt _ _)) n), if_pos ⟨by simpa [shS, KL.slot, kl, brev_brev ql] using q2, rfl⟩] at this
  · simp only [AV.err, trunc, brev_lt, if_true, Slot.val_eq, shS, KL.slot, kl, brev_brev ql, brev_brev a, brev_brev b, brev_brev d, e, CharTwo.sub_eq_add] at this ⊢
    rcases e' with e' | e' <;> simp only [e'] at this <;> linear_combination this
  · simp only [shS, KL.slot, kl, brev_brev ql, rq, decide_eq_true_eq, pow_zero, Nat.div_one, mul_one] at y m
    replace y := And.intro (of_decide_eq_true y.1) y.2
    obtain ⟨t, k, b1, b2⟩ := KL.cls_ex h y.1
    have r2 := KL.row_eq h b1 b2 12 le_rfl (by omega)
    have := Nat.div_mul_le_self (brev f.sp p) (2 ^ t)
    have := (KL.row_eq h (s := 0) (show P.cls.getD 0 0 ≤ brev f.sp p by omega) y.1 12 le_rfl (by omega)).2
    rw [← brev_brev (mem_range.mp m)]; congr 1; rw [y.2, pow_zero, Nat.div_one, mul_one] at this; exact this.symm
theorem chain_fst : ∀ l pre, (chain D pre l).map (·.1) = l
  | [], _ => rfl
  | _ :: l, _ => congrArg (_ :: ·) (chain_fst l _)
variable {q u r p v s} (h : GoodM f P TB D q u r p v s) (m : 4096 ≤ c.n)
include h m
theorem lvM_ok : (lvM c un f q p).toLv.OK (1 / 2 ^ (128 + f.X)) (fun h => (max 1 (p.th.getD h 1) : ℕ) / 2 ^ 128) ∧ Draw (1 / 2 ^ (128 + f.X))
    ((((2 ^ (q.lk + lg q.nco) : ℕ) : ℝ) / (p.d + 1) + p.D + 2) / Fintype.card Q + ∑ h ∈ range 8, ((max 1 (p.th.getD h 1) : ℕ) : ℝ) / 2 ^ 128 + 2 / Fintype.card Q) (c.rd (p.gf + p.X) (· 0)) := by
  obtain ⟨a, b, d, e, R8, nv, up⟩ := h.lv
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, fa, fb⟩ := e.fit m
  have n := h.num; have hs := c.src_ok n.2.1 (show 64 ≤ c.n by omega); have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  have pin := c.draw (π := fun w (a : Fin 14) => ((fun i : Fin (8 + 8) => w (pix p.nv i + (8 + p.nv) * a)), fun i : Fin (p.nv - 10) => w (17 + i + (8 + p.nv) * a)))
    (fun x : Fin 14 × (Fin (8 + 8) ⊕ Fin (p.nv - 10)) => x.2.elim (fun i : Fin (8 + 8) => pix p.nv i) (fun i : Fin (p.nv - 10) => 17 + i.1) + (8 + p.nv) * x.1)
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _)) (fun _ => rfl) (by
      rintro ⟨a, i | i⟩ ⟨b, j | j⟩ e <;> simp only [Sum.elim_inl, Sum.elim_inr, pix] at e <;> (try split_ifs at e) <;> have := Coin.ix (by omega) (by omega) e <;> first | omega | (congr <;> omega))
    (by rintro ⟨a, i | i⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, pix] <;> have := Nat.mul_le_mul (R8 ▸ f9) a.2.le <;> (try split_ifs) <;> omega) f8 (by positivity) (Coin.df _ _)
  have o := Lv.ok_of_cert card_Q p a (lvM c un f q p).toLv ⟨R8.symm, e', f1.symm, rfl, rfl, rfl, rfl, rfl⟩ (Nat.succ_ne_zero _) (rs_dist cantorQ (Nat.pow_le_pow_right two_pos f3) (e'.symm ▸ f5))
    (fun η k (l : k < 14) => by simp [lvM, Coin.lv, etaC, l]; omega) (psQ_len f6) (fun h l g s z => kill_C (np := 14) (R := 8) (a := 8) (b := p.nv - 10) (w := om cbQ)
      (fun a x b y => om_inj cantorQ 5 (by norm_num) a (by simp at x; omega) b (by simp at y; omega)) (e'.symm ▸ f5) l (by rw [card_Q]; omega) s z)
    (fun a l I i => by rw [b.1, b.2, f1, Nat.cast_one, mul_one_div]; exact psQ_pr f6 ⟨f2, f3⟩ a l I i) f4 pin (c.one (by omega) f8 (by positivity) (Coin.df _ _)) (c.dq ⟨f6, by omega, f7, fa⟩)
  rw [← e.1]
  refine ⟨o, c.one (by omega) f8 (by positivity) (le_trans ?_ (Coin.df p.gf p.X))⟩
  have := h.two; rw [R8, f1] at this
  rw [card_Q, Nat.cast_pow 2 128, Nat.cast_ofNat, ← sum_div, ← add_div, ← add_div]; gcongr
  rw [add_assoc, add_assoc, add_assoc, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
  exact le_of_eq_of_le (by push_cast; ring) ((Nat.cast_le (α := ℝ)).mpr this |>.trans (by push_cast; rfl))
theorem mkV_ok (L0) : (mkV c f P TB D).OK (c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))) (1 / 2 ^ (128 + f.X)) := by
  set N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
  have n := h.num; have hs := c.src_ok n.2.1 (show 64 ≤ c.n by omega); have ne4 : 4 ≤ f.NE := h.ok.2.1.ne.1
  have d0 := c.draw2 (a := lg f.clm.length) (b := f.gg) (g := 4 + f.X) (f.gg + ·) id (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e <;> first | omega | (congr; omega))
        ⟨fun _ (_ : _ < lg f.clm.length) => by omega, fun i _ => by omega⟩ (by omega) (by positivity) (Coin.dd 4 _ (a := lg f.clm.length + f.gg) (by exact_mod_cast (by omega : lg f.clm.length + f.gg ≤ 2 ^ 4)))
  have d1 := c.draw (g := 5 + f.X) (π := fun w => ((fun i : Fin f.sp => w i), w f.sp)) (Sum.elim (fun i : Fin f.sp => i.1) fun _ : Unit => f.sp) ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.funUnique _ _))) (fun _ => rfl)
        (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
        (by omega) (by positivity) (Coin.dd 5 _ (a := f.sp + 2) (by exact_mod_cast (by omega : f.sp + 2 ≤ 2 ^ 5)))
  have d2 := c.one (g := D.gb + f.X) (by omega) (by omega) (by positivity) (Coin.dd _ _ (a := (2 ^ D.gb : ℕ)) (by simp))
  have d3 := c.one (g := 2 + f.X) (by omega) (by omega) (by positivity) (Coin.dd 2 _ (a := (3 : ℕ)) (by norm_num))
  refine ⟨n.1, h.cov, h.ok.2.2, ⟨d0, d1, d2, d3⟩, fun k => ?_, fun ρ z => ⟨fun l => ?_, fun k => ?_⟩, fun W w => ?_⟩
  · have lt : ∀ x ∈ facs f TB k, x < (clms f TB).nf := fun x m => let ⟨_, _, e⟩ := List.mem_filterMap.mp m; (h.ok.2.2.2.2 _ _ _ e).1
    have pr : ∀ (Z t : ℕ → Q) (o : List ℕ), (o.map fun i => ((clms f TB).fa k i).elim (Z i) t).prod = (o.map fun i => ((clms f TB).fa k i).elim (Z i) fun _ => 1).prod * ((o.filterMap ((clms f TB).fa k)).map t).prod := fun Z t o => by
      induction o with
      | nil => simp
      | cons i o ih => rw [List.map_cons, List.prod_cons, ih, List.filterMap_cons, List.map_cons, List.prod_cons]; cases (clms f TB).fa k i <;> simp <;> ring
    have ne := h.ne k
    simp only [mkV]
    refine ⟨⟨?_, fun x m => lt _ (List.mem_of_mem_tail (by have := List.mem_map_of_mem (f := (·.1)) m; rwa [chain_fst] at this))⟩, fun pt t => ?_⟩
    · cases e : facs f TB k; exacts [n.2.2.2.2.2.2.2, lt _ (by simp [e])]
    have := pr (fun i => mle ((clms f TB).chunk pt i) (eqT [])) t [2, 0, 3, 1, 5, 4, 7, 6]
    rw [show (fun y : ℕ × ℕ => t y.1) = t ∘ (·.1) from rfl, ← List.map_map, chain_fst]; rw [← facs] at this
    cases e : facs f TB k with
    | nil => simp [ne e, mle_eq, TowerProofs.ip]
    | cons x l =>
      simp only [e, prod_range_succ, prod_range_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.headD_cons, List.tail_cons] at this ⊢
      linear_combination mle pt ((clms f TB).Tb k) * this
  · by_cases y : l < 4
    · exact leaf_err h.ok.2.1 (h.lf.1 l y) z
    · have := leaf_err h.ok.2.1 (h.lf.1 3 (by norm_num)) z
      rwa [show klp f 3 = klp f l by simp [klp, show 3 - l = 0 by omega]; omega] at this
  · have := h.lf.2 k; simp only [mkV]
    generalize (facs f TB k).headD 0 = i, chain D _ _ = l at this ⊢
    induction l generalizing i with
    | nil => trivial
    | cons x l ih => exact ⟨leaf_err h.ok.2.1 this.1 z, ih _ this.2⟩
  · refine Sys.plain_safe' id hs (fun l i a d b y m z => Coin.fiP_surj ne4 i a d b y m (by_contra fun q => z ?_)) ?_ w
    · have dead : ¬ eN f.NE y / 2 ^ f.gg < f.C := by rw [n.1]; omega
      have ct : P.ct.size ≤ 128 * f.C := h.ok.2.1.ct
      have w : ∀ l, N.Y.wv N.nJ W l i d y = 0 ∧ N.Y.ct l i d y = 0 := fun l => ⟨funext fun _ => by simp only [N, Coin.core, shY, Sys.wv, KL.sys, n4, kl, if_neg dead]; rfl, funext fun u => by
        simp only [N, Coin.core, shY, KL.sys, n4, kl]; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; split_ifs <;> simp [Rows.plane, toK]⟩
      clear z
      induction l with
      | zero => rfl
      | succ l ih => funext u; simp only [Sys.low, Sys.form, w, ih, TowerProofs.ip, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
    · have := c.draw (g := 5 + f.X) (π := fun w (i : Fin (9 + f.NT + 13)) => w i) (fun i : Fin (9 + f.NT + 13) => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity)
        (Coin.dd 5 _ (a := (9 + f.NT + 13 : ℕ)) (by exact_mod_cast (by omega : 9 + f.NT + 13 ≤ 2 ^ 5)))
      exact this
theorem safeM (pub : Msg → ℕ → ℕ → Q) :
    let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) []; let L1 := (c.lvU v (u.lk + lg u.nco) fun m => decQ f 1 v.R (dK m)).toLv; let Lr := (lvs c dK f 2 r s).map (·.toLv)
    IOP.Safe (1 / 2 ^ (128 + f.X)) (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧
      P.Rows (KL.tv (clms f TB) TB) (pub o.1 0) ((kl f).cl (shW (f.LN + 10) (N.bits (lo (ext T o.2.2 (L1 :: Lr) N.L0 0 2 o.2.1)))) 0)) ((mkV c f P TB D).V N (fun x => (kl f).x (pub x)) L1 Lr) [] := by
  intro N L1 Lr
  have o := lvM_ok un h m; have l := h.lv; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  have ch := (lvs_ok dK m 1 (u :: r) (v :: s) (lvM c un f q p).toLv (by show Up f p.k (8 + 2 + (p.nv - 10)) _ _; rw [e']; exact l.2.2.2.2.2.2)).1
  have := Mk.sound (fun x => (kl f).x (pub x)) (mkV_ok dK h m (lvM c un f q p)) (c.src_ok h.num.2.1 (by omega)) ⟨tfQ_indep, Coin.cdQ_ok⟩ o.1
    ⟨rfl, by show 7 + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega⟩ o.2 (rs_fix cantorQ _ _ _)
    (fun t ρ l => ⟨by simp [Coin.core, lvM, Coin.lv], by simp only [Coin.core, lvM, Coin.lv, if_pos l]; exact decQ_fix f h.ok.1 7 _ _⟩) ch
  refine IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, KL.join _ h.ok.2.1 (fun _ _ => rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _) (Nat.two_pow_pos _) ?_ ?_ ?_⟩) this
  · have := y.2.1; simp only [Coin.core, Sys.Rows, low_sh] at this; exact this
  · intro j l; have := y.2.2.1 j l; rw [val_sh] at this; exact this
  · intro j l; have := y.2.2.2 j l; rw [val_sh] at this; exact this
#print axioms safeM
end TowerProofs.ReferenceVerifier
