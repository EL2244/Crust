import TowerProofs.MaskedSealFront
import TowerProofs.ColouredCount
/-! The masked small seal is round-by-round sound and follows its instruction list; the program may depend on the statement. -/
open Finset
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP IndexMaps VP VO Vk Cx Fmt
attribute [local irreducible] instFintypeQ
variable {Msg Cell β : Type} [Fintype Cell] (c : Coin Cell) (dK : Msg → ℕ → Q)
namespace VO
variable (f : Fmt) (L : Lu) (p : LvC)
noncomputable abbrev lvX := lvG c dK f L p (Fin L.np → (Fin (8 + 8) → Q) × (Fin (L.nv - 10) → Q)) (fun w a => (fun i => w (pix L.nv i + (8 + L.nv) * a), fun i => w (17 + i + (8 + L.nv) * a))) (etaC _ _ _ (om cbQ))
/-- certificate of the masked level: two more units in a fold -/
def Cm : Prop := Ct f L p ∧ L.R = 8 ∧ L.np = 14 ∧ 12 ≤ L.nv ∧ L.N + 1 + (p.D + 4 + ∑ h ∈ range 8, max 1 (p.th.getD h 1)) * (p.d + 1) ≤ 2 ^ L.gf * (p.d + 1)
variable {c f L p} {ε : ℝ} {x : Msg} {T : List (Tab Msg)} {Φ : List (Tab Msg) → β → Prop}
theorem qry_sim' (cb : f.CB = cbQ) {H : Type} [Fintype H] {π : (ℕ → Q) → H} {e} (n : L.N < 2 ^ 32) {l P z A} {F : Fn} {v a k Ψ} {k' : _ → _ → IOP Msg Cell Msg β} (hP : Ln L P) (hA : Rep L.nv A fun r => F (z ++ r)) (h : ∀ A F v, Rep L.nv A F → IOP.Safe ε Φ (k' A v) T → IOP.Safe ε Ψ (tree c dK x (k F v)) T)
    (s : IOP.Safe ε Φ ((lvG c dK f L p H π e).qry l (pd P) z A v a k') T) : IOP.Safe ε Ψ (tree c dK x (qryV f L (SY f) l P z F v a k)) T := by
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
    fun j m => by rw [List.getElem_map, gen_rep cb (L.N + 1) L.k _ (by omega) r D _ t]; simp only [TowerProofs.Lv.wt, add_lt_iff_neg_left, not_lt_zero, if_false, Nat.add_sub_cancel_left]; erw [List.getElem?_eq_getElem (m.trans_eq (List.length_map _))]; rfl, show F (z ++ r) D = _ from hA _ _ m t]
  simp only [TowerProofs.ip, folds_eq, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  exact congrArg _ (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)))
theorem lvG_ok' (m : 4096 ≤ c.n) {H} [Fintype H] {π e} (h : Ct f L p) (np : L.np ≠ 0 ∧ L.np ≤ 32) (len : ∀ η, ∀ p < L.np, (e η p).length = L.R + L.nv) (pin : Draw (1 / 2 ^ (128 + f.X)) (2 ^ L.gf / 2 ^ 128) (c.rd (L.gf + f.X) π))
    (kill : ∀ h < L.R, ∀ g, Sup (2 ^ h * L.k) g → g ≠ 0 → (pr fun η => ∀ p < L.np, mle ((e η p).drop (L.R - h)) g = 0) ≤ ((L.R - 1 + L.nv : ℕ) / Fintype.card Q) ^ (L.R + 3)) : (lvG c dK f L p H π e).OK (1 / 2 ^ (128 + f.X)) fun h => (max 1 (p.th.getD h 1) : ℕ) / 2 ^ 128 :=
  have ⟨⟨f1, f4, f5, _, f7, f8, _⟩, o⟩ := h
  Lv.ok_of_cert card_Q _ o _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ np.1 (rs_dist cantorQ f1 f5) len (fun _ => List.length_ofFn.le) kill (fun a _ => psU_pr a) f4 pin (c.one (by omega) f8 (by positivity) (Coin.df _ _))
    (c.draw2 (L.t + ·) (fun j => if j < L.np then L.t + (L.t + 1) / 2 + j else j - L.np) (by
      rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> (try split_ifs at e) <;> first | omega | (congr; omega)) ⟨fun _ _ => by omega, fun _ _ => by split_ifs <;> omega⟩ f7 (by positivity) (by rw [mul_one_div]))
theorem lvX_ok (m : 4096 ≤ c.n) (h : Cm f L p) : ∃ θ, (lvX c dK f L p).OK (1 / 2 ^ (128 + f.X)) θ ∧
    Draw (1 / 2 ^ (128 + f.X)) ((((L.N + 1 : ℕ) : ℝ) / (p.d + 1) + p.D + 2) / Fintype.card Q + ∑ h ∈ range L.R, θ h + 2 / Fintype.card Q) (c.rd (L.gf + f.X) (· 0)) := by
  obtain ⟨h, R8, np, v, this⟩ := h; have ⟨_, _, f5, _, _, f8, f9, _⟩ := h.1
  have e : 8 + 2 + (L.nv - 10) = L.nv := by omega
  refine ⟨_, lvG_ok' dK m h (by omega) (fun η q l => by simp [etaC, l]; omega) (c.draw (fun x : Fin L.np × (Fin (8 + 8) ⊕ Fin (L.nv - 10)) => x.2.elim (fun i : Fin (8 + 8) => pix L.nv i) (fun i : Fin (L.nv - 10) => 17 + i.1) + (8 + L.nv) * x.1)
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _)) (fun _ => rfl) (by
        rintro ⟨a, i | i⟩ ⟨b, j | j⟩ e <;> simp only [Sum.elim_inl, Sum.elim_inr, pix] at e <;> (try split_ifs at e) <;> have := Coin.ix (by omega) (by omega) e <;> first | omega | (congr <;> omega))
      (by rintro ⟨a, i | i⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, pix] <;> have := Nat.mul_le_mul (R8 ▸ f9) a.2.le <;> (try split_ifs) <;> omega) f8 (by positivity) (Coin.df _ _)) fun h l g s z => ?_,
    c.one (by omega) f8 (by positivity) (le_trans ?_ (Coin.df L.gf f.X))⟩
  · have := kill_C (np := L.np) (R := 8) (a := 8) (b := L.nv - 10) (w := om cbQ) (fun a x b y => om_inj cantorQ 5 (by norm_num) a (by simp at x; omega) b (by simp at y; omega)) (e.symm ▸ f5) (R8 ▸ l) (by rw [card_Q]; omega) s z
    rw [R8]; rwa [e, show L.np - 3 = 8 + 3 by omega] at this
  rw [R8, card_Q, Nat.cast_pow 2 128, Nat.cast_ofNat, ← sum_div, ← add_div, ← add_div]; gcongr
  rw [add_assoc, add_assoc, add_assoc, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
  exact le_of_eq_of_le (by push_cast; ring) ((Nat.cast_le (α := ℝ)).mpr this |>.trans (by push_cast; rfl))
theorem etaM_eq (cb : f.CB = cbQ) (h : L.R = 8 ∧ 10 ≤ L.nv ∧ L.np ≤ 32) (w m) : etaC L.np (8 + 8) (L.nv - 10) (om cbQ) (fun a => (fun i => w (pix L.nv i + (8 + L.nv) * a), fun i => w (17 + i + (8 + L.nv) * a))) = (pvM f L (trunc (L.np * (L.R + L.nv)) w) m).1 := funext fun j => by
  unfold etaC pvM; dsimp only; split; swap; rfl
  rw [h.1, List.map_congr_left (l := List.range _) (f := fun i => trunc _ w (pix L.nv i + (8 + L.nv) * j)) (g := fun i => w (pix L.nv i + (8 + L.nv) * j)) fun i a => if_pos (by
    have : pix L.nv i < 8 + L.nv := by have := List.mem_range.mp a; unfold pix; split_ifs <;> omega
    nlinarith)]
  obtain ⟨x, e⟩ : ∃ x, L.nv = x + 10 := ⟨L.nv - 10, by omega⟩
  rw [show List.range (8 + L.nv) = List.range (18 + x) by congr 1; omega, List.range_add]
  simp [List.range_succ, List.ofFn_succ, WeightExact.f_om, cb, ← om_shift cantorQ (show j < 2 ^ 32 by omega), sq]
  exact List.ext_getElem (by simp [e]) fun i _ _ => by simp [pix, show ¬ 18 + i < 7 by omega, show 18 + i ≠ 7 by omega]
theorem fT_eq : ∀ (r : List Q) a m, a.size ≤ 2 ^ (r.length + m) → gd (fT (eqL r) a) = folds r (gd a) ∧ (fT (eqL r) a).size ≤ 2 ^ m
  | [], _, _, h => ⟨rfl, h.trans_eq (by simp)⟩
  | x :: r, a, m, h => by
    have := fT_eq r (fT [(1 + x, x)] a) m (by rw [List.length_cons, add_right_comm, pow_succ] at h; unfold fT fT; split <;> simp only [VP.tb, Array.size_ofFn] <;> omega)
    rwa [show gd (fT [(1 + x, x)] a) = fold x (gd a) from funext fun i => by rw [f1, fold, CharTwo.sub_eq_add]; ring] at this
theorem arF_rep {n a} (h : a.size ≤ 2 ^ n) : Rep n (gd a) (arF a) := fun r D m l => by
  have := fT_eq r a m (l ▸ h)
  rw [arF, VP.sm_eq, ← this.1]; exact sum_subset (range_mono this.2) fun i _ n => by rw [gd_out (not_lt.1 (mt mem_range.2 n)), zero_mul]
variable {Λ : TowerProofs.Lv Q Cell Msg} {θ u g} {P : Pv} (o : Λ.OK ε θ) (he : 0 ≤ ε) (hf : Draw ε ((Λ.c.n / (Λ.d + 1) + Λ.D + 2) / Fintype.card Q + ∑ h ∈ range Λ.R, θ h + 2 / Fintype.card Q) (c.rd (L.gf + f.X) (· 0)))
  (hp : Λ.Pinned θ u (pd P) g) (A : ℕ → Q)
include o hf hp
attribute [local irreducible] Prox in
theorem foM_safe (d) {b : Prop} : ∀ n rs (v : PX) a, Prox Λ θ u (pd P) g (n + 1) rs a → (b → v.ev d ≠ TowerProofs.ip (n + Λ.nv) (folds rs A) (folds rs (lo g))) →
    Safe ε (fun y => Prox Λ θ u (pd P) g 1 y.1 y.2.2 ∧ (b → y.2.1.ev d ≠ TowerProofs.ip (0 + Λ.nv) (folds y.1 A) (folds y.1 (lo g)))) (VP.ip dK (c.src f.X) (foM L P n rs v a))
  | 0, _, _, _, x, y => ⟨x, y⟩
  | n + 1, rs, v, a, x, y => fun m => by
    let w := fun i => if i < (if rs = [] then 2 else 2 + L.np) then dK m i else 0
    refine safe_chal hf _ ((pr_or (q := fun r => b ∧ quad (v.ev d) (w 0 + d v.j) (w 1 + d (v.j + 1)) r = TowerProofs.ip (n + Λ.nv) (fold r (folds rs A)) (fold r (folds rs (lo g)))) fun _ => id).trans
      (add_le_add (prox_step o hp (fun p => w (2 + p)) x) ?_)) fun r z => foM_safe d n _ _ _ (by have := not_not.1 (not_or.1 z).1; simp only [CharTwo.sub_eq_add] at this; exact this) fun t e => z (.inr ⟨t, by rwa [PX.ev_quad, folds_snoc, folds_snoc] at e⟩)
    by_cases e : b; swap; rw [pr_false fun _ y => e y.1]; positivity
    exact (pr_mono fun _ y => y.2).trans (quad_pr (ip_deg _ _ _) (by rw [← ip_succ, add_right_comm]; exact y e) _ _)
theorem f8_safe (R8 : Λ.R = 8) (nv : 12 ≤ Λ.nv) (v : PX) : Safe ε (fun a => a.2.2.2.2.size = 3072 ∧ Prox Λ θ u (pd P) g 0 (a.1 ++ [a.2.1]) a.2.2.2.1 ∧ ((∀ ρ < 128, ∀ i, g (ρ + 128 + 256 * i) = up g i) ∧
      v.ev (fun i => up g (1024 + i)) ≠ TowerProofs.ip (7 + Λ.nv) A (lo g) → a.2.2.1 ≠ TowerProofs.ip Λ.nv (fun i => (1 + a.2.1) * folds a.1 A i + a.2.1 * gd a.2.2.2.2 i) (folds (a.1 ++ [a.2.1]) g))) (VP.ip dK (c.src f.X) (f8 L P v)) := by
  refine sb dK (foM_safe dK o hf hp A (fun i => up g (1024 + i)) 7 [] v _ ⟨R8.symm, by rw [ofolds_nil]; exact (show Λ.R = 7 + 1 from R8) ▸ hp.2.1, fun _ => rfl, fun x => absurd rfl x⟩ id) fun a x => ?_
  split; swap; trivial
  next k =>
  intro m; let w := fun i => if i < 2 + L.np then dK m i else 0
  have l7 : a.1.length = 7 := by have : 1 + a.1.length = Λ.R := x.1.1; omega
  have ps := prox_step o hp (fun p => w (2 + p)) x.1
  simp only [if_neg (show a.1 ≠ [] from fun z => by simp [z] at l7), l7, CharTwo.sub_eq_add] at ps
  dsimp only; generalize hG : acc 3072 _ = G; have sz : G.size = 3072 := hG ▸ (adda_sz ..).trans (Array.size_replicate ..)
  by_cases b : (∀ ρ < 128, ∀ i, g (ρ + 128 + 256 * i) = up g i) ∧ v.ev (fun i => up g (1024 + i)) ≠ TowerProofs.ip (7 + Λ.nv) A (lo g); swap
  · exact safe_chal hf _ (ps.trans (le_add_of_nonneg_right (by positivity))) fun z y => ⟨sz, not_not.mp y, fun c => absurd c b⟩
  refine safe_chal hf _ ((pr_or fun _ c => c).trans (add_le_add ps (quad_pr (t := fun z => TowerProofs.ip Λ.nv (fun i => folds a.1 A i + z * (folds a.1 A i + gd G i)) (fold z (folds a.1 g))) (v := a.2.1.c)
    (Deg.sum _ fun i _ => (Deg.lin _ _).mul (fold_deg _ i)) (fun e => x.2 b.2 ?_) (w 0) (w 1)))) fun z y => ⟨sz, not_not.mp (not_or.mp y).1, fun _ e => (not_or.mp y).2 (by
      rw [quad, Cx.tw, zero_mul, sub_zero, CharTwo.sub_eq_add, ← folds_snoc]; exact e.trans (sum_congr rfl fun _ _ => by ring))⟩
  have e0 : fold 0 (folds a.1 g) = folds a.1 (lo g) := funext fun i => by
    simp only [fold_zero, folds_eq, l7, lo]; exact sum_congr rfl fun j m => by have := mem_range.mp m; congr 2; omega
  have e1 : fold 1 (folds a.1 g) = up g := funext fun i => by
    have := mle_cmul a.1 (up g i) fun _ => 1
    rw [mle_one, mul_one, mle_eq, TowerProofs.ip] at this
    rw [fold_one, folds_eq, ← this]; exact sum_congr rfl fun j m => by rw [l7] at m ⊢; rw [← b.1 j (mem_range.mp m) i]; congr 2; omega
  simp only [e0, e1, zero_mul, add_zero, one_mul, CharTwo.add_cancel_left] at e
  have : TowerProofs.ip Λ.nv (gd G) (up g) = (a.2.1.l.map fun y => y.2 * up g (1024 + y.1)).sum := by
    rw [TowerProofs.ip, ← sum_subset (range_mono (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos nv) : 3072 ≤ _)) fun i _ n => by rw [gd_out (sz ▸ not_lt.1 (mt mem_range.2 n)), zero_mul], ← hG,
      acc_dot _ _ (List.forall_mem_map.2 fun y n => by have := of_decide_eq_true (List.all_eq_true.1 k.2 y n); dsimp only; omega), List.map_map]; rfl
  rw [zero_add, PX.ev, e, this, CharTwo.add_cancel_right]
omit o hf hp in
attribute [local irreducible] TowerProofs.Lv.qry qryV opnV opnA SY f8 arF TowerProofs.Lv.Pinned TowerProofs.Lv.decode TowerProofs.Code.ag dc in
theorem opM_safe {θ} (o : (lvX c dK f L p).OK (1 / 2 ^ (128 + f.X)) θ) (hf : Draw (1 / 2 ^ (128 + f.X)) ((((L.N + 1 : ℕ) : ℝ) / (p.d + 1) + p.D + 2) / Fintype.card Q + ∑ h ∈ range L.R, θ h + 2 / Fintype.card Q) (c.rd (L.gf + f.X) (· 0)))
    (cb : f.CB = cbQ) (m : 4096 ≤ c.n) (h : Cm f L p) {Z q U r} (z : Cs f Z q) (up' : Up f Z L (U :: r)) (hT : T.length = 2) (hp : (lvX c dK f L p).Pinned θ ((lvX c dK f L p).orc T 0) (pd P) g) (ln : Ln L P) {F} (hA : Rep (7 + L.nv) A F) (v : PX) :
    IOP.Safe (1 / 2 ^ (128 + f.X)) (fun T' a => a.1 = x ∧ v.ev (fun i => up g (1024 + i)) = TowerProofs.ip (7 + L.nv) A (lo g) ∧ extA (sp c dK f Z q) T' (uy Z a.2.2) ((U :: r).map fun u => lvU c dK f u.1 u.2) (lvX c dK f L p) 0 2 a.2.1 = g ∧
      L.k ≤ #((lvX c dK f L p).c.ag L.R ((lvX c dK f L p).orc T 0) g)) (tree c dK x (opM f L Z U.1 (r.map (·.1)) P F v)) T := by
  obtain ⟨c1, c2, ⟨θ', o'⟩, c3⟩ := up_ok dK m (q := q) (p := p) (H := Unit) (π := fun _ => ()) (e := fun _ _ => []) _ up'; have R8 := h.2.1
  rw [opM, tree_lift]
  refine (f8_safe dK o hf hp A R8 h.2.2.2.1 v).andThen fun a y => ?_
  have s0 := Lv.com_safe (tr dK (2 * U.1.np)) o' (Φ := fun T' (P' : Pd Q) => ∃ u g', T' = T ++ [u] ∧ (lvU c dK f U.1 U.2).Pinned θ' ((lvU c dK f U.1 U.2).orc (T ++ [u]) T.length) P' g') (T := T) (k := .ret) fun u P' g' hg => ⟨u, g', rfl, hg⟩
  have s1 := fun Ψ h => com_sim dK (Ψ := Ψ) (F := fun P' => tree c dK x (qryV f L (SY f) 0 P (a.1 ++ [a.2.1]) (fun y D => (1 + a.2.1) * F (a.1 ++ y.drop 8) D + a.2.1 * arF a.2.2.2.2 (y.drop 8) D) a.2.2.1 a.2.2.2.1
    (opnV f (SY f) Z (r.map (·.1)) U.1 2 3 [a.1 ++ [a.2.1]] P'))) (by exact etaU_eq up'.1.2.2.2.2) (by have := up'.1; omega) h s0
  refine s1 _ ?_
  rintro P' _ l' ⟨u, g', rfl, hg⟩
  have sg : Sup L.k g' := (show L.k = _ from c1) ▸ hg.sup o'
  have l : (a.1 ++ [a.2.1]).length = (lvX c dK f L p).R := by simpa using y.2.1.1
  rw [hT] at hg
  have s2 := Lv.qry_safe (l := 0) (zs := a.1 ++ [a.2.1]) (A := fun i => (1 + a.2.1) * folds a.1 A i + a.2.1 * gd a.2.2.2.2 i) (v := a.2.2.1) (al := a.2.2.2.1) (X := fun T' b => extA (sp c dK f Z q) T' b.2 (r.map fun u => lvU c dK f u.1 u.2) (lvU c dK f U.1 U.2) 2 3 b.1 = g') (P := pd P) o ln sg fun A v =>
      IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨(congrArg (TowerProofs.ip · A g') c2).trans y.1, y.2.1⟩) (opnA_safe dK _ (sp_ok dK m z) _ _ o' c3 (n := 3) (by simp [hT]) hg A v)
  refine qry_sim' dK cb h.1.1.1 ln (fun s D n t => ?_) (fun A' F' v' hA' k => IOP.Safe.mono le_rfl ?_ (opn_sim dK cb z r up'.2 up'.1.2.2.1.1.1 l' (up'.1.2.1 ▸ hA') k)) s2
  · dsimp only; rw [List.drop_left' (l.trans R8), hA _ _ n (by simp at l ⊢; omega), arF_rep (y.1.trans_le (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos h.2.2.2.1))) _ _ n t, folds_append]
    generalize folds a.1 A = B; simp only [TowerProofs.ip, folds_eq, mul_add, add_mul _ _ (gd D _), sum_add_distrib, mul_sum, sum_mul]
    exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  rintro T' ⟨_, _, w⟩ pr ⟨rfl, b, rfl, ⟨y1, y2, y3⟩, e2⟩
  rw [Lv.orc_pre (List.prefix_append _ _) (by omega)] at y1
  obtain ⟨b2, b3⟩ := y.2.1.2.2.2 (by simp) g' (by rw [pow_zero, one_mul]; exact sg) (l ▸ y1) (l ▸ y3)
  dsimp only at e2
  simp only [extA, List.map_cons, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons, Nat.reduceAdd, e2, Lv.orc_pre ((List.prefix_append _ _).trans pr) (l := 0) (by omega)]
  have cl := Lv.close o (hp.sup o) l y1 b2 (l ▸ b3)
  refine ⟨trivial, by_contra fun z => y.2.2 ⟨fun ρ h i => ?_, z⟩ (b2 ▸ y2.symm), cl⟩
  have hd : ∀ t, ∀ ρ < 128, (lvX c dK f L p).dec t (ρ + 128) = (lvX c dK f L p).dec t 128 := fun t ρ h => by simp [dc, R8, gd_mk, show ρ + 128 < 256 by omega]
  replace R8 : (lvX c dK f L p).R = 8 := R8
  generalize lvX c dK f L p = L, g = f at *
  have s := hp.sup o; rw [R8] at s cl
  by_cases ik : i < L.c.k
  swap
  · rw [up, s _ (by omega), s _ (by omega)]
  by_contra w
  refine absurd (o.dist (fun i => f (ρ + 128 + 256 * i) - up f i) ⟨i, ik, sub_ne_zero.mpr w⟩) (not_lt.mpr (cl.2.trans (card_le_card fun y m => mf.mpr ⟨mem_univ _, ?_⟩)))
  obtain ⟨_, e, q⟩ := L.c.mem_ag.mp m
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
  simpa only [Code.col, Code.enc, sub_mul, sum_sub_distrib, sub_eq_zero, up, show 2 ^ 8 = 256 by norm_num] using ((q _ (by omega)).trans (hd t ρ h)).trans (q 128 (by norm_num)).symm
end VO
namespace Vs
variable (s : Vs) (sx : (ℕ → Q) → Vs) (nx : ℕ) (L U Z : Lu × LvC) (r : List (Lu × LvC))
noncomputable def VX : IOP Msg Cell Msg (Msg × List (List Q) × (ℕ → Q)) := .commit 0 (cnT c (L.1.gf + s.k.f.X) fun w => .send (2 * (2 * L.1.np)) fun m => .commit 1 <| .read 1 0 fun x => .send (2 * 0) fun _ =>
  tree c dK x ((sx (tr dK nx x)).allM L.1 U.1 Z.1 (r.map (·.1)) (pvM s.k.f L.1 (trunc (L.1.np * (L.1.R + L.1.nv)) w) (tr dK (2 * L.1.np) m)) (tr dK nx x)))
noncomputable def exX (T : List (Tab Msg)) (o : Msg × List (List Q) × (ℕ → Q)) : ℕ → ℕ → TowerField.K := let t := sx (tr dK nx o.1)
  t.ln fun i => Coin.cdQ (lo (extA (sp c dK s.k.f Z.1 Z.2) T (uy Z.1 o.2.2) ((U :: r).map fun u => lvU c dK s.k.f u.1 u.2) (lvX c dK s.k.f L.1 L.2) 0 2 o.2.1) (2 ^ t.ub * t.MU + t.ix i))
def GoodX : Prop := (∀ w, let t := sx w; t.CoreJ ∧ t.k.f = s.k.f) ∧ (Cm s.k.f L.1 L.2 ∧ L.1.nv = s.k.f.LN + 9 ∧ Cs s.k.f Z.1 Z.2) ∧ VO.Up s.k.f Z.1 L.1 (U :: r)
variable {c s sx nx L U Z r}
attribute [local irreducible] headY backM opM SY exX extA frM TowerProofs.Lv.Pinned wtM AwM in
theorem safeX (h : s.GoodX sx L U Z r) (m : 4096 ≤ c.n) : IOP.Safe (1 / 2 ^ (128 + s.k.f.X)) (fun T o => let w := tr dK nx o.1; let t := sx w; ∀ J < 128 * t.blk, J < 2 ^ t.LN → let ln := s.exX c dK sx nx L U Z r T o J
    t.k.P.Sat ln (pubK w (t.k.ni * J)) (t.k.wval ln (pubK w (t.k.ni * J))) ∧ ∀ u < 64 * t.k.f.neu, (KeccakPrograms.gate ln u).2 = KeccakPerm.f (KeccakPrograms.gate ln u).1) (s.VX c dK sx nx L U Z r) [] := by
  obtain ⟨g, ⟨a1, a4, a5⟩, up'⟩ := h; have R8 := a1.2.1; have := a1.2.2
  have cb : s.k.f.CB = cbQ := (g 0).2 ▸ (g 0).1.k.cb
  obtain ⟨θ, o, hf⟩ := lvX_ok dK m a1
  have s0 := Lv.com_safe (tr dK (2 * L.1.np)) o (Φ := fun T (P : Pd Q) => ∃ u f, T = [] ++ [u] ∧ (lvX c dK s.k.f L.1 L.2).Pinned θ ((lvX c dK s.k.f L.1 L.2).orc ([] ++ [u]) 0) P f) (T := []) (k := .ret) fun u P f hp => ⟨u, f, rfl, hp⟩
  intro u; have s0 := s0 u; rw [if_neg (show L.1.np ≠ 0 by omega), rd_then] at s0
  refine cn_sim (fun w a y T x _ _ => ?_) s0
  obtain ⟨_, f, e, hp⟩ := a y; cases e; dsimp only at hp; rw [etaM_eq cb (by omega) w (tr dK (2 * L.1.np) y)] at hp
  obtain ⟨k, e⟩ := g (tr dK nx x); generalize ht : sx (tr dK nx x) = t at k e
  have nv : 7 + L.1.nv = t.k.f.LN + 16 := by rw [e]; omega
  generalize hb : ((∀ i, lo f i ^ 2 ^ 32 = lo f i) ∧ ∃ J < 128 * t.blk, J < 2 ^ t.LN ∧ let ln := t.ln (fun i => Coin.cdQ (lo f (2 ^ t.ub * t.MU + t.ix i))) J; ¬ t.k.P.Sat ln (pubK (tr dK nx x) (t.k.ni * J)) (t.k.wval ln (pubK (tr dK nx x) (t.k.ni * J)))) = bad
  have s2 : Safe (1 / 2 ^ (128 + s.k.f.X)) (fun b : ResM => bad → b.v.ev (fun i => up f (1024 + i)) ≠ TowerProofs.ip (7 + L.1.nv) (t.AwM b) (lo f)) (t.frM dK c (tr dK nx x)) := by
    by_cases z : bad; swap; exact safe_true (by positivity) _ fun _ a => absurd a z
    obtain ⟨a, _, l, l2, n⟩ := hb.mpr z; rw [← e, nv]; exact (frM_safe dK _ k m a l l2 n).mono fun _ a _ => a
  have s3 := fun b : ResM => opM_safe dK (x := x) (T := [] ++ [u] ++ [T]) (P := pvM s.k.f L.1 (trunc (L.1.np * (L.1.R + L.1.nv)) w) (tr dK (2 * L.1.np) y)) (F := t.wtM b) (t.AwM b) o hf cb m a1 a5 up' rfl hp (fun j l => by simp [pvM, l, R8]) (by rw [nv]; exact wtM_rep k.num b) b.v
  have s1 := s2.andThen fun b z => IOP.Safe.mono le_rfl (fun _ _ _ y => And.intro (show ¬ bad from fun n => z n y.2.1) (And.intro y.1 y.2.2)) (s3 b)
  subst hb
  rw [frM, show (t.k.rk c id).cg = c.rd (5 + t.k.f.X) fun w (i : Fin (t.k.f.gg + 3 + t.k.NRB)) => w (if i < t.k.f.gg then t.k.f.gg - 1 - i else i) from rfl] at s1; erw [rd_then] at s1
  refine cn_sim (fun w z => ?_) s1
  rw [tree_lift, show (List.ofFn fun i : Fin _ => trunc _ w _) = _ from congrArg _ (funext fun i => if_pos (by unfold LN; split <;> omega))]
  refine IOP.Safe.mono le_rfl ?_ (by rw [show opM t.k.f = opM s.k.f by rw [e]]; exact z)
  rintro T' ⟨_, _, w⟩ _ ⟨z, rfl, y⟩; dsimp only; rw [ht]; intro J l l2
  refine ⟨?_, fun u v => funext fun i => ?_⟩
  · rw [show s.exX c dK sx nx L U Z r T' _ = t.ln fun i => Coin.cdQ (lo f (2 ^ t.ub * t.MU + t.ix i)) by unfold exX; dsimp only; rw [ht, y.1]]; by_contra n
    refine z ⟨fun i => by_contra fun n => absurd (Code.ag_inter (u := _) o.dist (hp.sup o) (g := fun i => if i % 256 < 128 then f i ^ 2 ^ 32 else f i) (fun i hi => by simp [hp.sup o i hi])
      fun e => n ((congrFun e _).trans (if_pos (by omega))).symm) (not_lt.mpr (y.2.trans (card_le_card fun x m => mem_inter.mpr ⟨m, ?_⟩))), J, l, l2, n⟩
    obtain ⟨t, e, b⟩ := (Code.mem_ag _).mp m
    refine (Code.mem_ag _).mpr ⟨t, e, fun ρ r => ?_⟩
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
    have b := b ρ r; simp only [Code.col, R8] at b r ⊢; simp only [show ∀ I, (ρ + 2 ^ 8 * I) % 256 = ρ by omega]; split; swap; exact b
    refine Eq.trans ?_ ((congrArg (· ^ 2 ^ 32) b).trans (by rw [show ∀ w, gd (dc (SY s.k.f) 8 w) ρ = gd (dc (SY s.k.f) 7 w) ρ from fun w => by simp [dc, gd_mk, show ρ < 128 from ‹_›, show ρ < 256 from r]]; exact dc_fix cb _ _))
    simp only [Code.enc, fr_sum, mul_pow, rs_fix cantorQ]
  · have := i.2
    simp only [exX, ht, KeccakPrograms.gate, Vs.ln, KeccakPerm.f, show ∀ i, (50 * u + 2 * i) % 2 = 0 by omega, show ∀ i, (50 * u + 2 * i) / 2 = 25 * u + i by omega, if_true]
    rw [if_neg (by omega), if_pos (by omega), show (50 * u + 2 * i + 1) / 50 = u by omega, show (50 * u + 2 * i + 1) / 2 % 25 = i by omega]; rfl
attribute [local irreducible] allM schM in
theorem runX {C : Cx Msg Cell} (tv : C.tv = s.tvX L.1 U.1 Z.1 (r.map (·.1)) sx) : ∃ o, C.Run (s.VX C.c C.dK sx nx L U Z r) (s.refX L.1 U.1 Z.1 (r.map (·.1)) nx) (C.x, o) := by
  have gv : ∀ v n, gd (C.dl (vars v n)).toArray = fun i => if i < n then C.ρ (v + i) else 0 := fun v n => funext fun i => by rw [dl_vars]; split <;> simp [gd, Cx.vals, *]
  unfold refX; dsimp only
  generalize hq : s.schM L.1 U.1 Z.1 _ = q, hb : L.1.np * (L.1.R + L.1.nv) + 2 * L.1.np = b
  obtain ⟨o, k⟩ : ∃ o, C.D (tabT 0 [vars (b + nx) (VO.len q), vars b nx, vars 0 (L.1.np * (L.1.R + L.1.nv)), vars (L.1.np * (L.1.R + L.1.nv)) (2 * L.1.np)]) = 0 → C.Run (tree C.c C.dK C.x ((sx (gd (C.dl (vars b nx)).toArray)).allM L.1 U.1 Z.1 (r.map (·.1))
      (pvM s.k.f L.1 (gd (C.dl (vars 0 (L.1.np * (L.1.R + L.1.nv)))).toArray) (gd (C.dl (vars (L.1.np * (L.1.R + L.1.nv)) (2 * L.1.np))).toArray)) (gd (C.dl (vars b nx)).toArray))) (VO.ins q (b + nx)) (C.x, o) := by
    simp only [D_tab, tv, tvX, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, hq, show ¬ 4 ≤ 0 by omega, if_false]
    split; swap; exact ⟨default, fun y => absurd y one_ne_zero⟩
    exact (run_tree (Z := gd (C.dl (vars (b + nx) (VO.len q))).toArray) (v := b + nx) (fun t => by rw [tv]; exact funext fun _ => (if_pos (by omega)).trans (by rw [Nat.add_sub_cancel_left])) _ q 0 (fun i m => by rw [gv]; exact if_pos (by omega)) ‹_›).imp fun o k _ => k
  refine ⟨o, .com (.nonce (.coin fun y t w => ?_))⟩
  rw [if_pos t]; refine .snd (.stm fun u => .lag fun _ => .chk fun z => ?_)
  rw [show trunc _ (C.c.wd (C.c.cw y)) = _ from (funext fun i => by unfold trunc; split; exacts [w i ‹_›, rfl]).trans (gv 0 (L.1.np * (L.1.R + L.1.nv))).symm, show tr C.dK _ (C.enc _) = _ from (funext fun i => by unfold tr trunc; split <;> simp [C.dec, Cx.vals, *]).trans (gv (L.1.np * (L.1.R + L.1.nv)) (2 * L.1.np)).symm,
    show tr C.dK nx C.x = _ from (funext fun i => by unfold tr trunc; split; exacts [u i ‹_›, rfl]).trans (gv b nx).symm]
  exact k z
#print axioms safeX
#print axioms runX
end Vs
end TowerProofs.ReferenceVerifier
