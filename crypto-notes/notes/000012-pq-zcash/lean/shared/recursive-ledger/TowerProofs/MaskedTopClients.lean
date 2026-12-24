import TowerProofs.ShortTowerTop
import TowerProofs.MaskTheorem
/-! The masked TOP with any number of clients. Clients may hold different pads: the proof follows the reading of client 0. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2]
section
variable (dK : Msg → ℕ → K) (s : Src K Cell) {n : ℕ} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
/-- kt k, kp k = numbers of the first pad of the rounds and of the two factors, k layers above the leaves -/
noncomputable def mptree (kt kp : ℕ → ℕ) : ℕ → List K → AV K n → IP Msg Cell ((List K × AV K n) × List (AV K n))
  | 0, x, v => .ret ((x, v), [])
  | k + 1, x, v => (rounds (s.ch 1) 4 (fun rs v m r => let M := M sw (kt k + 2 * rs.length) (dK m); v + x.getD rs.length 0 • (M 0 + M 1) + r • (M 0 + r • M 1)) x.length [] v).bind fun r => send 4 fun m =>
      resid (r.2 + mul sw sp (kp k) (dK m) 0 1) <| chal (s.ch 0) fun t => mptree kt kp k (r.1 ++ [t]) (M sw (kp k) (dK m) 0 + t • (M sw (kp k) (dK m) 0 + M sw (kp k) (dK m) 1))
noncomputable def Slot.mtailG (P : Slot K) (x : T3 K) (k : ℕ) (om : ℕ → K) (rp : List K) (κ : ℕ → K) (v : AV K n) : IP Msg Cell (((Cl2 K × List K) × AV K n) × List (AV K n)) :=
  (rounds (s.ch 2) 6 (fun rs v m r => let M := M sw (k + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) P.n [] v).bind fun r => send 8 fun m =>
  let M := fun i => if i < 2 then AV.c (dK m i) else M sw (k + 3 * P.n - 2) (dK m) i
  resid (r.2 + (mle r.1 om • (AV.c (dK m 0 * dK m 1) + M 2) + mle r.1 κ • M 3)) <| chal (s.chv 1 2) fun t =>
  (mq dK s sw (k + 3 * P.n + 2) P.no (AV.sum (2 ^ 2) fun i => eqT (List.ofFn t) i • M i)).bind fun c =>
  .ret (((⟨0, fun u => mle c.1 fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r.1 fun p => P.F k p b u,
    push (range (2 ^ P.no) ×ˢ range (2 ^ P.ln)) (fun y => eqT c.1 y.1 * eqT rp y.2) fun y => P.pl y.2 y.1, fun u => mle c.1 fun b => mle rp fun j => x j b u⟩, c.1), c.2), [])
/-- client rounds, then the tail -/
noncomputable def Slot.post (P : Slot K) (x : T3 K) (w0 w1 o0 o1 κ : ℕ → K) (b v : K) : IP Msg Cell (Cl2 K) := (rounds (s.ch 2) 48 (fun _ v m r => cub v (dK m) r) P.ln [] v).bind fun r =>
  P.tailG dK s x (fun p => mle r.1 w0 * o0 p + b * mle r.1 w1 * o1 p) r.1 (fun p => mle r.1 w0 * κ p) r.2
noncomputable def Slot.mpost (P : Slot K) (x : T3 K) (w0 w1 o0 o1 κ : ℕ → K) (b : K) (v : AV K n) : IP Msg Cell (((Cl2 K × List K) × AV K n) × List (AV K n)) :=
  (rounds (s.ch 2) 6 (fun rs v m r => let M := M sw (4 + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) P.ln [] v).bind fun r =>
  P.mtailG dK s sw x (4 + 3 * P.ln) (fun p => mle r.1 w0 * o0 p + b * mle r.1 w1 * o1 p) r.1 (fun p => mle r.1 w0 * κ p) r.2
variable [Fintype Cell] {d : ℕ → K} {dK s sw sp} {ε : ℝ}
theorem mptree_sim {kt kp} : ∀ k x (v : AV K n), (∀ j < k, err n sw sp d (kp j + 0) (kp j + 1) = 0) → SimR d (fun a b => b = (a.1, a.2.1 d)) (mptree dK s sw sp kt kp k x v) (ptree id s k x (v.1 d))
  | 0, _, _, _ => r_ret rfl
  | k + 1, x, v, h => by
    rw [mptree, ptree]
    exact r_rounds (fun rs m => pm n sw (kt k + 2 * rs.length) (dK m) d) (fun _ _ _ _ => rfl) (fun a => r_send (fun m => pm n sw (kp k) (dK m) d) fun m =>
      r_chk (by rw [add_v, mul_v, h k k.lt_succ_self, add_zero]; rfl) (r_chal fun t => mptree_sim k _ _ fun j l => h j (by omega))) _ _ _
theorem mptree_len {kt kp} : ∀ k x (v : AV K n), Safe 0 (fun o => o.1.1.length = x.length + k) (mptree dK s sw sp kt kp k x v)
  | 0, _, _ => rfl
  | k + 1, x, v => (safe_rounds0 le_rfl _ _ _).bind fun r l _ => (safe_chal0 le_rfl fun t => (mptree_len k _ _).mono (ψ := fun o => o.1.1.length = x.length + (k + 1)) fun o e => by rw [e]; simp [l]; omega).bind fun _ e => e
theorem mtailG_sim (P : Slot K) (x k om rp κ) (v : AV K n) : SimR d (fun a b => b = ⟨a.2.1 d, a.1.1.U, a.1.1.w, a.1.1.pb⟩) (P.mtailG dK s sw x k om rp κ v) (P.tailG id s x om rp κ (v.1 d)) := by
  unfold Slot.mtailG Slot.tailG
  refine r_rounds (fun rs m => pm n sw (k + 3 * rs.length) (dK m) d) (fun _ _ _ _ => rfl) (fun _ => r_send (fun m i => (if i < 2 then AV.c (dK m i) else M sw (k + 3 * P.n - 2) (dK m) i : AV K n).1 d) fun m => ?_) _ _ _
  exact r_chk rfl (r_chal fun t => r_mq (v := AV.sum (2 ^ 2) fun i => eqT (List.ofFn t) i • if i < 2 then AV.c (dK m i) else M sw (k + 3 * P.n - 2) (dK m) i) fun _ => r_ret rfl)
theorem mpost_sim (P : Slot K) (x w0 w1 o0 o1 κ b) (v : AV K n) : SimR d (fun a b => b = ⟨a.2.1 d, a.1.1.U, a.1.1.w, a.1.1.pb⟩) (P.mpost dK s sw x w0 w1 o0 o1 κ b v) (P.post id s x w0 w1 o0 o1 κ b (v.1 d)) := by
  unfold Slot.mpost Slot.post; exact r_rounds (fun rs m => pm n sw (4 + 3 * rs.length) (dK m) d) (fun _ _ _ _ => rfl) (fun _ => mtailG_sim _ _ _ _ _ _ _) _ _ _
theorem Slot.post_safe (hs : s.OK ε) (P : Slot K) {x nJ W w0 w1 o0 o1 κ b v} (h : v ≠ ∑ j ∈ range (2 ^ P.ln), (w0 j * (P.Rg o0 (P.val (P.env x nJ W j)) + ip P.n κ (P.val (P.env x nJ W j) 3)) + b * (w1 j * P.Rg o1 (P.val (P.env x nJ W j))))) :
    Safe ε (Cl2.False nJ W) (P.post dK s x w0 w1 o0 o1 κ b v) := by
  have dg : ∀ (o : ℕ → K) (F : ℕ → ℕ → ℕ → K) j, Deg 2 fun r => P.Rg o fun k p => fold r (F k p) j := fun o F j => Deg.sum _ fun _ _ => Deg.cmul _ (((fold_deg _ _).mul (fold_deg _ _)).add ((fold_deg _ _).le (by norm_num)))
  refine (safe_rounds (hs.d 2 (a := (3 : ℕ))) (fun k rs v => v ≠ ∑ j ∈ range (2 ^ k), (folds rs w0 j * (P.Rg o0 (fun k p => folds rs (fun j => P.val (P.env x nJ W j) k p) j) + ip P.n κ fun p => folds rs (fun j => P.val (P.env x nJ W j) 3 p) j) +
    b * (folds rs w1 j * P.Rg o1 fun k p => folds rs (fun j => P.val (P.env x nJ W j) k p) j))) (fun k rs v m i => ?_) _ [] _ h).bind fun r w => P.tailG_safe dK x nJ W hs (by simpa using w.2) fun e => w.1 (e.trans ?_)
  · simp only [folds_snoc, not_not]
    refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))))) (Deg.sum _ fun y _ => ((fold_deg _ y).mul ((dg _ _ _).add (Deg.sum _ fun _ _ => Deg.cmul _ ((fold_deg _ _).le (by norm_num))))).add
      (Deg.cmul _ ((fold_deg _ y).mul (dg _ _ _)))) fun e => i ?_
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, cub] at e0 e1
    rw [sum_pow, sum_add_distrib]
    linear_combination e0 + e1 - (dK m 0 + dK m 1 + dK m 2) * two0 (K := K)
  · simp only [pow_zero, sum_range_one, Rg, ← val_mle, mle, ip, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
theorem Slot.leaf_mle (P : Slot K) {x nJ W a lb} (e : P.n = a + (lb + 1)) {t : List K} (l : t.length = P.ln + lb) (ga de : K) : mle t (fun J => ga + (P.pair x nJ W a lb J).1 + de * (P.pair x nJ W a lb J).2) =
    ga + ∑ j ∈ range (2 ^ P.ln), eqT (t.take P.ln) j * P.Rg (ten (swT a (t.drop P.ln) de)) (P.val (P.env x nJ W j)) := by
  have := sum_app (t.take P.ln) (t.drop P.ln) (m := P.ln) (n := lb) (by simp [l]) fun v J => v * ((P.pair x nJ W a lb J).1 + de * (P.pair x nJ W a lb J).2)
  rw [List.take_append_drop, ← l, sum_comm] at this
  simp only [mle_eq, ip, add_assoc, mul_add (eqT _ _) ga, sum_add_distrib, ← sum_mul, sum_eq1, one_mul, this]
  refine congrArg _ (sum_congr rfl fun j m => ?_)
  rw [Slot.Rg, e]; refine Eq.trans ?_ (congrArg _ (sw_sum a (by simp [l]) de (Slot.G _)).symm)
  rw [mul_sum]; exact sum_congr rfl fun y _ => by simp only [Slot.pair, dm (mem_range.mp m), mul_assoc]
/-- the merge draw: g + t roots, where t ≥ a and t ≥ m -/
theorem merge_pr {a g m t} {E ρ : T2 K} (h : ∃ j < 2 ^ g, (∃ q < 2 ^ a, E j q ≠ 0) ∨ ∃ i < m, ρ j i ≠ 0) (l : a ≤ t ∧ m ≤ t) : (pr fun c : (K × (Fin a → K)) × (Fin g → K) =>
    ∑ j ∈ range (2 ^ g), eqT (List.ofFn c.2) j * (∑ i ∈ range m, c.1.1 ^ (i + 1) * ρ j i + ∑ q ∈ range (2 ^ a), eqT (List.ofFn c.1.2) q * E j q) = 0) ≤ (t + g) / Fintype.card K := by
  obtain ⟨j, hj, h⟩ := h
  rw [add_div]
  refine le_trans (pr_prod2 (b := fun c : K × (Fin a → K) => ∑ i ∈ range m, c.1 ^ (i + 1) * ρ j i + ∑ q ∈ range (2 ^ a), eqT (List.ofFn c.2) q * E j q = 0) (by positivity) fun c u => ?_) (add_le_add ?_ le_rfl)
  · dsimp only; exact eq_nz ⟨j, hj, u⟩
  by_cases y : ∃ i < m, ρ j i ≠ 0
  · rw [pr_swap]; refine pr_prod (by positivity) fun ν => ?_
    dsimp only; exact (comb_pr (.inr y)).trans (by gcongr; exact l.2)
  · refine pr_prod (by positivity) fun be => (pr_mono fun ν e => ?_).trans ((eq_nz (h.resolve_right y)).trans (by gcongr; exact l.1))
    push Not at y; rwa [sum_eq_zero fun i k => by rw [y i (mem_range.mp k), mul_zero], zero_add] at e
end
/-- sw, sp = slots of pads and product leaves; sq = places of pads in the mask row; kl, kt, kp, k3, k4 = pad numbers; Mx = tests on the slots; w1 = weight of the mask block -/
structure MkT (K Cell : Type) [Field K] (P : Slot K) where
  (ni a lb k3 k4 nr : ℕ)
  fi : ℕ → ℕ × ℕ × ℕ
  (sw sq kl kt kp : ℕ → ℕ)
  sp : ℕ → ℕ → ℕ
  Mx : T2 K
  w1 : List K → ℕ → K
  top : Cell → Option (Fin (ni + 13) → K)
  c0 : Cell → Option (Fin 2 → K)
  c1 : Cell → Option ((K × (Fin P.n → K)) × (Fin P.ln → K))
  cb2 : Cell → Option K
namespace MkT
variable {P : Slot K} (Z : MkT K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (dL : S → ℕ → K × K)
noncomputable def mid (x : S) : IP Msg Cell (((ℕ → K) × K) × List (AV K N.L0.nv)) :=
  (chal Z.top fun t => N.Y.mlayers N.dK N.s Z.sw Z.sp Z.ni Z.fi Z.kl 3 (List.ofFn t) (c 0)).bind fun l => chal Z.c0 fun f =>
  (mptree N.dK N.s Z.sw Z.sp Z.kt Z.kp (P.ln + Z.lb) [] (c (∏ i ∈ range (2 ^ (P.ln + Z.lb)), (f 0 + (dL x i).1 + f 1 * (dL x i).2)))).bind fun t => send 8 fun u => check ((l.2 ++ t.2).length + 5 ≤ Z.nr) <| chal Z.c1 fun b =>
  let r := (l.2 ++ t.2).length; let F : AV K P.n := AV.sum (r + 5) fun i => b.1.1 ^ (i + 1) • if i < r then (l.2 ++ t.2).getD i (c 0) else if i < r + 4 then (l.1 (i - r)).2 else t.1.2 + c (f 0)
  bindR (P.mpost N.dK N.s Z.sq (dX x) (eqT (List.ofFn b.2)) (eqT (t.1.1.take P.ln)) (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (ten (swT Z.a (t.1.1.drop P.ln) (f 1))) (cf F.1) (b.1.1 ^ (r + 5))
    (c (F.1 0) + AV.sum (r + 5) fun i => b.1.1 ^ (i + 1) • if i < r then c 0 else if i < r + 4 then M Z.sq 0 (N.dK u) (i - r) else c 0)) fun g =>
  mbatch N.dK N.s Z.sq N.sp N.TF Z.k3 6 (fun i => if i = 0 then g.2 else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
    fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (l.1 (i - 2)).1.U, (l.1 (i - 2)).1.w, 0⟩
noncomputable def V (L1 : Lv K Cell S) (Lr : List (Lv K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun D => .commit 1 <| .read 1 0 fun x => ((Z.mid N dX dL x).bind fun b => check (b.2.length ≤ 3) (.ret b)).andThen fun b =>
    (mopn N.dK (N.s.ch 1) Z.cb2 Z.sq Z.k4 N.L0 L1 Lr D b.1.1 b.1.2 3 fun i => (b.2.getD i (c 0)).1).bind fun o => .ret (x, o)
variable [Fintype Cell] {ε : ℝ}
structure OK (ε : ℝ) : Prop where
  n : P.n = Z.a + (Z.lb + 1) ∧ P.n ≤ Z.nr
  d : Draw ε ((2 ^ (P.ln + Z.lb) : ℕ) / Fintype.card K) Z.c0 ∧ Draw ε ((Z.nr + P.ln) / Fintype.card K) Z.c1 ∧ Draw ε ((3 : ℕ) / Fintype.card K) Z.cb2
  /-- the program has the rows of the product leaves -/
  lf : ∀ ρ, (∀ q < 2 ^ P.n, P.Rg (Z.Mx q) (P.val ρ) = 0) → (∀ l, err P.n Z.sw Z.sp (P.val ρ 3) (Z.kl l + 2 * (Z.ni + 13) + 0) (Z.kl l + 2 * (Z.ni + 13) + 1) = 0) ∧
    ∀ j < P.ln + Z.lb, err P.n Z.sw Z.sp (P.val ρ 3) (Z.kp j + 0) (Z.kp j + 1) = 0
  lay : ∀ W, ¬ N.Y.Rows N.nJ W 3 → Safe ε (fun c => ∃ j ≤ 3, (c j).False N.nJ W) (chal Z.top fun t => N.Y.players (Msg := ℕ → K) id N.s Z.ni Z.fi 3 (List.ofFn t) 0)
variable {Z N} (h : Z.OK N ε) (hs : N.s.OK ε)
include h hs
theorem mid_safe (o : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, N.TF c * N.cd a c) {f p : ℕ → K} (hf : ∀ i, f i ^ 2 ^ 32 = f i) {x}
    (n : ¬ (N.Y.Rows N.nJ (N.bits f) 3 ∧ P.Top (dX x) N.nJ (N.bits f) Z.Mx Z.a Z.lb (dL x))) : Safe ε (fun b => (∀ r ∈ b.2, r.1 p = 0) → b.1.2 ≠ ip (6 + N.nJ) b.1.1 f) (Z.mid N dX dL x) := by
  let G := fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)
  let K1 := ∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, P.Rg (Z.Mx q) (G j) = 0
  let K2 := (range (2 ^ (P.ln + Z.lb))).val.map (dL x) = (range (2 ^ (P.ln + Z.lb))).val.map (P.pair (dX x) N.nJ (N.bits f) Z.a Z.lb)
  refine Safe.bind (φ := fun l => K1 ∧ K2 → (∀ r ∈ l.2, r.1 (G 0 3) = 0) → ∃ j ≤ 3, Claim.False N.nJ (N.bits f) ⟨(l.1 j).2.1 (G 0 3), (l.1 j).1.U, (l.1 j).1.w⟩) ?_ fun l y => ?_
  · by_cases k : K1 ∧ K2
    · exact (r_chal (fun t => mlayers_sim (h.lf _ (k.1 0 (by positivity))).1 3 _ (c 0)) _ _ hs.1 (h.lay _ fun a => n ⟨a, k⟩)).mono fun a y _ z => by
        obtain ⟨b, e, j, l, y⟩ := y z; exact ⟨j, l, e j ▸ y⟩
    · exact safe_true hs.1 _ fun _ a => absurd a k
  refine safe_chal h.d.1 (fun g => ¬ K2 ∧ ∏ i ∈ range (2 ^ (P.ln + Z.lb)), (g 0 + (dL x i).1 + g 1 * (dL x i).2) = ∏ i ∈ range (2 ^ (P.ln + Z.lb)),
    (g 0 + (P.pair (dX x) N.nJ (N.bits f) Z.a Z.lb i).1 + g 1 * (P.pair (dX x) N.nJ (N.bits f) Z.a Z.lb i).2)) (if k : K2 then by rw [pr_false fun _ a => a.1 k]; positivity else (pr_mono fun _ a => a.2).trans (fp_pr k)) fun g w => ?_
  refine Safe.bind (Leafs.Safe.and (φ := fun t => K1 ∧ ¬ K2 → (∀ r ∈ t.2, r.1 (G 0 3) = 0) → t.1.2.1 (G 0 3) ≠ mle t.1.1 fun J => g 0 + (P.pair (dX x) N.nJ (N.bits f) Z.a Z.lb J).1 + g 1 * (P.pair (dX x) N.nJ (N.bits f) Z.a Z.lb J).2)
    ?_ (mptree_len _ _ _)) fun t ⟨z, tl⟩ u => safe_check fun nr => ?_
  · by_cases k : K1 ∧ ¬ K2
    · exact (mptree_sim _ _ _ (h.lf _ (k.1 0 (by positivity))).2 _ _ hs.1 (Slot.ptree_safe id hs _ _ _ _ (by simpa [mle, pt_eq] using fun e => w ⟨k.2, e⟩))).mono fun a y _ z => by obtain ⟨_, rfl, y⟩ := y z; exact y
    · exact safe_true hs.1 _ fun _ a => absurd a k
  rw [P.leaf_mle h.n.1 (by simpa using tl)] at z
  generalize hr : l.2 ++ t.2 = rs at nr ⊢
  generalize hB : ∑ j ∈ range (2 ^ P.ln), eqT (t.1.1.take P.ln) j * P.Rg _ _ = B at z
  have bt := fun CL (Q : ℕ → Pair K) q => batch_safe (Msg := ℕ → K) id N.sp _ hs o.1 (nc := 6) (np := 6) (nJ := N.nJ) (CL := CL) (P := Q) (by norm_num) (by norm_num) q
    (B := fun J g c => N.cd (f (g + 64 * J)) c) (fun _ _ _ => o.2.1 _ _) (f := f) (fun i => by rw [Nat.mod_add_div]; exact o.2.2 _ (hf i))
  let A := fun i => if i < rs.length then rs.getD i (c 0) else if i < rs.length + 4 then (l.1 (i - rs.length)).2 else t.1.2 + c (g 0)
  let A' : ℕ → AV K N.L0.nv := fun i => if i < rs.length then c 0 else if i < rs.length + 4 then M Z.sq 0 (N.dK u) (i - rs.length) else c 0
  by_cases e : ∃ j < 2 ^ P.ln, (∃ q < 2 ^ P.n, P.Rg (Z.Mx q) (G j) ≠ 0) ∨ ∃ i < rs.length + 5, (A i).1 (G j 3) + (A' i).1 p + (if i = rs.length + 4 then B else 0) ≠ 0
  · refine safe_chal h.d.2.1 _ (merge_pr e ⟨h.n.2, nr⟩) fun b n => (mpost_sim (d := p) P _ _ _ _ _ _ _ _ _ _ hs.1 (P.post_safe (nJ := N.nJ) (W := N.bits f) hs fun q => n ?_)).bind fun g w => ?_
    · generalize hF : (AV.sum (rs.length + 5) fun i => b.1.1 ^ (i + 1) • if i < rs.length then rs.getD i (c 0) else if i < rs.length + 4 then (l.1 (i - rs.length)).2 else t.1.2 + c (g 0)) = F at q
      have o1 := sum_eq1 (List.ofFn b.2); rw [List.length_ofFn] at o1
      have k : ∀ j, ∑ i ∈ range (rs.length + 5), b.1.1 ^ (i + 1) * ((A i).1 (G j 3) + (A' i).1 p + if i = rs.length + 4 then B else 0) + ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * P.Rg (Z.Mx q) (G j) =
          (P.Rg (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (G j) + ip P.n (cf F.1) (G j 3)) + (F.1 0 + ∑ i ∈ range (rs.length + 5), b.1.1 ^ (i + 1) * (A' i).1 p + b.1.1 ^ (rs.length + 5) * B) := fun j => by
        have f1 := F.2 (G j 3); have f2 : ∑ i ∈ range (rs.length + 5), b.1.1 ^ (i + 1) * (A i).1 (G j 3) = _ := congrArg (·.1 (G j 3)) hF
        have f3 : P.Rg (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (G j) = ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * P.Rg (Z.Mx q) (G j) := by
          simp only [Slot.Rg, sum_mul, mul_sum, mul_assoc]; exact sum_comm
        simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range, Nat.lt_succ_self, if_true]
        linear_combination f1 + f2 - f3
      replace q : F.1 0 + ∑ i ∈ range (rs.length + 5), b.1.1 ^ (i + 1) * (A' i).1 p = _ := q
      rw [sum_add_distrib, ← mul_sum, hB] at q
      rw [sum_congr rfl fun j _ => by rw [k j, mul_add], sum_add_distrib, ← sum_mul, o1, q]
      linear_combination (∑ j ∈ range (2 ^ P.ln), eqT (List.ofFn b.2) j * (P.Rg (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (G j) + ip P.n (cf F.1) (G j 3)) + b.1.1 ^ (rs.length + 5) * B) * two0 (K := K)
    · by_cases t : ∀ r ∈ g.2, r.1 p = 0
      · obtain ⟨_, rfl, w⟩ := w t
        exact (mbatch_sim (d := p) _ _ _ _ _ _ _ _ hs.1 (bt _ _ (fun k l => by split_ifs <;> exact l) ⟨0, by norm_num, by simp only [apply_ite Pair.c, ite_self, filter_eq']; simp; exact w⟩)).bind
          fun _ y z => by obtain ⟨_, rfl, y⟩ := y fun r m => z r (List.mem_append_right _ m); exact y
      · exact (safe_true hs.1 _ fun _ => trivial).bind fun _ _ z => absurd (fun r m => z r (List.mem_append_left _ m)) t
  push Not at e
  have e0 := (e 0 (by positivity)).2
  have zr : ∀ r ∈ rs, r.1 (G 0 3) = 0 := fun r m => by
    obtain ⟨i, k, rfl⟩ := List.getElem_of_mem m; simpa [A, A', k, show i ≠ rs.length + 4 by omega] using e0 i (by omega)
  obtain ⟨j, hj, w⟩ := y ⟨fun j a => (e j a).1, by_contra fun k => z ⟨fun j a => (e j a).1, k⟩ (fun r m => zr r (hr ▸ List.mem_append_right _ m)) (by
    have := e0 (rs.length + 4) (by omega); simp [A, A'] at this; linear_combination this - (g 0 + B) * two0 (K := K))⟩ fun r m => zr r (hr ▸ List.mem_append_left _ m)
  have := e0 (rs.length + j) (by omega)
  simp only [A, A', Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left, show rs.length + j < rs.length + 4 by omega, show rs.length + j ≠ rs.length + 4 by omega, if_true, add_zero, CharTwo.add_eq_zero] at this
  exact safe_chal0 hs.1 fun b => (safe_true hs.1 _ fun _ => trivial).bind fun g _ => (mbatch_sim (d := p) _ _ _ _ _ _ _ _ hs.1 (bt _ _ (fun k l => by split_ifs <;> exact l) ⟨j + 2, by omega, by
    simp only [apply_ite Pair.c, ite_self, filter_eq']; rw [this] at w; simp [show j + 2 < 6 by omega]; exact w⟩)).bind fun _ y z => by obtain ⟨_, rfl, y⟩ := y fun r m => z r (List.mem_append_right _ m); exact y
/-- soundness of the masked TOP -/
theorem sound (o : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, N.TF c * N.cd a c) {θ} (l : N.L0.OK ε θ) (R8 : N.L0.R = 8 ∧ 7 + N.L0.nv = 6 + N.nJ)
    (hf : Draw ε ((N.L0.c.n / (N.L0.d + 1) + N.L0.D + 2) / Fintype.card K + ∑ h ∈ range N.L0.R, θ h + 2 / Fintype.card K) N.L0.fch) (gen : ∀ x I, N.L0.c.gen x I ^ 2 ^ 32 = N.L0.c.gen x I)
    (dec : ∀ t, ∀ ρ < 128, N.L0.dec t (ρ + 128) = N.L0.dec t 128 ∧ N.L0.dec t ρ ^ 2 ^ 32 = N.L0.dec t ρ) {L1 Lr} (ch : Chain ε N.L0 (L1 :: Lr)) :
    IOP.Safe ε (fun T o => let W := N.bits (lo (ext T o.2.2 (L1 :: Lr) N.L0 0 2 o.2.1)); (T[1]?.bind fun t => t 0) = some o.1 ∧
      N.Y.Rows N.nJ W 3 ∧ P.Top (dX o.1) N.nJ W Z.Mx Z.a Z.lb (dL o.1)) (Z.V N dX dL L1 Lr) [] := by
  refine Lv.com_safe _ l fun u D f hp t x e => ?_
  let Rel := N.Y.Rows N.nJ (N.bits (lo f)) 3 ∧ P.Top (dX x) N.nJ (N.bits (lo f)) Z.Mx Z.a Z.lb (dL x)
  refine Safe.andThen (φ := fun b => b.2.length ≤ 3 ∧ ((∀ i, lo f i ^ 2 ^ 32 = lo f i) → ¬ Rel → (∀ r ∈ b.2, r.1 (up f) = 0) → b.1.2 ≠ ip (6 + N.nJ) b.1.1 (lo f)))
    (Safe.bind ?_ fun _ y => safe_check fun z => ⟨z, y⟩) fun b z => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a p y => ?_)
      (mopn_safe N.dK l hs.1 R8.1 hf (hs.d 1) h.d.2.2 (fun t ρ k => (dec t ρ k).1) ch (T := [] ++ [u] ++ [t]) rfl hp fun i => (b.2.getD i (c 0)).2))
  · by_cases c : (∀ i, lo f i ^ 2 ^ 32 = lo f i) ∧ ¬ Rel
    · exact (mid_safe dX dL h hs o c.1 c.2).mono fun _ a _ _ => a
    · exact safe_true hs.1 _ fun _ a b => absurd ⟨a, b⟩ c
  obtain ⟨_, rfl⟩ := p
  refine ⟨e, ?_⟩
  rw [show ext _ a.2 (L1 :: Lr) N.L0 0 2 a.1 = f from y.2.1]
  refine by_contra fun n => z.2 (fun i => by_contra fun w => ?_) n (fun r m => ?_) (R8.2 ▸ y.1.1)
  · have s := hp.sup l; have k := y.2.2; rw [R8.1] at s k
    have ik : i / 128 < N.L0.c.k := by_contra fun q => w (by rw [lo, s _ (by omega)]; exact zero_pow (by positivity))
    refine absurd (l.dist (fun j => f (i % 128 + 256 * j) ^ 2 ^ 32 - f (i % 128 + 256 * j)) ⟨_, ik, sub_ne_zero.mpr w⟩) (not_lt.mpr (k.trans (card_le_card fun y m => mem_filter.mpr ⟨mem_univ _, ?_⟩)))
    obtain ⟨_, e, q⟩ := N.L0.c.mem_ag.mp m
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
    have := (dec t (i % 128) (by omega)).2
    rw [← q _ (by omega)] at this
    simpa only [Code.col, Code.enc, sub_mul, sum_sub_distrib, sub_eq_zero, fr_sum, mul_pow, gen, show 2 ^ 8 = 256 by norm_num] using this
  · obtain ⟨i, k, rfl⟩ := List.getElem_of_mem m; simpa [k] using y.1.2 i (by have := z.1; omega)
end MkT
#print axioms MkT.sound
end TowerProofs
