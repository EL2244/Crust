import TowerProofs.MaskedTopClients
/-! The masked TOP with any list phase: the phase ends in claims on the slots (client point, weights on a b + c, weights on the x-slots); one draw merges rows, residuals and claims. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2]
structure Cm (K : Type) where
  c : List K
  (o κ : ℕ → K)
def Slot.tru (P : Slot K) (V : ℕ → T2 K) (m : Cm K) : K := ∑ j ∈ range (2 ^ P.ln), eqT m.c j * (P.Rg m.o (V j) + ip P.n m.κ (V j 3))
section
variable (dK : Msg → ℕ → K) (s : Src K Cell) {n : ℕ} (sw : ℕ → ℕ) (P : Slot K) (x : T3 K) (t : ℕ) (b : ℕ → K) (m : ℕ → Cm K)
noncomputable def Slot.postG (v : K) : IP Msg Cell (Cl2 K) := (rounds (s.ch 2) 48 (fun _ v m r => cub v (dK m) r) P.ln [] v).bind fun r =>
  P.tailG dK s x (fun p => ∑ k ∈ range t, b k * mle r.1 (eqT (m k).c) * (m k).o p) r.1 (fun p => ∑ k ∈ range t, b k * mle r.1 (eqT (m k).c) * (m k).κ p) r.2
noncomputable def Slot.mpostG (v : AV K n) : IP Msg Cell (((Cl2 K × List K) × AV K n) × List (AV K n)) :=
  (rounds (s.ch 2) 6 (fun rs v m r => let M := M sw (4 + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) P.ln [] v).bind fun r =>
  P.mtailG dK s sw x (4 + 3 * P.ln) (fun p => ∑ k ∈ range t, b k * mle r.1 (eqT (m k).c) * (m k).o p) r.1 (fun p => ∑ k ∈ range t, b k * mle r.1 (eqT (m k).c) * (m k).κ p) r.2
variable [Fintype Cell] {d : ℕ → K} {dK s sw x t b m} {ε : ℝ}
theorem mpostG_sim (v : AV K n) : SimR d (fun a b => b = ⟨a.2.1 d, a.1.1.U, a.1.1.w, a.1.1.pb⟩) (P.mpostG dK s sw x t b m v) (P.postG id s x t b m (v.1 d)) := by
  unfold Slot.mpostG Slot.postG; exact r_rounds (fun rs m => pm n sw (4 + 3 * rs.length) (dK m) d) (fun _ _ _ _ => rfl) (fun _ => mtailG_sim _ _ _ _ _ _ _) _ _ _
theorem Slot.postG_safe (hs : s.OK ε) {nJ W v} (h : v ≠ ∑ k ∈ range t, b k * P.tru (fun j => P.val (P.env x nJ W j)) (m k)) : Safe ε (Cl2.False nJ W) (P.postG dK s x t b m v) := by
  have dg : ∀ (o : ℕ → K) (F : ℕ → ℕ → ℕ → K) j, Deg 2 fun r => P.Rg o fun k p => fold r (F k p) j := fun o F j => Deg.sum _ fun _ _ => Deg.cmul _ (((fold_deg _ _).mul (fold_deg _ _)).add ((fold_deg _ _).le (by norm_num)))
  refine (safe_rounds (hs.d 2 (a := (3 : ℕ))) (fun i rs v => v ≠ ∑ k ∈ range t, b k * ∑ j ∈ range (2 ^ i), folds rs (eqT (m k).c) j * (P.Rg (m k).o (fun k p => folds rs (fun j => P.val (P.env x nJ W j) k p) j) +
    ip P.n (m k).κ fun p => folds rs (fun j => P.val (P.env x nJ W j) 3 p) j)) (fun k rs v m i => ?_) _ [] _ h).bind fun r w => P.tailG_safe dK x nJ W hs (by simpa using w.2) fun e => w.1 (e.trans ?_)
  · simp only [folds_snoc, not_not]
    refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))))) (Deg.sum _ fun _ _ => Deg.cmul _ (Deg.sum _ fun y _ => (fold_deg _ y).mul ((dg _ _ _).add (Deg.sum _ fun _ _ => Deg.cmul _ ((fold_deg _ _).le (by norm_num)))))) fun e => i ?_
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, cub] at e0 e1
    simp only [sum_pow k, sum_add_distrib (s := range (2 ^ k)), mul_add (b _), sum_add_distrib (s := range t)]
    linear_combination e0 + e1 - (dK m 0 + dK m 1 + dK m 2) * two0 (K := K)
  · simp only [pow_zero, sum_range_one, Rg, ← val_mle, mle, ip, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
end
structure MkG (K Cell : Type) [Field K] (P : Slot K) where
  (ni nc k3 k4 nr : ℕ)
  fi : ℕ → ℕ × ℕ × ℕ
  (sw sq kl : ℕ → ℕ)
  sp : ℕ → ℕ → ℕ
  Mx : T2 K
  w1 : List K → ℕ → K
  top : Cell → Option (Fin (ni + 13) → K)
  c1 : Cell → Option ((K × (Fin P.n → K)) × (Fin P.ln → K))
  cb2 : Cell → Option K
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Rel : S → (ℕ → T2 K) → Prop)
noncomputable def mid (x : S) : IP Msg Cell (((ℕ → K) × K) × List (AV K N.L0.nv)) :=
  (chal Z.top fun t => N.Y.mlayers N.dK N.s Z.sw Z.sp Z.ni Z.fi Z.kl 3 (List.ofFn t) (c 0)).bind fun l => (pre x).bind fun t => send 8 fun u => check ((l.2 ++ t.2).length + 4 + Z.nc ≤ Z.nr) <| chal Z.c1 fun b =>
  let r := (l.2 ++ t.2).length; let F : AV K P.n := AV.sum (r + 4 + Z.nc) fun i => b.1.1 ^ (i + 1) • if i < r then (l.2 ++ t.2).getD i (c 0) else if i < r + 4 then (l.1 (i - r)).2 else (t.1 (i - (r + 4))).2
  bindR (P.mpostG N.dK N.s Z.sq (dX x) (Z.nc + 1) (fun k => if k < Z.nc then b.1.1 ^ (r + 4 + k + 1) else 1)
    (fun k => if k < Z.nc then (t.1 k).1 else ⟨List.ofFn b.2, fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p, cf F.1⟩)
    (c (F.1 0) + AV.sum (r + 4 + Z.nc) fun i => b.1.1 ^ (i + 1) • if i < r then c 0 else if i < r + 4 then M Z.sq 0 (N.dK u) (i - r) else c 0)) fun g =>
  mbatch N.dK N.s Z.sq N.sp N.TF Z.k3 6 (fun i => if i = 0 then g.2 else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
    fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (l.1 (i - 2)).1.U, (l.1 (i - 2)).1.w, 0⟩
noncomputable def V (L1 : Lv K Cell S) (Lr : List (Lv K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun D => .commit 1 <| .read 1 0 fun x => ((Z.mid N dX pre x).bind fun b => check (b.2.length ≤ 3) (.ret b)).andThen fun b =>
    (mopn N.dK (N.s.ch 1) Z.cb2 Z.sq Z.k4 N.L0 L1 Lr D b.1.1 b.1.2 3 fun i => (b.2.getD i (c 0)).1).bind fun o => .ret (x, o)
def Top (nJ : ℕ) (W : T2 K) (x : S) : Prop := (∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, P.Rg (Z.Mx q) (P.val (P.env (dX x) nJ W j)) = 0) ∧ Rel x fun j => P.val (P.env (dX x) nJ W j)
variable [Fintype Cell] {ε : ℝ}
structure OK (ε : ℝ) : Prop where
  n : P.n ≤ Z.nr
  d : Draw ε ((Z.nr + P.ln) / Fintype.card K) Z.c1 ∧ Draw ε ((3 : ℕ) / Fintype.card K) Z.cb2
  lf : ∀ ρ, (∀ q < 2 ^ P.n, P.Rg (Z.Mx q) (P.val ρ) = 0) → ∀ l, err P.n Z.sw Z.sp (P.val ρ 3) (Z.kl l + 2 * (Z.ni + 13) + 0) (Z.kl l + 2 * (Z.ni + 13) + 1) = 0
  lay : ∀ W, ¬ N.Y.Rows N.nJ W 3 → Safe ε (fun c => ∃ j ≤ 3, (c j).False N.nJ W) (chal Z.top fun t => N.Y.players (Msg := ℕ → K) id N.s Z.ni Z.fi 3 (List.ofFn t) 0)
  /-- the list phase, read with the pads of client 0 -/
  pre : ∀ x (ρ : ℕ → T2 K), (∀ q < 2 ^ P.n, P.Rg (Z.Mx q) (P.val (ρ 0)) = 0) → ¬ Rel x (fun j => P.val (ρ j)) →
    Safe ε (fun t => (∀ r ∈ t.2, r.1 (P.val (ρ 0) 3) = 0) → ∃ k < Z.nc, (t.1 k).2.1 (P.val (ρ 0) 3) ≠ P.tru (fun j => P.val (ρ j)) (t.1 k).1) (pre x)
variable {Z N dX pre Rel} (h : Z.OK N pre Rel ε) (hs : N.s.OK ε)
include h hs
theorem mid_safe (o : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, N.TF c * N.cd a c) {f p : ℕ → K} (hf : ∀ i, f i ^ 2 ^ 32 = f i) {x}
    (n : ¬ (N.Y.Rows N.nJ (N.bits f) 3 ∧ Z.Top dX Rel N.nJ (N.bits f) x)) : Safe ε (fun b => (∀ r ∈ b.2, r.1 p = 0) → b.1.2 ≠ ip (6 + N.nJ) b.1.1 f) (Z.mid N dX pre x) := by
  let G := fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)
  let K1 := ∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, P.Rg (Z.Mx q) (G j) = 0
  refine Safe.bind (φ := fun l => K1 ∧ Rel x G → (∀ r ∈ l.2, r.1 (G 0 3) = 0) → ∃ j ≤ 3, Claim.False N.nJ (N.bits f) ⟨(l.1 j).2.1 (G 0 3), (l.1 j).1.U, (l.1 j).1.w⟩) ?_ fun l y =>
    Safe.bind (φ := fun t => K1 ∧ ¬ Rel x G → (∀ r ∈ t.2, r.1 (G 0 3) = 0) → ∃ k < Z.nc, (t.1 k).2.1 (G 0 3) ≠ P.tru G (t.1 k).1) ?_ fun t z u => safe_check fun nr => ?_
  · by_cases k : K1 ∧ Rel x G
    · exact (r_chal (fun t => mlayers_sim (h.lf _ (k.1 0 (by positivity))) 3 _ (c 0)) _ _ hs.1 (h.lay _ fun a => n ⟨a, k⟩)).mono fun a y _ z => by
        obtain ⟨b, e, j, l, y⟩ := y z; exact ⟨j, l, e j ▸ y⟩
    · exact safe_true hs.1 _ fun _ a => absurd a k
  · by_cases k : K1 ∧ ¬ Rel x G
    · exact (h.pre x _ (k.1 0 (by positivity)) k.2).mono fun a y _ => y
    · exact safe_true hs.1 _ fun _ a => absurd a k
  generalize hr : l.2 ++ t.2 = rs at nr ⊢
  have bt := fun CL (Q : ℕ → Pair K) q => batch_safe (Msg := ℕ → K) id N.sp _ hs o.1 (nc := 6) (np := 6) (nJ := N.nJ) (CL := CL) (P := Q) (by norm_num) (by norm_num) q
    (B := fun J g c => N.cd (f (g + 64 * J)) c) (fun _ _ _ => o.2.1 _ _) (f := f) (fun i => by rw [Nat.mod_add_div]; exact o.2.2 _ (hf i))
  let A := fun i => if i < rs.length then rs.getD i (c 0) else if i < rs.length + 4 then (l.1 (i - rs.length)).2 else (t.1 (i - (rs.length + 4))).2
  let A' : ℕ → AV K N.L0.nv := fun i => if i < rs.length then c 0 else if i < rs.length + 4 then M Z.sq 0 (N.dK u) (i - rs.length) else c 0
  let B := fun i => if i < rs.length + 4 then 0 else P.tru G (t.1 (i - (rs.length + 4))).1
  by_cases e : ∃ j < 2 ^ P.ln, (∃ q < 2 ^ P.n, P.Rg (Z.Mx q) (G j) ≠ 0) ∨ ∃ i < rs.length + 4 + Z.nc, (A i).1 (G j 3) + (A' i).1 p + B i ≠ 0
  · refine safe_chal h.d.1 _ (merge_pr e ⟨h.n, nr⟩) fun b n => (mpostG_sim (d := p) P _ _ _ hs.1 (P.postG_safe (nJ := N.nJ) (W := N.bits f) hs fun q => n ?_)).bind fun g w => ?_
    · generalize hF : (AV.sum (rs.length + 4 + Z.nc) fun i => b.1.1 ^ (i + 1) • if i < rs.length then rs.getD i (c 0) else if i < rs.length + 4 then (l.1 (i - rs.length)).2 else (t.1 (i - (rs.length + 4))).2) = F at q
      have o1 := sum_eq1 (List.ofFn b.2); rw [List.length_ofFn] at o1
      have k : ∀ j, ∑ i ∈ range (rs.length + 4 + Z.nc), b.1.1 ^ (i + 1) * ((A i).1 (G j 3) + (A' i).1 p + B i) + ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * P.Rg (Z.Mx q) (G j) =
          (P.Rg (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (G j) + ip P.n (cf F.1) (G j 3)) + (F.1 0 + ∑ i ∈ range (rs.length + 4 + Z.nc), b.1.1 ^ (i + 1) * (A' i).1 p +
            ∑ i ∈ range (rs.length + 4 + Z.nc), b.1.1 ^ (i + 1) * B i) := fun j => by
        have f1 := F.2 (G j 3); have f2 : ∑ i ∈ range (rs.length + 4 + Z.nc), b.1.1 ^ (i + 1) * (A i).1 (G j 3) = _ := congrArg (·.1 (G j 3)) hF
        have f3 : P.Rg (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (G j) = ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * P.Rg (Z.Mx q) (G j) := by
          simp only [Slot.Rg, sum_mul, mul_sum, mul_assoc]; exact sum_comm
        simp only [mul_add, sum_add_distrib]
        linear_combination f1 + f2 - f3
      have kb : ∑ i ∈ range (rs.length + 4 + Z.nc), b.1.1 ^ (i + 1) * B i = ∑ i ∈ range Z.nc, b.1.1 ^ (rs.length + 4 + i + 1) * P.tru G (t.1 i).1 := by
        rw [sum_range_add, sum_eq_zero fun i m => by simp only [B, if_pos (mem_range.mp m), mul_zero], zero_add]; simp [B]
      replace q : F.1 0 + ∑ i ∈ range (rs.length + 4 + Z.nc), b.1.1 ^ (i + 1) * (A' i).1 p = _ := q
      rw [sum_range_succ, sum_congr rfl fun i (m : i ∈ range Z.nc) => by rw [if_pos (mem_range.mp m), if_pos (mem_range.mp m)], ← kb, if_neg (lt_irrefl _), if_neg (lt_irrefl _), one_mul, Slot.tru] at q
      rw [sum_congr rfl fun j _ => by rw [k j, mul_add], sum_add_distrib, ← sum_mul, o1, q]
      linear_combination (∑ j ∈ range (2 ^ P.ln), eqT (List.ofFn b.2) j * (P.Rg (fun p => ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn b.1.2) q * Z.Mx q p) (G j) + ip P.n (cf F.1) (G j 3)) + ∑ i ∈ range (rs.length + 4 + Z.nc), b.1.1 ^ (i + 1) * B i) * two0 (K := K)
    · by_cases t : ∀ r ∈ g.2, r.1 p = 0
      · obtain ⟨_, rfl, w⟩ := w t
        exact (mbatch_sim (d := p) _ _ _ _ _ _ _ _ hs.1 (bt _ _ (fun k l => by split_ifs <;> exact l) ⟨0, by norm_num, by simp only [apply_ite Pair.c, ite_self, filter_eq']; simp; exact w⟩)).bind
          fun _ y z => by obtain ⟨_, rfl, y⟩ := y fun r m => z r (List.mem_append_right _ m); exact y
      · exact (safe_true hs.1 _ fun _ => trivial).bind fun _ _ z => absurd (fun r m => z r (List.mem_append_left _ m)) t
  push Not at e
  have e0 := (e 0 (by positivity)).2
  have zr : ∀ r ∈ rs, r.1 (G 0 3) = 0 := fun r m => by
    obtain ⟨i, k, rfl⟩ := List.getElem_of_mem m; simpa [A, A', B, k, show i < rs.length + 4 by omega] using e0 i (by omega)
  obtain ⟨j, hj, w⟩ := y ⟨fun j a => (e j a).1, by_contra fun k => have ⟨i, a, b⟩ := z ⟨fun j a => (e j a).1, k⟩ fun r m => zr r (hr ▸ List.mem_append_right _ m); b (by
    have := e0 (rs.length + 4 + i) (by omega); simpa [A, A', B, show ¬ rs.length + 4 + i < rs.length by omega, CharTwo.add_eq_zero] using this)⟩ fun r m => zr r (hr ▸ List.mem_append_left _ m)
  have := e0 (rs.length + j) (by omega)
  simp only [A, A', B, Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left, show rs.length + j < rs.length + 4 by omega, if_true, add_zero, CharTwo.add_eq_zero] at this
  exact safe_chal0 hs.1 fun b => (safe_true hs.1 _ fun _ => trivial).bind fun g _ => (mbatch_sim (d := p) _ _ _ _ _ _ _ _ hs.1 (bt _ _ (fun k l => by split_ifs <;> exact l) ⟨j + 2, by omega, by
    simp only [apply_ite Pair.c, ite_self, filter_eq']; rw [this] at w; simp [show j + 2 < 6 by omega]; exact w⟩)).bind fun _ y z => by obtain ⟨_, rfl, y⟩ := y fun r m => z r (List.mem_append_right _ m); exact y
variable (dX) in
theorem sound (o : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, N.TF c * N.cd a c) {θ} (l : N.L0.OK ε θ) (R8 : N.L0.R = 8 ∧ 7 + N.L0.nv = 6 + N.nJ)
    (hf : Draw ε ((N.L0.c.n / (N.L0.d + 1) + N.L0.D + 2) / Fintype.card K + ∑ h ∈ range N.L0.R, θ h + 2 / Fintype.card K) N.L0.fch) (gen : ∀ x I, N.L0.c.gen x I ^ 2 ^ 32 = N.L0.c.gen x I)
    (dec : ∀ t, ∀ ρ < 128, N.L0.dec t (ρ + 128) = N.L0.dec t 128 ∧ N.L0.dec t ρ ^ 2 ^ 32 = N.L0.dec t ρ) {L1 Lr} (ch : Chain ε N.L0 (L1 :: Lr)) :
    IOP.Safe ε (fun T o => let W := N.bits (lo (ext T o.2.2 (L1 :: Lr) N.L0 0 2 o.2.1)); (T[1]?.bind fun t => t 0) = some o.1 ∧
      N.Y.Rows N.nJ W 3 ∧ Z.Top dX Rel N.nJ W o.1) (Z.V N dX pre L1 Lr) [] := by
  refine Lv.com_safe _ l fun u D f hp t x e => ?_
  let Rel := N.Y.Rows N.nJ (N.bits (lo f)) 3 ∧ Z.Top dX Rel N.nJ (N.bits (lo f)) x
  refine Safe.andThen (φ := fun b => b.2.length ≤ 3 ∧ ((∀ i, lo f i ^ 2 ^ 32 = lo f i) → ¬ Rel → (∀ r ∈ b.2, r.1 (up f) = 0) → b.1.2 ≠ ip (6 + N.nJ) b.1.1 (lo f)))
    (Safe.bind ?_ fun _ y => safe_check fun z => ⟨z, y⟩) fun b z => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a p y => ?_)
      (mopn_safe N.dK l hs.1 R8.1 hf (hs.d 1) h.d.2 (fun t ρ k => (dec t ρ k).1) ch (T := [] ++ [u] ++ [t]) rfl hp fun i => (b.2.getD i (c 0)).2))
  · by_cases c : (∀ i, lo f i ^ 2 ^ 32 = lo f i) ∧ ¬ Rel
    · exact (mid_safe h hs o c.1 c.2).mono fun _ a _ _ => a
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
end MkG
#print axioms MkG.sound
end TowerProofs
