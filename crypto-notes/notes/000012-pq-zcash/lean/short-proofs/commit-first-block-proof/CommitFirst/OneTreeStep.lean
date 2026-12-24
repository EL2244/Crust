import CommitFirst.RandomOracleStep
import CommitFirst.OneTreeProtocol
import CommitFirst.OneTreeChecker
/-! The step of the one-tree checker with G random. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances Fold
open TerminalVerifier.FieldLiftQuotients (nall pmap_get)
open UniformProbability LayoutChecks
attribute [local irreducible] Pr
section
variable {lane : ℕ} {ε : ℚ} {α : Type} {L : Lg}
def trOf1 (s : Sh) (L : Lg) (R : Rec) (a : List (D4 × A)) : Tr :=
  (⟨dup ((msgs1 s R).map (·.2.1)), dup (a.map (·.2))⟩, fun i => ((msgs1 s R)[i - 1]?).elim (fun _ => .leaf) fun x => nmOf L x.1 x.2.1)
theorem msgs1_fst (s : Sh) (R) : (msgs1 s R).map (·.1) = s.rounds1 := by ext i; simp [msgs1, Function.comp_def]
lemma dup01 [Inhabited α] (l : List α) : (dup l)[0]! = (dup l)[1]! := by simp [dup]
def Opd1 (s : Sh) (τ : Tr) (col : Array Ln) : Prop :=
  ∀ u < s.q, tb (τ.2 1 (1 + x1 s τ.1 u >>> s.d)) s.d (lanes s.RD) (x1 s τ.1 u) = some (pad col[u]! (lanes s.RD))
lemma opd1 {s : Sh} {R a} (r : range1 s (trOf1 s L R a).1 = true) (h : ∀ o ∈ ops1 s (trOf1 s L R a).1 R, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w)) :
    Opd1 s (trOf1 s L R a) R.col := fun u l => by
  simp only [ops1, List.forall_mem_map, List.mem_range, dz, List.length_map, List.length_range] at h
  have r := of_decide_eq_true (nall.1 r u l)
  rw [← h u l]
  generalize x1 s _ u >>> s.d = j at *
  have := k_pos { w := 4 + 4 * s.mt, n := 2 * s.p }
  have k : ∀ (m : Ln) n (e), e < n → (pad m n)[e]! = m[e]! := fun m n e x => by simp [pad, x, getElem!_def]; cases m[e]? <;> rfl
  dsimp only at this
  rw [show (trOf1 s L R a).1.M[1]! = pad R.M[1]! (4 + 4 * s.mt) by simp [trOf1, msgs1, Sh.rounds1, dup],
    show (trOf1 s L R a).2 1 = nmOf L { w := 4 + 4 * s.mt, n := 2 * s.p } (pad R.M[1]! (4 + 4 * s.mt)) by simp [trOf1, msgs1, Sh.rounds1]]
  simp (disch := omega) [nmOf, show 1 + j < 4 * Rs.k { w := 4 + 4 * s.mt, n := 2 * s.p } by omega, d4, k, mul_add]
variable (e : 0 ≤ ε) (Adm : D4 → Prop) (img : D4 → Sh) (f : D4 → Tx → Array Ln → ℕ) (P : D4 → Tr → Prop)
  (safe : ∀ c, Adm c → (img c).lane = lane ∧ (∀ r ∈ (img c).rounds1, r.ok) ∧ ((img c).rounds1.map (·.k)).sum ≤ 4096 ∧ HB ε (img c).rounds1 1 (P c))
include e safe
/-- **The hash layer.**  G uniform on all points; a menu (Adm, img, f, P) fixed before G; W any program: every record accepted inside W's log -/
theorem log_rom1 (W : OP α) {Q : ℕ} (d : W.Dep Q) : Pr (fun G => let L := W.log G []
      ¬ (Good (fun _ => True) L ∧ ∀ c R, Adm c → (check1 (img c) c (f c) R).In G L → (check1 (img c) c (f c) R).run G = 0 → ∃ a ∈ chP G lane (msgs1 (img c) R) 0 c, let τ := trOf1 (img c) L R a
        P c τ ∧ f c τ.1 R.col = 0 ∧ range1 (img c) τ.1 ∧ ∀ o ∈ ops1 (img c) τ.1 R, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w))) ≤
      Q * (ε + 4 * Q / 2 ^ 256) := by
  classical
  let root : D4 → Pos := fun c => if Adm c then ⟨(img c).rounds1, 1, 0, [], P c⟩ else .dead
  have rs : ∀ c, (root c).Safe ε := fun c => by
    unfold root; split; exacts [⟨(safe c ‹_›).2.1, (safe c ‹_›).2.2.2⟩, dead_safe]
  refine (Pr_mono fun G n g => n ⟨g.top, fun c R ad i r => ?_⟩).trans (log_good (S := fun t => (pos lane root t).Safe ε) e dead_safe
    (fun z a l r h => Pos.Safe.nx e (by split; exacts [rs _, h]) _) W d)
  clear n; generalize W.log G [] = L at *
  obtain ⟨l, -, n, -⟩ := safe c ad
  have k : root c = ⟨(msgs1 (img c) R).map (·.1), 1, 0, [], P c⟩ := by rw [msgs1_fst]; exact if_pos ad
  rw [check1, l] at i r; rw [chain_run] at r
  rcases h : chP G lane (msgs1 (img c) R) 0 c with _ | a <;> rw [h] at r; · cases r
  obtain ⟨u, v⟩ := chain_in g _ _ _ _ 1 (P c) i (by rw [← msgs1_fst _ R, List.map_map] at n; rw [Nat.zero_add]; exact n) k (k ▸ rs c) a h
  simp only [List.reverse_nil, List.nil_append, Option.map_some] at u r
  split at r; swap; · cases r
  rename_i y; replace u := (if_pos y) ▸ u
  have := opens_in g (f := fun ok => if ok then f c _ R.col else 3) _ u (by rw [r]; simp)
  refine ⟨a, rfl, v _ fun j x w => ⟨?_, by simp [trOf1, w], ?_⟩, this.1.symm.trans r, y.2, this.2⟩
  · simp only [trOf1, dup, Nat.add_comm 1, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, w, Option.map_some, Option.getD_some]
    simp only [msgs1, List.getElem?_mapIdx, Option.map_eq_some_iff] at w
    obtain ⟨_, -, rfl⟩ := w; exact (pad_pad ..).symm
  · simp only [trOf1, dup, Nat.add_comm 1, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map]; cases a[j]? <;> rfl
end
attribute [local irreducible] front2 decW1 check1 chP B1 Cs parseF lkM final Lv.init envV back1
variable [Fact (cOk = true)]
section
variable {X S0 : Type} {s : Sh} (N : Env E F (Fin 128) s)
noncomputable def _root_.CommitFirst.Env.one : Env1 E F s := ⟨N.hF, N.hK, N.L1, N.h1, N.L2.B.e, N.L2.B.es 0, fun e => by simpa [e] using N.L2.B.dual 0 0, N.om, N.o1, N.hr⟩
variable (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → F) (W : S0 → Pl (Fin s.RD) s.mu s.J → Fin 128 → F) (dX : Ln → X) (τ : Tr) (o : S0)
local notation "P" => N.one.t1 front ck val W
noncomputable def u1 : T3.C1 E F (Fin s.RD) (Fin s.p) (Fin s.p → F × F) (Fin s.n1) s.mu s.J :=
  ⟨dTb toE 1 s.d _ _ (τ.2 1), dPin _ τ.1.C[1]!, fun p => N.L1.B.wt (fun b => τ.1.c (s.iF + b) 0) (W o p), h1 toE s τ, τ.1.c s.iZ 0, dGam _ (·.1) s.p _ 8 τ.1.C[s.iZ + 1]!⟩
noncomputable def dY1 (ζ : F) (h : E[X]) (m : Ln) := N.L1.el ζ fun c => if c + 1 < s.mu then mL m c else aeval ζ h
/-- the leaf of T1.tree at τ -/
def leaf1 (cl : X → Prop → Prop → (((Pl (Fin s.RD) s.mu s.J → F) → Prop) → Prop) → Prop) : Prop :=
  let t := u1 N W τ o; let y : Fin s.p → F := (mL τ.1.M[2]! ·); let y' := dY1 N t.ζ t.h τ.1.M[s.iZ + 1]!
  let z := dPol toE (syL τ.1.M[s.iZ + 2]! s.Kone) 0 s.Kone; let Q := dPos s.q _ τ.1.C[s.iZ + 2]!; let oq := fun u => (P).p1.ix (Q u); let gm := τ.1.c s.iS 0
  let Ts := fun u : Fin s.q => mL τ.1.M[s.iS]! u; let e := fun b : Fin s.nh => τ.1.c (s.iS + 1 + b) 0
  cl (dX τ.1.M[1]!) (ck o ∧ (∀ u, (P).p1.rng (Q u)) ∧ ∀ β, e β ≠ 0)
    (N.L1.ckh t.h (val o + ∑ b : Fin 7, (- (N.L1.B.fr ^ 2 ^ (b.rev : ℕ)) (mL τ.1.M[s.iF + b]! 0) + τ.1.c (s.iF + b) 0 * mL τ.1.M[s.iF + b]! 0)) ∧
      N.L1.top t.ζ y' = aeval t.ζ t.h ∧ z.degree < (P).κ ∧ (∀ u, t.tb.2 (oq u) ∧ z.eval ((P).p1.x (oq u)) = prj E (P).u0 (Ts u)) ∧
      ∑ u : Fin s.q, gm ^ ((u : ℕ) + 1) * (Ts u - (P).Tv t y y' (oq u) 0) + ∑ b, w6 (e b) (mL τ.1.M[s.iS + 1 + b]! ·) = (P).endv t oq gm e)
    fun Wit => PinRoundKnowledge.Good (P).p1.x t.tb.1 (P).κ (P).a (N.L1.Wv (P).p1.x t.tb.1 ((P).P1.ξ t.ω) ((P).P1.φ t.ω) y t.ζ (N.L1.psi t.Bw t.ζ) y')
      (fun i => t.tb.2 i ∧ z.eval ((P).p1.x i) = prj E (P).u0 ((P).Tv t y y' i (t.tb.1 i))) fun π => Wit (N.L1.arr π)
theorem bal_1 (p b) : Bal fun (x : Fin (8 + (p + b)) → F) (_ : Fin 1) => dGam (Fin p) (·.1) p b 8 (.ofFn x) :=
  ((bal_z p b).comp (g := Prod.snd) fun q => (Pr_equiv (.prodComm _ _) fun c => q c.1).le.trans (TerminalLayers.Pr_fst q)).comp (.bij (Equiv.funUnique (Fin 1) _).symm.bijective)
theorem walk_t1 (h : s.q ≤ 28 ∧ s.d + clog s.mt ≤ 32) {Φ : X → Tr → S0 → Prop} (hf : ∀ x, Fol (1 / 2 ^ s.lam) s.fr 2 (front x) (Φ x)) (cl) :
    Fol (1 / 2 ^ s.lam) s.rounds1 1 ((P).tree s.epsOne cl) fun τ a => (∀ j, (dPin s.p τ.1.C[1]! j).1 ∈ Aset F) ∧ τ.1.c s.iZ 0 ∈ Aset F →
      ∃ o, Φ (dX τ.1.M[1]!) τ o ∧ a = leaf1 N front ck val W dX τ o cl := by
  have e0 : (0 : ℚ) ≤ 1 / 2 ^ s.lam := by positivity
  have lb : ∀ g, s.lab g ≤ 1 / 2 ^ s.lam * 2 ^ g := fun g => by rw [Sh.lab]; exact le_of_eq (by ring)
  refine .round (fun m nm => (dX m, dTb toE 1 s.d _ _ nm)) _ (bal_pin _) (lb _) fun m0 n0 x0 => .at (j := 2) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a r => (n (a.2.2 ▸ r.1)).elim
  refine .free (fun m j => mL m j) fun y => (hf _).bind fun o => .at (j := s.iF) (by simp [Sh.fr, Sh.iF, Sh.iC, Sh.iU, Sh.iT, Sh.iH, Sh.iE, Sh.iN]; omega) ?_
  refine (Fol.iter (lb _) (mL · 0) 7 _ _ (fun b x m => - (N.L1.B.fr ^ 2 ^ (b.rev : ℕ)) m + x * m) _ fun _ _ _ _ => by rw [sub_eq_add_neg, add_assoc]; rfl).bind fun f => ?_
  refine .at (j := s.iZ) rfl (.round (fun m _ => dPol toE (syL m (8 * s.J)) 0 (8 * s.J)) _ (bal_0 _) (lb _) fun m2 n2 x2 => ?_)
  split; swap; · rename_i n; exact .dead e0 fun τ a _ _ _ _ r => (n (a.2.2 ▸ r.2)).elim
  refine .round (fun m _ => dY1 N _ (dPol toE (syL m2 (8 * s.J)) 0 (8 * s.J)) m) _ (bal_1 _ _) (lb _) fun m3 n3 x3 => .at (j := s.iZ + 2) rfl ?_
  refine .round (fun m _ => dPol toE (syL m s.Kone) 0 s.Kone) _ (bal_pos h.1 h.2) (lb _) fun m4 n4 x4 => .at (j := s.iS) rfl <| .round (fun m _ j => mL m j) _ (bal_0 _) (lb _) fun m5 n5 x5 => ?_
  refine (Fol.iter (lb _) (fun m (j : Fin 6) => mL m j) _ _ _ (fun _ x m => w6 x m) _ fun _ _ _ _ => rfl).bind fun e => .ret ?_
  obtain ⟨e1, e2⟩ := e; obtain ⟨f1, f2⟩ := f
  generalize Array.ofFn x0 = c0, Array.ofFn x2 = c2, Array.ofFn x3 = c3, Array.ofFn x4 = c4, Array.ofFn x5 = c5
  rintro τ ⟨a, b⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨c, d⟩ u rfl ⟨rfl, rfl, rfl⟩ -
  obtain rfl := funext a; obtain rfl := funext c; dsimp only at b d; subst b d
  exact ⟨o, u, rfl⟩
variable {N front ck val W dX τ o} {y : Fo} {col : Array Ln} (c0 : τ.1.C[0]! = τ.1.C[1]!)
  (h : ∀ v ∈ back1 s τ.1 (.init s.m s.J) y (tab s.q fun u => cols col[u]! s.RD), v = true)
include c0 h
lemma ref1 : ((∀ j, (dPin s.p τ.1.C[1]! j).1 ∈ Aset F) ∧ τ.1.c s.iZ 0 ∈ Aset F) ∧ τ.1.nz (s.iS + 1) s.nh = true := by
  rw [back1] at h; have := h _ (.head _)
  simp only [Bool.and_eq_true, nall, deg4_iff] at this
  exact ⟨⟨fun j => c0 ▸ this.1.1 j j.2, this.1.2⟩, this.2⟩
theorem back_leaf1 (f : s.fit = true) (I : IsV s N) (r : range1 s τ.1 = true) (O : Opd1 s τ col) (k : ck o) (hv : val o = y.v)
    (hW : ∀ p (u : Fin 128), W o p u = y.Ap[p.1.1]! * (τ.1.hx s.iC s.CBn)[2 * (s.mu * p.2.2 + p.2.1) + u / 64]! * y.ee[u.1 % 64]!) :
    leaf1 N front ck val W dX τ o fun _ g a _ => g ∧ a := by
  obtain ⟨-, nz⟩ := ref1 c0 h
  simp only [back1, List.forall_mem_cons, decide_eq_true_eq, nall] at h
  obtain ⟨-, a1, a2, a3, -⟩ := h
  have ft := fits f
  have r1 : ∀ u < s.q, x1 s τ.1 u < s.n1 := fun u l => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (by
    rw [← Nat.shiftRight_eq_div_pow]; exact of_decide_eq_true (nall.1 r u l))
  let oq := fun u => (P).p1.ix (dPos s.q _ τ.1.C[s.iZ + 2]! u)
  have ho : ∀ u, (oq u).1 = x1 s τ.1 u := fun u => Nat.mod_eq_of_lt (r1 u u.2)
  have hx : ∀ u, algebraMap E F ((P).p1.x (oq u)) = om (x1 s τ.1 u) := fun u => ho u ▸ I.om _
  have c1 := fun u : Fin s.q => dTb_at (ho u) (O u u.2)
  refine ⟨⟨k, fun u => r1 u u.2, nz_ok (fun _ => rfl) nz⟩, by rw [hv]; exact ckh1 I _ y ft.2.1 a1, top_el I.s1 _ (mL _) _, hp_deg _ _ _,
    fun u => ⟨(c1 u).1, (algebraMap E F).injective ?_⟩, ?_⟩
  · have := a2 u u.2
    rw [zs, tab_get _ u.2, ← hp_ev (fun i l => sy_mem _ _ (by omega)) (by unfold Sh.Kone; unfold Sh.Kmid at ft; omega), ← hx, prm_eq,
      aeval_algebraMap_apply_eq_algebraMap_eval] at this
    refine this.trans (congrArg (fun a => algebraMap E F (prj E a _)) ?_)
    show _ = N.L2.B.es 0
    rw [I.b2]; rfl
  have iz : s.iS = s.iZ + 3 ∧ s.iP = s.iS + 1 + s.nh ∧ 2 < s.iZ := ⟨rfl, rfl, by unfold Sh.iZ; omega⟩
  have tc : ∀ g i, i < s.iP → i ≠ s.iZ → (tz s τ.1 g).C[i]! = τ.1.C[i]! := fun g i a b => (tab_get _ a).trans (if_neg b)
  have tZ : ∀ g j, j < 8 + s.p + s.mu → (tz s τ.1 g).c s.iZ j = if j = 0 then ze s τ.1 else τ.1.c (s.iZ + 1) j := fun g j a => by
    rw [Tx.c, tz, tab_get _ (by omega), if_pos rfl, tab_get _ a]
  have z0 : ∀ g, ze s (tz s τ.1 g) = ze s τ.1 := fun g => tZ g 0 (by omega)
  have x0 : ∀ g u, x1 s (tz s τ.1 g) u = x1 s τ.1 u := fun g u => by simp only [x1, Tx.pos, Tx.c, tc g (s.iZ + 2) (by omega) (by omega)]
  generalize hg : tab s.q (fun u => τ.1.m s.iS u + _) = g at a3
  have := final_eq (front := front) (ck := ck) (val := val) (Wf := W) I (tz s τ.1 g) (u1 N W τ o) (oq := oq) (col := tab s.q fun u => cols col[u]! s.RD) ⟨by rw [tc g 0 (by omega) (by omega), c0]; rfl, (z0 g).symm,
    Prod.ext (funext fun j => ((tZ g (8 + j) (by omega)).trans (if_neg (by omega))).symm) (funext fun j => ((tZ g (8 + s.p + j) (by omega)).trans (if_neg (by omega))).symm)⟩
    (z0 g ▸ B1_eq I τ.1 y ft.2.2.2.2.2.2.2.2.2.2.2 hW) (fun u => (ho u).trans (x0 g u).symm) (fun u i => by rw [tab_get _ u.2]; exact (c1 u).2 i)
    (by rw [Cs] at a3 ⊢; exact a3)
  have tm : ∀ b : Fin s.nh, (tz s τ.1 g).M[s.iS + 1 + b]! = τ.1.M[s.iS + 1 + b]! := fun b => (tab_get _ (by omega)).trans (if_neg (by omega))
  simp only [Tx.c, Tx.m.eq_1 _ (_ + 1 + _), tm, tc g s.iS (by omega) (by omega), fun b : Fin s.nh => tc g (s.iS + 1 + b) (by omega) (by omega)] at this
  refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl ?_) rfl) this
  have := u.2
  rw [show (tz s τ.1 g).m s.iS u = g[u.1]! by
    rw [Tx.m, tz, tab_get _ (by omega), if_pos rfl, tab_get _ (by omega), tab_get _ (by omega), if_pos (by omega), if_neg (by omega),
      show 2 * u.1 / 2 = u by omega, show (2 * u.1 + 1) / 2 = u by omega, gt_eq, if_pos (by rw [← hg, tab_size]; omega)],
    ← hg, tab_get _ u.2, sub_eq, Yt, pmap_get _ u.2]
  dsimp only
  rw [sum_eq, sum_eq, sum_range, sum_range, D1, z0, ← hx, hz_eq _ _ (by omega)]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (Eq.trans ?_ (I.s1.kxc _ _ _ _).symm))
  · rw [gx, pmap_get _ u.2, tab_get _ j.2, x0, tZ _ _ (by omega), if_neg (by omega), hx, Tx.c.eq_1 _ 0, tc _ 0 (by omega) (by omega), c0]
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, sub_eq, zero_add, div_eq_mul_inv, mul_right_comm _ _⁻¹, mul_assoc]; rfl
  · simp only [Pi.zero_apply, zero_smul, sum_const_zero, zero_sub, CharTwo.neg_eq, fun c : Fin s.mu => (tZ #[] (8 + s.p + c) (by omega)).trans (if_neg (by omega))]; rfl
end
namespace Img
variable (m : Img)
/-- admitted, one tree; m.l = oneL of the shape text -/
def Ok1 : Prop := m.s.adm1 m.b = true ∧ wfF (parseF m.b) (cnOf m.l) 4 = true ∧ gwF m.b (parseF m.b).d = true ∧ m.s.Cert1
/-- the shape fits, and at the leaf of the one tree at τ every set of columns of the log's table that pass names cells with Wit -/
def Got1 (Wit : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop) (τ : Tr) : Prop := ∃ f : m.s.fit = true,
  leaf1 (envV f) (fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (·.ok) (·.v) (Ws (ax (parseF m.b).d.NI _).nC) stm τ (m.out τ.1)
    fun x _ _ got => got fun om => Wit x (cells (envV f) m.lk om)
variable {m} (h : m.Ok1) {Wit : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop} (hW : ∀ x v, RelF m.b (parseF m.b) (cnOf m.l) v x → Wit x v)
include h
lemma adm1 : (m.s.fit = true ∧ lkOk (parseF m.b) m.lk = true) ∧ (m.s.q ≤ 28 ∧ m.s.d + clog m.s.mt ≤ 32) ∧ 3 ≤ m.s.gg ∧
    (m.s.rounds1.map (·.k)).sum ≤ 4096 ∧ ∀ r ∈ m.s.rounds1, r.ok := by
  have := h.1; simp only [Sh.adm1, Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨⟨this.1.1.2, this.1.2⟩, this.2⟩
include hW
theorem safe1 : HB (1 / 2 ^ m.s.lam) m.s.rounds1 1 fun τ => τ.1.M[0]! = τ.1.M[1]! ∧ τ.1.C[0]! = τ.1.C[1]! → ∀ col, verdict (alg1 m.s τ.1 m.b col) = 0 →
    range1 m.s τ.1 = true → Opd1 m.s τ col → m.Got1 Wit τ := by
  obtain ⟨⟨f, l⟩, a, g, -⟩ := adm1 h
  have e : cnOf m.l = 2 * (2 ^ m.l[8]! * m.l[0]!) := Nat.mul_assoc ..
  have := walk_t1 (envV f) _ (·.ok) (·.v) (Ws (ax (parseF m.b).d.NI _).nC) stm a (front_fol m.s m.b _ m.lk rfl g) _ id [] _
    (T1.sound ((envV f).one.ok h.2.2.2 _ _ _ _) (fun x om => Wit x (cells (envV f) m.lk om)) fun x om => by
      have w := h.2.1
      unfold cells
      show Holds _ ((ax _ _).fr m.b (cnOf m.l) m.lk x).run
      rw [e] at w hW ⊢
      exact (front_sym _ (e ▸ le_clog _) w h.2.2.1 l x _).1.mono fun o k n => k fun r => n (hW _ _ r)) fun a x τ y => Exists.intro a (And.intro x y)
  rw [List.append_nil] at this
  refine this.mono ?_
  rintro τ ⟨_, p, q⟩ c0 col v r O
  have v : ∀ x ∈ alg1 m.s τ.1 m.b col, x = true := by
    rw [verdict] at v; split at v; exacts [List.all_eq_true.1 ‹_›, by omega]
  obtain ⟨v0, v⟩ := List.forall_mem_cons.1 v
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, u, rfl⟩ := q (ref1 c0.2 v).1
  obtain ⟨u1, u2, u3, u4, u5⟩ := u fun _ _ => by rw [c0.1]; rfl
  obtain rfl := eq_true (u5 v0); obtain rfl := funext u2; obtain rfl := funext u3; obtain rfl := funext u4; cases u1
  have := back_leaf1 (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws (ax (parseF m.b).d.NI _).nC) (dX := stm) c0.2 v f (isV f) r O
    (o := m.out τ.1) trivial rfl fun p u => congrArg (_ * · * _) ((congrFun (hx_eq fun _ => rfl) _).trans (by simp [gt, getElem!_def]; split <;> simp [*]; rfl))
  exact ⟨f, p this.1 this.2⟩
end Img
variable {lane lam Q : ℕ} {Adm : D4 → Prop} {img : D4 → Img} {Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop}
  (H : ∀ c, Adm c → (img c).Ok1 ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v)
include H
/-- **The step.**  G uniform on all points; the menu is fixed before G; every record accepted inside the log of a program W with Q calls -/
theorem log_step1 {α} (W : OP α) (d : W.Dep Q) : Pr (fun G => ¬ ∀ c R, Adm c → let V := chkR1 (img c).s c (img c).b (some R); V.In G (W.log G []) → V.run G = 0 →
    ∃ a ∈ chP G lane (msgs1 (img c).s R) 0 c, (img c).Got1 (Wit c) (trOf1 (img c).s (W.log G []) R a)) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) :=
  (Pr_mono fun _ x k => x fun c R u v w => have ⟨a, q, y⟩ := k.2 c R u v w; ⟨a, q, y.1 ⟨dup01 _, dup01 _⟩ _ y.2.1 y.2.2.1 (opd1 y.2.2.1 y.2.2.2)⟩).trans
    (log_rom1 (by positivity) Adm (fun c => (img c).s) (fun c t col => verdict (alg1 (img c).s t (img c).b col)) _ (fun c h => have k := H c h; have a := Img.adm1 k.1
      ⟨k.2.1, a.2.2.2.2, a.2.2.2.1, (Img.safe1 k.1 k.2.2.2).le (by gcongr; exacts [one_le_two, k.2.2.1])⟩) W d)
/-- on records: A names cid and record; Q counts A's calls and the checker's -/
theorem rec_step1 (A : OP (D4 × Option Rec)) : let W := A.bind fun o => chkR1 (img o.1).s o.1 (img o.1).b o.2
    W.Dep Q → Pr (fun G => let c := (A.run G).1; Adm c ∧ W.run G = 0 ∧ ¬ ∃ R ∈ (A.run G).2, ∃ a ∈ chP G lane (msgs1 (img c).s R) 0 c,
      (img c).Got1 (Wit c) (trOf1 (img c).s (W.log G []) R a)) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) := by
  intro W d
  refine (Pr_mono fun G ⟨a, r, n⟩ k => n ?_).trans (log_step1 H W d)
  have i := in_bind (log_in (G := G) W [] nofun).2
  rw [run_bind] at r
  rcases h : (A.run G).2 with _ | R <;> rw [h] at i r; · cases r
  exact ⟨R, rfl, k _ R a i r⟩
/-- **The step, on wires**: Dec's calls are counted; the statement is the wire's first 32 bytes -/
theorem fc_step1 (A : OP (D4 × ByteArray)) : let W := A.bind fun o => chkW1 (img o.1).s o.1 (img o.1).b o.2
    W.Dep Q → Pr (fun G => let c := (A.run G).1; let w := (A.run G).2; Adm c ∧ W.run G = 0 ∧ ¬ ∃ R ∈ (decW1 (img c).s (img c).b w).run G,
      ∃ a ∈ chP G lane (msgs1 (img c).s R) 0 c, let τ := trOf1 (img c).s (W.log G []) R a
        d4 τ.1.M[1]! 0 = .rd w 0 ∧ (img c).Got1 (Wit c) τ) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) := by
  have := rec_step1 (Q := Q) H (A.bind fun o => (decW1 (img o.1).s (img o.1).b o.2).bind fun R => .ret (o.1, R.filter fun R => d4 (pad R.M[1]! 4) 0 = .rd o.2 0))
  intro W d
  have e : ∀ G, OP.run G (A.bind fun o => (decW1 (img o.1).s (img o.1).b o.2).bind fun R => .ret (o.1, R.filter fun R => d4 (pad R.M[1]! 4) 0 = .rd o.2 0)) = (_, _) :=
    fun G => (run_bind _).trans (run_bind _)
  rw [bind_assoc, show OP.bind _ A = W from congrArg (A.bind ·) (funext fun o => bind_assoc _ _ _)] at this
  refine (Pr_mono fun G x => ?_).trans (this d)
  rw [e]; refine ⟨x.1, x.2.1, fun ⟨R, p, a, q, y⟩ => ?_⟩
  obtain ⟨p1, p2⟩ := Option.mem_filter_iff.1 p
  refine x.2.2 ⟨R, p1, a, q, Eq.trans ?_ (of_decide_eq_true p2), y⟩
  rw [show (trOf1 _ _ R a).1.M[1]! = pad R.M[1]! (4 + 4 * (img (A.run G).1).s.mt) by simp [trOf1, msgs1, Sh.rounds1, dup]]
  simp (disch := omega) [d4, pad]
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.fc_step1
