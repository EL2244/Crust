import CommitFirst.LevelOneRefinement
import CommitFirst.LevelTwoRefinement
import CommitFirst.FrontRefinement
import CommitFirst.ClosedFrontAdmission
import CommitFirst.WireDecoder
/-! The step of the executable checker with G random. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances Fold
open TerminalVerifier.FieldLiftQuotients (nall)
open UniformProbability LayoutChecks
attribute [local irreducible] Pr front2 decW check chP B1 B2 Cs T2 parseF lkM final last Lv.init envV w2 back
/-- the columns that the run opened are those of the log's tables -/
def Opd (s : Sh) (τ : Tr) (col : Array Ln) : Prop :=
  (∀ u < s.q, tb (τ.2 0 (1 + x1 s τ.1 u >>> s.d)) s.d (lanes s.RD) (x1 s τ.1 u) = some (pad col[u]! (lanes s.RD))) ∧
  ∀ u < s.q2, tb (τ.2 1 (0 + x2 s τ.1 u >>> s.d2)) s.d2 (lanes s.rE) (x2 s τ.1 u) = some (pad col[s.q + u]! (lanes s.rE)) ∧
    tb (τ.2 (s.iZ + 1) (0 + x2 s τ.1 u >>> s.d2)) s.d2 (lanes s.rL) (x2 s τ.1 u) = some (pad col[s.q + s.q2 + u]! (lanes s.rL))
lemma rng {s : Sh} {t} (r : range s t = true) : (∀ u < s.q, x1 s t u >>> s.d < s.mt) ∧ ∀ u < s.q2, x2 s t u >>> s.d2 < s.mt2 := by simpa [range, nall] using r
lemma opd {s : Sh} {L R a} (r : range s (trOf s L R a).1 = true) (h : ∀ o ∈ ops s R (trOf s L R a).1, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w)) :
    Opd s (trOf s L R a) R.col := by
  simp only [ops, List.forall_mem_append, List.forall_mem_map, List.mem_range, dz, List.length_map, List.length_range] at h
  have r := rng r
  have z : s.rounds[s.iZ + 1]? = some { w := 4 * s.mt2, n := 2 * s.pL } := by
    rw [Sh.rounds, List.append_assoc, List.append_assoc, List.getElem?_append_right, show s.iZ + 1 - _ = 1 from ?_]; rfl
    all_goals simp [Sh.iZ, Sh.iF, Sh.iC, Sh.iU, Sh.iT, Sh.iH, Sh.iE, Sh.iN]; omega
  refine ⟨fun u l => ?_, fun u l => ⟨?_, ?_⟩⟩
  · rw [nm_top (i := 0) rfl (by have := r.1 u l; dsimp only; omega), mul_add]; exact h.1.1 u l
  · rw [nm_top (i := 1) rfl (by have := r.2 u l; dsimp only; omega), zero_add]; exact h.1.2 u l
  · rw [nm_top z (by have := r.2 u l; dsimp only; omega), zero_add]; exact h.2 u l
variable [Fact (cOk = true)]
lemma dTb_at {o d r n nm} {x : Fin n} {y c} (e : x.1 = y) (h : tb (nm (o + y >>> d)) d (lanes r) y = some (pad c (lanes r))) :
    (dTb toE o d r n nm).2 x ∧ ∀ i, algebraMap E F ((dTb toE o d r n nm).1 x i) = (cols c r)[i.1]! := by
  subst e; simp only [dTb, h, Option.isSome_some, Option.getD_some, cols, pad_pad, true_and]
  exact fun i => toE_eq (by rw [tab_get _ i.2]; exact sv_mem _)
section
variable {X S0 : Type} {s : Sh} {N : Env E F (Fin 128) s} {front : X → Pt S0} {ck val W} {dX : Ln → X} {τ : Tr} {y : Fo} {col : Array Ln}
  (h : ∀ v ∈ back s τ.1 (.init s.m s.J) (.init s.m2 s.J2) y (tab s.q fun u => cols col[u]! s.RD) (tab s.q2 fun u => cols col[s.q + u]! s.rE ++ cols col[s.q + s.q2 + u]! s.rL), v = true)
include h
lemma ref_ok : Ref s τ ∧ τ.1.nz (s.iS + 1) s.nh = true := by
  rw [back] at h; have := h _ (.head _)
  simp only [refuse, Bool.and_eq_true, nall, deg4_iff] at this
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := this
  exact ⟨⟨fun j => a j j.2, fun j => by simpa [pin2, dPin, Tx.c] using b j (by unfold Sh.np; omega), c, fun j => by simpa [pin2, dPin, Tx.c] using b (s.pE + j) (by unfold Sh.np; omega), d⟩, e⟩
/-- the checker's tests give the tree's refusals and checks -/
theorem back_leaf (f : s.fit = true) (I : IsV s N) (r : range s τ.1 = true) (O : Opd s τ col) {o} (k : ck o) (hv : val o = y.v)
    (hW : ∀ p (u : Fin 128), W o p u = y.Ap[p.1.1]! * (τ.1.hx s.iC s.CBn)[2 * (s.mu * p.2.2 + p.2.1) + u / 64]! * y.ee[u.1 % 64]!) :
    leafT N toE front ck val W dX τ o fun _ g a _ => g ∧ a := by
  obtain ⟨rf, nz⟩ := ref_ok h
  simp only [back, List.forall_mem_cons, decide_eq_true_eq] at h
  obtain ⟨-, a1, a2, a3, a4, a5, -⟩ := h
  have r := rng r; have ft := fits f
  have r1 : ∀ u < s.q, x1 s τ.1 u < s.n1 := fun u l => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (by rw [← Nat.shiftRight_eq_div_pow]; exact r.1 u l)
  have r2 : ∀ u < s.q2, x2 s τ.1 u < s.n2 := fun u l => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (by rw [← Nat.shiftRight_eq_div_pow]; exact r.2 u l)
  have D : Rd1 N τ.1 (t1 N toE W τ o) fun u => (N.t3 front ck val W).p1.ix (dPos s.q _ τ.1.C[s.iZ + 2]! u) :=
    ⟨f, I, rfl, rf.2.2.1, rfl, fun _ => rfl, rfl, fun u => Nat.mod_eq_of_lt (r1 u u.2), I.s1.unit_eq (ze s τ.1) (fun c => τ.1.c s.iZ (8 + s.p + c)) _ a2⟩
  have c1 := fun u : Fin s.q => dTb_at (D.o u) (O.1 u u.2)
  refine ⟨⟨k, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun u => ?_⟩
  · exact .of_mul_eq_one_right _ D.un
  · exact fun u => r1 u u.2
  · exact nz_ok (fun _ => rfl) nz
  · exact fun u => r2 u u.2
  · rw [hv]; exact ckh1 I _ y ft.2.1 a1
  · exact fun u => (c1 u).1
  · exact final_eq I τ.1 (t1 N toE W τ o) ⟨rfl, rfl, rfl⟩ (B1_eq I τ.1 y ft.2.2.2.2.2.2.2.2.2.2.2 hW) D.o (fun u i => by rw [tab_get _ u.2]; exact (c1 u).2 i) a3
  · have := ckh2 D a4; rw [w2_eq front ck val W D] at this; exact this
  · exact top_el I.s2 _ (mL _) _
  · exact fun _ => hp_deg _ _ _
  have e : ((N.t3 front ck val W).p2.ix (dPos s.q2 _ τ.1.C[s.iP + 4]! u)).1 = x2 s τ.1 u := Nat.mod_eq_of_lt (r2 u u.2)
  have cE := dTb_at e (O.2 u u.2).1; have cL := dTb_at e (O.2 u u.2).2
  refine ⟨cE.1, cL.1, last_ok front ck val W D a5 u _ ((I.om _).trans (congrArg _ e)) _ ?_⟩
  rw [tab_get _ u.2]
  rintro (i | i)
  · exact (cE.2 i).trans (by simp [ix2, cols, getElem!_def, Array.getElem?_append])
  · exact (cL.2 i).trans (by simp [ix2, cols, getElem!_def])
end
/-- an image: shape numbers and dump -/
structure Img where (l : List ℕ) (b : ByteArray)
namespace Img
variable (m : Img)
abbrev s : Sh := shL m.l (parseF m.b)
abbrev lk := lkF (lkM (parseF m.b))
/-- admitted: the checker's tests, the well-formedness test wfF, the certificate -/
def Ok : Prop := m.s.adm m.b = true ∧ wfF (parseF m.b) (cnOf m.l) 4 = true ∧ gwF m.b (parseF m.b).d = true ∧ m.s.Cert
def stm (a : Ln) (i : ℕ) : TowerField.K := a[i]!.toBitVec
/-- the end of the front as the checker computes it -/
def out (t : Tx) : CommitFirst.Out F (Fin (parseF m.b).d.RD) (Fin 64) m.s.CBn := let y := front3 m.s m.b (parseF m.b) t
  ⟨y.v, (y.ee[·.1]!), (y.Ap[·.1]!), fun i => t.c (m.s.iC + i) 0, True⟩
/-- The two-stage extractor on the tables and values of τ: a' joined columns pass, every such set names (y, G); a columns of tree 1 pass under them,
and every such set names cells with Wit -/
def Got (Wit : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop) (τ : Tr) : Prop := ∃ f : m.s.fit = true,
  leafT (envV f) toE (fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (·.ok) (·.v) (Ws (ax (parseF m.b).d.NI _).nC) stm τ (m.out τ.1)
    fun x _ _ got => got fun om => Wit x (cells (envV f) m.lk om)
variable {m} (h : m.Ok) {Wit : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop} (hW : ∀ x v, RelF m.b (parseF m.b) (cnOf m.l) v x → Wit x v)
include h
lemma adm : (m.s.fit = true ∧ lkOk (parseF m.b) m.lk = true) ∧ (m.s.q ≤ 28 ∧ m.s.q2 ≤ 28 ∧ m.s.d + clog m.s.mt ≤ 32 ∧ m.s.d2 + clog m.s.mt2 ≤ 32) ∧ 3 ≤ m.s.gg ∧
    (m.s.rounds.map (·.k)).sum ≤ 4096 ∧ ∀ r ∈ m.s.rounds, r.ok := by
  have := h.1; simp only [Sh.adm, Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨⟨this.1.1.2, this.1.2⟩, this.2⟩
include hW
theorem safe : HB (1 / 2 ^ m.s.lam) m.s.rounds 0 fun τ => ∀ col, verdict (alg m.s m.b τ.1 col) = 0 → range m.s τ.1 = true → Opd m.s τ col → m.Got Wit τ := by
  obtain ⟨⟨f, l⟩, a, g, -⟩ := adm h
  refine ((walk_t3 (envV f) toE _ _ _ _ stm a (front_fol m.s m.b _ m.lk rfl g) _).close (fc_holds (envV f) (ax _ _) h.2.2.2 h.2.1 h.2.2.1 l hW)).mono ?_
  rintro τ ⟨_, p, q⟩ col v r O
  have v : ∀ x ∈ alg m.s m.b τ.1 col, x = true := by
    rw [verdict] at v; split at v; exacts [List.all_eq_true.1 ‹_›, by omega]
  obtain ⟨v0, v⟩ := List.forall_mem_cons.1 v
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, u, rfl⟩ := q (ref_ok v).1
  obtain ⟨u1, u2, u3, u4, u5⟩ := u fun _ _ => rfl
  obtain rfl := eq_true (u5 v0); obtain rfl := funext u2; obtain rfl := funext u3; obtain rfl := funext u4; cases u1
  have := back_leaf (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws (ax (parseF m.b).d.NI _).nC) (dX := stm) v f (isV f) r O
    (o := m.out τ.1) trivial rfl fun p u => congrArg (_ * · * _) ((congrFun (hx_eq fun _ => rfl) _).trans (by simp [gt, getElem!_def]; split <;> simp [*]; rfl))
  exact ⟨f, p this.1 this.2⟩
end Img
theorem HB.le {ε ε' : ℚ} (e : ε ≤ ε') : ∀ {l i P}, HB ε l i P → HB ε' l i P
  | [], _, _, h => h
  | _ :: _, _, _, h => fun m nm => (Pr_mono fun _ n k => n (HB.le e k)).trans ((h m nm).trans (by gcongr))
variable {lane lam Q : ℕ} {Adm : D4 → Prop} {img : D4 → Img} {Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop}
  (H : ∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v)
include H
/-- **The step.**  G uniform on all points; the menu is fixed before G; every record accepted inside the log of a program W with Q calls -/
theorem log_step {α} (W : OP α) (d : W.Dep Q) : Pr (fun G => ¬ ∀ c R, Adm c → let V := chkR (img c).s c (img c).b (some R); V.In G (W.log G []) → V.run G = 0 →
    ∃ a ∈ chP G lane (msgs (img c).s R) 0 c, (img c).Got (Wit c) (trOf (img c).s (W.log G []) R a)) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) :=
  (Pr_mono fun _ x k => x fun c R u v w => have ⟨a, q, y⟩ := k c R u v w; ⟨a, q, y.1 _ y.2.1 y.2.2.1 (opd y.2.2.1 y.2.2.2)⟩).trans
    (log_rom (by positivity) Adm (fun c => (img c).s) (fun c t col => verdict (alg (img c).s (img c).b t col)) _ (fun c h => have k := H c h; have a := Img.adm k.1
      ⟨k.2.1, a.2.2.2.2, a.2.2.2.1, (Img.safe k.1 k.2.2.2).le (by gcongr; exacts [one_le_two, k.2.2.1])⟩) W d)
/-- on records: A names cid and record; Q counts A's calls and the checker's -/
theorem rec_step (A : OP (D4 × Option Rec)) : let W := A.bind fun o => chkR (img o.1).s o.1 (img o.1).b o.2
    W.Dep Q → Pr (fun G => let c := (A.run G).1; Adm c ∧ W.run G = 0 ∧ ¬ ∃ R ∈ (A.run G).2, ∃ a ∈ chP G lane (msgs (img c).s R) 0 c,
      (img c).Got (Wit c) (trOf (img c).s (W.log G []) R a)) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) := by
  intro W d
  refine (Pr_mono fun G ⟨a, r, n⟩ k => n ?_).trans (log_step H W d)
  have i := in_bind (log_in (G := G) W [] nofun).2
  rw [run_bind] at r
  rcases h : (A.run G).2 with _ | R <;> rw [h] at i r; · cases r
  exact ⟨R, rfl, k _ R a i r⟩
/-- **The step, on wires**: Dec's calls are counted; the statement is the wire's first 32 bytes -/
theorem fc_step (A : OP (D4 × ByteArray)) : let W := A.bind fun o => chkW (img o.1).s o.1 (img o.1).b o.2
    W.Dep Q → Pr (fun G => let c := (A.run G).1; let w := (A.run G).2; Adm c ∧ W.run G = 0 ∧ ¬ ∃ R ∈ (decW (img c).s c (img c).b w).run G,
      ∃ a ∈ chP G lane (msgs (img c).s R) 0 c, let τ := trOf (img c).s (W.log G []) R a
        d4 τ.1.M[0]! 0 = .rd w 0 ∧ (img c).Got (Wit c) τ) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) := by
  have := rec_step (Q := Q) H (A.bind fun o => (decW (img o.1).s o.1 (img o.1).b o.2).bind fun R => .ret (o.1, R.filter fun R => d4 (pad R.M[0]! 4) 0 = .rd o.2 0))
  intro W d
  have e : ∀ G, OP.run G (A.bind fun o => (decW (img o.1).s o.1 (img o.1).b o.2).bind fun R => .ret (o.1, R.filter fun R => d4 (pad R.M[0]! 4) 0 = .rd o.2 0)) = (_, _) :=
    fun G => (run_bind _).trans (run_bind _)
  rw [bind_assoc, show OP.bind _ A = W from congrArg (A.bind ·) (funext fun o => bind_assoc _ _ _)] at this
  refine (Pr_mono fun G x => ?_).trans (this d)
  rw [e]; refine ⟨x.1, x.2.1, fun ⟨R, p, a, q, y⟩ => ?_⟩
  obtain ⟨p1, p2⟩ := Option.mem_filter_iff.1 p
  refine x.2.2 ⟨R, p1, a, q, Eq.trans ?_ (of_decide_eq_true p2), y⟩
  rw [show (trOf _ _ R a).1.M[0]! = pad R.M[0]! (4 + 4 * (img (A.run G).1).s.mt) by simp [trOf, msgs, Sh.rounds]]
  simp (disch := omega) [d4, pad]
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.fc_step
