import CommitFirst.ClosedShapeStep
import CommitFirst.ClosedTreeCompleteness
import CommitFirst.LayoutIndependentNaming
import CommitFirst.RecordCompletenessFromRelation
import CommitFirst.RelationTestCorrectness
/-! The fields, bases and points that the interactive theorems take (Env, Env1) exist at the four shapes, and with three trees they meet the premises on both levels (OK1, OKLabels).
A toy layout meets the relation RelF with the tests that completeness takes, and a toy circuit has a witness (Seal). -/
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
attribute [local irreducible] lvOk in
theorem shapes_fit : ∀ s ∈ [fFast, fMid, fShort], s.fit = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  · rw [Sh.fit, show lvOk fFast.m fFast.J = true from lv14, show lvOk fFast.m2 fFast.J2 = true from lv4.1]; decide +kernel
  · rw [Sh.fit, show lvOk fMid.m fMid.J = true from lv14, show lvOk fMid.m2 fMid.J2 = true from lv4.1]; decide +kernel
  · rw [Sh.fit, show lvOk fShort.m fShort.J = true from lv13, show lvOk fShort.m2 fShort.J2 = true from lv4.1]; decide +kernel
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold in
/-- At each three-tree shape, the verifier's own environment (IsV) meets the premises of Theorem 3 other than the one on the front,
for every front, with errors within the shape's bounds on the rounds. -/
theorem env_shapes : haveI : Fact (cOk = true) := ⟨cOk_true⟩
    ∀ s ∈ [fFast, fMid, fShort], ∃ V : Env E F (Fin 128) s, IsV s V ∧ Gen E V.L1.et (Module.finrank E F) ∧ ∀ (X S0 : Type) (front : X → SampledLists.Pt S0) ck val W,
      ∃ t εp εg La kl La2 k2, (V.t3 front ck val W).OK1 3 t εp εg La kl ∧ (V.t3 front ck val W).OKLabels s.eps 2 2 La2 k2 ∧
        Fintype.card F * εp + (Fintype.card F * La) ^ 2 / 2 * kl ≤ s.eps.e0 ∧
        (Module.finrank E F + V.L1.dz (4 * s.mu * s.J) 3) / Fintype.card F + εg ≤ s.eps.ez := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  intro s m
  have c : s.Cert := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [fFast_cert, fMid_cert, fShort_cert]
  refine ⟨envV (shapes_fit s m), isV _, by rw [(envV (shapes_fit s m)).hK]; exact SampledLists.BuiltInstances.A_gen (envV (shapes_fit s m)).hF (envV (shapes_fit s m)).hK (envV (shapes_fit s m)).h1.1,
    fun X S0 front ck val W => ?_⟩
  exact (envV (shapes_fit s m)).oks c (front := front) (ck := ck) (val := val) (W := W)
theorem env_oneTree : haveI : Fact (cOk = true) := ⟨cOk_true⟩; Nonempty (Env1 E F oOneTree) :=
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  ⟨env1 oOneTree lv17 (by decide +kernel)⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.env_shapes
#print axioms CommitFirst.ByteVerifier.env_oneTree
namespace CommitFirst.Small
open TowerField RowChecker CompiledCircuits LayoutChecks
set_option maxRecDepth 100000
deriving instance DecidableEq for GR, Dp, DB
/-- the file with words f 0, .., f (n - 1) -/
def ofW (n : ℕ) (f : ℕ → ℕ) : ByteArray := ⟨Array.ofFn (n := 8 * n) fun i => .ofNat (f (i / 8) / 256 ^ (i.1 % 8))⟩
theorem size_ofW (n f) : (ofW n f).size = 8 * n := Array.size_ofFn
theorem wd_ofW (n f) : wd (ofW n f) = fun i => if i < n then f i % 2 ^ 64 else 0 := funext fun i => by
  rw [wd, size_ofW, Nat.mul_div_cancel_left _ (by decide)]; split
  · have h : ∀ k < 8, ((ofW n f).get! (8 * i + k)).toNat = f i / 256 ^ k % 256 := fun k l => by
      show ((ofW n f).data[8 * i + k]!).toNat = _
      unfold ofW
      rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
      simp [show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    simp only [le, Nat.add_assoc, Nat.reduceAdd, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
    omega
  · rfl
attribute [irreducible] ofW
/-- glue rows (kind, slot, cells) of instance 0 -/
def rs : List (ℕ × ℕ × List (ℕ × ℕ)) := [(3, 0, [(0, 4)]), (3, 1, [(1, 4)]), (3, 2, [(2, 4)]), (3, 3, [(3, 4)]),
  (0, 32, [(1, 4)]), (1, 32, [(2, 4)]), (2, 32, [(3, 4)]), (2, 39, [(3585, 0), (4, 4)])]
/-- header, one reference, one bit, the carry order, the rows, one gate -/
def fw (r i : ℕ) : ℕ := if 10497 < i then 0 else if i < 20 then [1, 11, r, 0, 8, 1, 0, 0, 0, 1, 0, 0, 4 * 2 ^ 40, 0, 0, 0, 3671040, 1028, 0, 0].getD i 0
  else if i < 23 then i - 20 else if i < 10452 then 2 ^ 64 - 1 else if i = 10497 then 10497 + 10498 * 2 ^ 21 + 10499 * 2 ^ 42
  else (rs.flatMap fun q => (q.1 + 256 * q.2.1 + q.2.2.length * 2 ^ 44) :: q.2.2.flatMap fun e => [65536 * e.1 + 2 * e.2, 1, 0, 0]).getD (i - 10452) 0
/-- a toy layout with r rows and 2^11 instances: in instance 0, bit 2 of x0 is the product of bits 0 and 1, x3 = x1 x2, and one cell is bit 0 of x1 -/
def lay (r : ℕ) : ByteArray := ofW 35073 (fw r)
def B (r : ℕ) : DB := ⟨⟨1, 11, r, 0, 20, [4 * 2 ^ 40], [], rs.map fun q => ⟨q.1, q.2.1, false, 0, q.2.2.map fun e => (e.1, e.2, 0, [1, 0, 0])⟩, #[10496]⟩,
  [], [[0, 0, 0, 3671040, 1028, 0]], [], #[], 19, false⟩
/-- rows and columns of cells: fast and middle, short, one tree -/
def dims : List (ℕ × ℕ) := [(103, 3584), (110, 3328), (328, 1088)]
theorem parse_lay : ∀ e ∈ dims, parseF (lay e.1) = B e.1 := by
  intro e m
  have a : rowsF (lay e.1) 8 10452 #[] = ((B e.1).d.rows.toArray, 10496) := by
    simp only [rowsF, rowAt, lay, wd_ofW, size_ofW]; revert e; decide +kernel
  have b : min (wd (lay e.1) 4) ((lay e.1).size / 8) = 8 ∧ 12 + wd (lay e.1) 5 + 6 * wd (lay e.1) 9 + 6 * wd (lay e.1) 10 + wd (lay e.1) 0 + 10432 + 2 * wd (lay e.1) 6 = 10452 := by
    clear a; simp only [lay, wd_ofW, size_ofW]; revert e; decide +kernel
  unfold parseF; dsimp only; rw [b.1, b.2, a]
  clear a b
  simp only [recs, lay, wd_ofW, size_ofW]; revert e; decide +kernel
theorem dg_lay (r k p) : dg (lay r) (B r).d 0 k p = if p = 0 ∧ k < 3 then 10497 + k else 0 := by
  have z : fw r 10496 = 0 := rfl
  have y : fw r 10497 = 10497 + 10498 * 2 ^ 21 + 10499 * 2 ^ 42 := rfl
  show f3 (wd _ (10496 + 1 + wd _ 10496 + 2 * p + k / 3)) _ = _
  simp only [lay, wd_ofW, z]
  by_cases h : p = 0 ∧ k < 3
  · rw [if_pos h]; obtain ⟨rfl, h⟩ := h; interval_cases k <;> simp [f3, y]
  · rw [if_neg h, fw, if_pos (show 10497 < _ by simp; omega)]; simp [f3]
theorem fw_pi (r i) : fw r (20 + i) = fw 0 (20 + i) := by unfold fw; rw [if_neg (show ¬ 20 + i < 20 by omega), if_neg (show ¬ 20 + i < 20 by omega)]
theorem gw_lay (r) : gwF (lay r) (B r).d = true := by
  have z : fw r 10496 = 0 := rfl
  have o : (B r).d.o = 20 ∧ (B r).d.DG[0]! = 10496 := ⟨rfl, rfl⟩
  simp only [gwF, dg_lay, o]
  simp only [lay, wd_ofW, z, fw_pi r, Nat.reduceLT, if_true, Nat.zero_mod, Nat.zero_min, List.range_zero, List.all_nil, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, trivial⟩, ?_⟩ <;> decide +kernel
theorem tests : ∀ e ∈ dims, exactF (lay e.1) = true ∧ wfF (B e.1) e.2 4 = true ∧ gwF (lay e.1) (B e.1).d = true := by
  intro e m
  simp only [exactF, parse_lay e m, gw_lay]
  simp only [lay, wd_ofW, size_ofW]; revert e; decide +kernel
theorem row_lay (r W p) : rowF (lay r) (B r).d W p = (decide (p = 0) && (((W 0).getLsbD 0 && (W 0).getLsbD 1) ^^ (W 0).getLsbD 2)) := by
  have z : nodeF (lay r) (B r).d W 0 = false := by rw [nodeF]; rfl
  have n : ∀ k < 3, nodeF (lay r) (B r).d W (10497 + k) = (W 0).getLsbD k := fun k l => by
    have f : ∀ k < 3, (List.range 10432).filter (fun i => decide (6400 + (if 20 + i < 35073 then fw 0 (20 + i) % 2 ^ 64 else 0) = 6400 + k)) = [k] := by decide +kernel
    rw [nodeF, if_neg (by omega), if_pos (by omega), bitF, ← xr_filter, show 10497 + k - 4097 = 6400 + k by omega]
    show (xr (List.map _ (List.filter (fun i => decide (6400 + wd _ (20 + i) = _)) _)) ^^ _) = _
    simp only [lay, wd_ofW, fw_pi r, f k l]
    interval_cases k <;> simp [xr, cw]
  simp only [rowF, frm, dg_lay]
  by_cases h : p = 0
  · simp [h, z, n 0, n 1, n 2]
  · simp [h, z]
def cel (c j : ℕ) : K := if j = 1024 * c ∨ j = 4100 ∨ j = 3671040 then 1#64 else if j = 4 then 7#64 else if j = 1028 then 3#64 else if j = 2052 then 5#64 else if j = 3076 then 15#64 else 0#64
def pub (i : ℕ) : K := [7#64, 3#64, 5#64, 15#64].getD i 0#64
theorem ext_lay (r c v) : extF (lay r) (B r) c v = fun j => if j < 2 ^ 30 then v j else 0#64 := funext fun j => by
  have o : ∀ f : ℕ → Bool, (∀ z, f z = false) → ∀ h, (BitVec.ofBoolListLE ((List.range 64).map f)).cast h = 0#64 := fun f e => by
    obtain rfl : f = fun _ => false := funext e
    exact fun _ => rfl
  exact congrArg _ (o _ (fun z => by rw [row_lay, decide_eq_false (by unfold OPF; split <;> omega), Bool.false_and]) _)
/-- The cells meet RelF at the dimensions of the four shapes. -/
theorem rel : ∀ e ∈ dims, RelF (lay e.1) (B e.1) e.2 (cel e.2) pub := fun e m => by
  refine ⟨if_pos (.inl rfl), by revert e; decide +kernel, fun I l p _ => ?_, fun I l => ?_, by revert e; decide +kernel⟩
  · rw [row_lay, (by decide +kernel : ∀ e ∈ dims, ∀ I < 2 ^ 11, let a := WF (B e.1) e.2 (cel e.2) I 0; ((a.getLsbD 0 && a.getLsbD 1) ^^ a.getLsbD 2) = false) e m I l, Bool.and_false]
  rw [ext_lay]
  by_cases h : I = 0
  · subst h; clear l
    delta instB oB
    simp only [lay, wd_ofW]; revert e; decide +kernel
  have g : G (B e.1).d = fun k s J => if J = 0 then G (B e.1).d k s 0 else [] := by
    funext k s J; split
    · next y => rw [y]
    · next y => simp [G, B, atF, y, rs]
  have z : ∀ (w : ℕ → K) (l : Lc), (∀ a ∈ l, w a.1 = 0#64) → lcv w l = T.zero := fun w l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro y; rw [lcv, y a (.head _), ih fun b m => y b (.tail _ m), fadd_zero]; exact fmul_zero _
  rw [g]
  simp only [instB, h, if_false, List.forall_mem_append, List.forall_mem_map, List.nil_append]
  refine ⟨fun j _ => by simp [List.range', dotv, lcv], fun s _ => Eq.trans (by split <;> simp [dotv, lcv]) (z _ _ fun a y => if_neg ?_).symm⟩
  have u : ¬ I < (B e.1).d.NB := show ¬ I < 1 by omega
  simp only [oB, u, if_false, Nat.zero_testBit, Bool.false_eq_true] at y
  split_ifs at y <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at y <;> casesm* _ ∨ _ <;> subst y <;> simp [OB] <;> omega
/-- RelF on this layout forces the gate on the first public word, so it refuses some statements. -/
theorem rel_gate {r c v x} (R : RelF (lay r) (B r) c v x) : (((x 0).getLsbD 0 && (x 0).getLsbD 1) ^^ (x 0).getLsbD 2) = false := by
  have a : WF (B r) c v 0 0 = x 0 := congrArg T.c0 (R.pub 0 (by omega))
  simpa only [row_lay, a, decide_true, Bool.true_and] using R.gates 0 (Nat.two_pow_pos _) 0 rfl
open ByteVerifier SampledLists SampledLists.Pt
def fast : Img := ⟨[14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4,1,1,0,0,3], lay 103⟩
attribute [local irreducible] parseF lay
theorem fast_ok : fast.s = fFast ∧ fast.Ok ∧ RelF fast.b (parseF fast.b) (cnOf fast.l) (cel 3584) pub := by
  have m : (103, 3584) ∈ dims := .head _
  have p : parseF (lay 103) = B 103 := parse_lay _ m
  have t := tests _ m
  refine ⟨by unfold Img.s shL fast; dsimp only; rw [p]; rfl, fFast_Ok _ (by rw [p]; exact ⟨rfl, rfl⟩) (p ▸ t.2.1) (p ▸ t.2.2), ?_⟩
  show RelF (lay 103) (parseF (lay 103)) 3584 _ _
  rw [p]; exact rel _ m
open UniformProbability in
/-- honest on this layout: the prover gives up with chance at most 2^-52, and its records are accepted for the statement 7, 3, 5, 15. -/
theorem fast_honest (cid) : haveI : Fact (cOk = true) := ⟨cOk_true⟩
    ∃ p : OP (Option Rec), (p.bind (chkR fast.s cid fast.b)).Dep (fFast.callsP 60) ∧ Pr (fun G => p.run G = none) ≤ 1 / 2 ^ 52 ∧
    ∀ G R, p.run G = some R → (chkR fast.s cid fast.b (some R)).run G = 0 ∧ ByteVerifier.d4 R.M[0]! 0 = ⟨7, 3, 5, 15⟩ := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  have h := hon_rows (fFast, 60, 52) (.tail _ (.head _))
  obtain ⟨p, a, b, c⟩ := honest_rel fast_ok.2.1 (k := 60) (fast_ok.1 ▸ h.1) fast_ok.2.2 cid
  exact ⟨p, fast_ok.1 ▸ a, b.trans (fast_ok.1 ▸ h.2.1), c⟩
/-- nonvoid on this layout -/
theorem fast_nonvoid (cid) : haveI : Fact (cOk = true) := ⟨cOk_true⟩
    ∃ (W : OP ℕ) (G : _) (r : Rec), W.Dep (fast.s.callsP 60) ∧ (chkR fast.s cid fast.b (some r)).run G = 0 ∧ ∃ a ∈ chP G fast.s.lane (msgs fast.s r) 0 cid,
      fast.Got (fun x v => RelF fast.b (parseF fast.b) (cnOf fast.l) v x) (trOf fast.s (W.log G []) r a) :=
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  have h := hon_rows (fFast, 60, 52) (.tail _ (.head _)); have o := fast_ok.2.1
  nonvoid o (fast_ok.1 ▸ h.1) pub _ (fun _ c => if_neg fun d => c.elim d.1.not_ge d.2.not_ge) (rel_norm o.2.1 (Img.adm o).1.2 fast_ok.2.2) cid (fast_ok.1 ▸ h.2.2.2)
theorem one_of [Fact (cOk = true)] {m : Img} (V : Env1 E TerminalVerifier.F m.s) (a : Ax TerminalVerifier.F (parseF m.b).d.NI m.s.CBn) (H : m.s.Cert1)
    (w : wfF (parseF m.b) (cnOf m.l) 4 = true) (g : gwF m.b (parseF m.b).d = true) {v x} (R : RelF m.b (parseF m.b) (cnOf m.l) v x) :
    Wins id ((V.t1 (fun x => (a.fr m.b (cnOf m.l) (lk0 (parseF m.b)) x).run) (·.ok) (·.v) (Ws a.nC)).tree m.s.epsOne fun y g ac _ => g → y = x ∧ ac) := by
  have R := rel_norm w (lk0_ok w) R
  obtain ⟨β, e⟩ := celOf_onto (RD := (parseF m.b).d.RD) (m := 2 ^ m.l[8]!) (n := m.l[0]!) (fun j => if j / 1024 < cnOf m.l ∧ j % 1024 < (parseF m.b).d.RD then v j else 0#64)
    fun _ c => if_neg fun d => c.elim (fun y => d.1.not_ge (Nat.mul_assoc .. ▸ y :)) d.2.not_ge
  refine fc1_complete V a H w g x (fun q => V.L1.B.e.equivFun.symm (β q)) ?_
  simp only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact e ▸ R
def single : Img := ⟨[17,12,6533,19,364,4869,15,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,1,0,0,3], lay 328⟩
/-- fc1_complete at the one-tree shape -/
theorem one_complete : haveI : Fact (cOk = true) := ⟨cOk_true⟩
    ∃ (V : Env1 E TerminalVerifier.F single.s) (a : Ax TerminalVerifier.F (parseF single.b).d.NI single.s.CBn),
      Wins id ((V.t1 (fun x => (a.fr single.b (cnOf single.l) (lk0 (parseF single.b)) x).run) (·.ok) (·.v) (Ws a.nC)).tree single.s.epsOne fun y g ac _ => g → y = pub ∧ ac) := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  have m : (328, 1088) ∈ dims := .tail _ (.tail _ (.head _))
  have p : parseF single.b = B 328 := parse_lay _ m
  have e : single.s = oOneTree := by unfold Img.s shL; rw [p]; rfl
  have V : Env1 E TerminalVerifier.F single.s := e ▸ env_oneTree.some
  exact ⟨V, ax _ _, one_of V _ (e ▸ oOneTree_cert) (by rw [p]; exact (tests _ m).2.1) (by rw [p]; exact (tests _ m).2.2) (v := cel 1088) (by rw [p]; exact rel _ m)⟩
/-- The interactive protocol on this layout is sound for RelF (fc_holds) and accepts the statement (fc_complete). -/
theorem fast_both : haveI : Fact (cOk = true) := ⟨cOk_true⟩
    ∃ (V : Env E TerminalVerifier.F (Fin 128) fast.s) (a : Ax TerminalVerifier.F (parseF fast.b).d.NI fast.s.CBn),
      Holds id (fc V a fast.lk fun x v => RelF fast.b (parseF fast.b) (cnOf fast.l) v x) ∧
      Wins id ((t3 V a fast.lk).tree fast.s.eps fun y g ac _ => g → y = pub ∧ ac) := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  obtain ⟨e, h, R⟩ := fast_ok
  have k := (Img.adm h).1
  exact ⟨envV k.1, ax _ _, fc_holds _ _ h.2.2.2 h.2.1 h.2.2.1 k.2 fun _ _ => id,
    fc_complete _ _ h.2.2.2 (show fast.s.Kmid < _ by rw [e]; decide +kernel) h.2.1 h.2.2.1 k.2 _ _
      (fun _ c => if_neg fun d => c.elim d.1.not_ge d.2.not_ge) (rel_norm h.2.1 k.2 R)⟩
section
open UniformProbability BuiltInstances
attribute [local irreducible] Pr Aset
theorem pr_one [Fact (cOk = true)] : Pr (fun x : TerminalVerifier.F => x ∉ Aset TerminalVerifier.F) ≤ 1 / 2 ^ 64 := by
  have a := Bal.bij (Equiv.funUnique (Fin 1) TerminalVerifier.F).symm.bijective fun x => ¬ ∀ j, x j ∈ Aset TerminalVerifier.F
  have b := pr_A 1
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, forall_const] at a
  exact a.trans (by simpa only [Nat.cast_one] using b)
theorem pr_pins [Fact (cOk = true)] (p) : Pr (fun ω : Fin p → TerminalVerifier.F × TerminalVerifier.F => ¬ ∀ j, (ω j).1 ∈ Aset TerminalVerifier.F) ≤ p / 2 ^ 64 :=
  (PinProtocolCounts.union Finset.univ (fun j (ω : Fin p → TerminalVerifier.F × TerminalVerifier.F) => (ω j).1 ∉ Aset TerminalVerifier.F) (fun _ => 1 / 2 ^ 64)
    (fun j _ => (Bal.one j fun y : TerminalVerifier.F × TerminalVerifier.F => y.1 ∉ Aset TerminalVerifier.F).trans (Pr_fst pr_one)) _
    fun _ x => (not_forall.1 x).imp fun _ y => ⟨Finset.mem_univ _, y⟩).trans (by simp [div_eq_mul_inv])
theorem ok1_of [Fact (cOk = true)] {m : Img} (h : m.Ok) : ∃ (V : Env E TerminalVerifier.F (Fin 128) m.s) (t : ℕ) (εp εg La kl : ℚ), (t3 V (ax _ _) m.lk).OK1 3 t εp εg La kl ∧
      Fintype.card TerminalVerifier.F * εp + (Fintype.card TerminalVerifier.F * La) ^ 2 / 2 * kl ≤ m.s.eps.e0 ∧
      Module.finrank E TerminalVerifier.F / Fintype.card TerminalVerifier.F + εg ≤ m.s.eps.ez ∧
      Pr (fun ω => ¬ (t3 V (ax _ _) m.lk).P1.ok ω) ≤ m.s.p / 2 ^ 64 ∧ Pr (fun ζ => ¬ (t3 V (ax _ _) m.lk).Zs ζ) ≤ 1 / 2 ^ 64 :=
  have ⟨t, εp, εg, La, kl, _, _, O, _, b, c⟩ := (envV (Img.adm h).1.1).oks h.2.2.2
    (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws (ax (parseF m.b).d.NI _).nC)
  have z : ∀ (a d n : ℕ) (e : ℚ), (a : ℚ) / n + e ≤ (a + d) / n + e := fun a d n e => by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  ⟨_, t, εp, εg, La, kl, O, b, (z _ _ _ _).trans c, pr_pins _, pr_one⟩
end
/-- The premise of fit_anchored holds for the protocol on this layout. The theorem's two bounds are at most 2^-132 and 2^-117, and pins and ζ are rarely refused. -/
theorem fast_ok1 : haveI : Fact (cOk = true) := ⟨cOk_true⟩
    ∃ (V : Env E TerminalVerifier.F (Fin 128) fast.s) (t : ℕ) (εp εg La kl : ℚ), (t3 V (ax _ _) fast.lk).OK1 3 t εp εg La kl ∧
      Fintype.card TerminalVerifier.F * εp + (Fintype.card TerminalVerifier.F * La) ^ 2 / 2 * kl ≤ 1 / 2 ^ 132 ∧
      Module.finrank E TerminalVerifier.F / Fintype.card TerminalVerifier.F + εg ≤ 1 / 2 ^ 117 ∧
      UniformProbability.Pr (fun ω => ¬ (t3 V (ax _ _) fast.lk).P1.ok ω) ≤ 1 / 2 ^ 53 ∧ UniformProbability.Pr (fun ζ => ¬ (t3 V (ax _ _) fast.lk).Zs ζ) ≤ 1 / 2 ^ 64 :=
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  have z : fast.s.eps.e0 = 1 / 2 ^ 132 ∧ fast.s.eps.ez = 1 / 2 ^ 117 ∧ (fast.s.p : ℚ) / 2 ^ 64 ≤ 1 / 2 ^ 53 := by rw [fast_ok.1]; decide +kernel
  have ⟨V, t, εp, εg, La, kl, O, a, b, c, d⟩ := ok1_of fast_ok.2.1
  ⟨V, t, εp, εg, La, kl, O, z.1 ▸ a, z.2.1 ▸ b, c.trans z.2.2, d⟩
/-- The hypotheses of named_all hold at the fast shape, and the layouts that it ranges over include this one. -/
theorem fast_named : fFast.Cert ∧ 2 * (fFast.mu * fFast.J) ≤ 2 ^ fFast.CBn ∧ ∃ p : Lay fFast, p.1.1 = lay 103 :=
  have t := tests _ (.head _ : (103, 3584) ∈ dims)
  ⟨fFast_cert, by decide +kernel, ⟨(lay 103, B 103, lk0 (B 103), pub), t.2.1, t.2.2, lk0_ok t.2.1⟩, rfl⟩
/-- At the three shapes, a layout of the shape's dimensions that passes fitF meets every hypothesis of fc_seal, with the cid that it hashes to. -/
theorem seal_premises {l : List ℕ} {rows : ℕ} (hl : (l, rows) ∈ pageShapes) (b c : ByteArray) (ht : Hint)
    (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = rows) (f : fitF (cnOf l) 4 b c 65 3 ht = true) (O) : haveI : Fact (cOk = true) := ⟨cOk_true⟩
    Nonempty (Env E TerminalVerifier.F (Fin 128) (shL l (parseF b))) ∧ Nonempty (Ax TerminalVerifier.F (parseF b).d.NI (shL l (parseF b)).CBn) ∧
      (shL l (parseF b)).Cert ∧ admitF O (cidF O (hdF l c) l[29]! c b) l b c 65 3 ht = true := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  have k := (fitF_ok (v := 0) (x := 0) f).1.2
  have ok : (⟨l, b⟩ : Img).Ok ∧ (l.length = 31 ∧ l[7]! = 65 ∧ l[30]! = 3 ∧ l[29]! < 16 ∧ (l.drop 10).take 5 = [1, 0, 0, 0, 4] ∧ l[25]! = 4) := by
    simp only [pageShapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨fFast_Ok b h k.2 k.1, by decide⟩, ⟨fMid_Ok b h k.2 k.1, by decide⟩, ⟨fShort_Ok b h k.2 k.1, by decide⟩]
  exact ⟨⟨envV (Img.adm ok.1).1.1⟩, ⟨ax _ _⟩, ok.1.2.2.2, by rw [admitF, f, decide_eq_true ok.2, decide_eq_true rfl]; rfl⟩
open Leaf
/-- a matrix with one row, the sum of the columns l -/
def one1 (l : List ℕ) : List ℕ := 1 :: l.length :: l.length :: l.flatMap fun j => [j, 1, 0, 0]
/-- a toy circuit of one block: x3 = x1 x2, and the adder reads the first word of the hash -/
def circ : ByteArray := ofW 160 fun i => ([65, 0, 1, 26, 0, 0, 1, 1] ++ List.replicate 64 0 ++ one1 [170] ++ one1 [171] ++ one1 [172] ++ one1 [188, 184]).getD i 0
def tab (h : Dg) (j : ℕ) : K :=
  [0, 0x100001b00000040, 1, 7, 3, 5, 15, 65, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, h.a, h.b, h.c, h.d, h.a].getD (j - 166) 0
theorem offs_circ : offs circ = ((List.range 33).map (8 + 2 * ·) ++ [79, 86, 93] ++ (List.range 29).map (104 + 2 * ·)).toArray := by
  delta offs; simp only [circ, wd_ofW]; decide +kernel
theorem glue_circ : glueC circ = ⟨[([(170, one)], [(171, one)], [(172, one)])], [[(188, one), (184, one)]], []⟩ := by
  delta glueC matC rowC
  simp only [offs_circ]
  simp only [circ, wd_ofW, size_ofW, Glue.mk.injEq]; decide +kernel
theorem framed_circ : framed circ = true := by
  simp only [framed, offs_circ]
  simp only [circ, wd_ofW, size_ofW]; decide +kernel
/-- The circuit has a witness whose block is switched on and is a BLAKE3 compression. -/
theorem circ_seal : framed circ = true ∧ (rowsG (glueC circ)).length = 2 ∧ wd circ 2 = 1 ∧
    Seal circ 65 3 ⟨7, 3, 5, 15⟩ (tab (cmp 0 64 27 ⟨0, 0, 0, 0⟩ [1, 7, 3, 5, 15, 65, 3, 0])) := by
  have u : wd circ 2 = 1 := by simp only [circ, wd_ofW]; rfl
  have g := glue_circ
  have on : (0x100001b00000040#64).getLsbD 56 = true := by decide
  generalize e : cmp .. = h
  refine ⟨framed_circ, by rw [g]; rfl, u,
    rfl, fun I l => ?_, ?_, rfl, rfl, rfl, rfl, fun I l => ?_, ?_⟩
  · obtain rfl : I = 0 := by omega
    refine ⟨fun _ => ⟨_, ⟨?_, rfl⟩, fun x => absurd (show (0x100001b00000040#64).getLsbD 63 = true from x) (by decide)⟩,
      fun u l x => absurd (show (0x100001b00000040#64).getLsbD (57 + u / 2) = true from x) (by clear x; revert u; decide), ?_, ?_, fun i _ => BitVec.getLsbD_zero, ?_⟩
    · show h = cmp 0 ((0x100001b00000040#64 &&& 0xff000000ff).toNat % 2 ^ 32) ((0x100001b00000040#64 &&& 0xff000000ff).toNat / 2 ^ 32) ⟨0, 0, 0, 0⟩ [1, 7, 3, 5, 15, 65, 3, 0]
      rw [← e, show (0x100001b00000040#64 &&& 0xff000000ff).toNat = 64 + 2 ^ 32 * 27 by decide, show (64 + 2 ^ 32 * 27) % 2 ^ 32 = 64 by decide, show (64 + 2 ^ 32 * 27) / 2 ^ 32 = 27 by decide]
    · show h.a ^^^ 0#64 ^^^ 0#64 = h.a + 0#64 + (BitVec.ofBool ((0#64).getLsbD 1)).setWidth 64; simp
    · show (0#64).getLsbD 0 = decide (h.a.toNat + (0#64).toNat + ((0#64).getLsbD 1).toNat ≥ 2 ^ 64); have := h.a.isLt; simp; omega
    · show 0#64 = h.a &&& 0#64; simp
  · rw [g]
    refine ⟨List.forall_mem_singleton.2 ?_, List.forall_mem_singleton.2 ?_, nofun⟩
    · show fmul (fadd (fmul one (kT 3#64)) T.zero) (fadd (fmul one (kT 5#64)) T.zero) = fadd (fmul one (kT 15#64)) T.zero; decide +kernel
    · show fadd (fmul one (kT h.a)) (fadd (fmul one (kT h.a)) T.zero) = _; rw [fadd_zero, fadd_self]
  · obtain rfl : I = 0 := by omega
    exact .inl on
  · rw [g, u]
    have : ∀ r ∈ rowsG ⟨[([(170, one)], [(171, one)], [(172, one)])], [[(188, one), (184, one)]], []⟩, ∀ y ∈ LayoutChecks.cols r, y / 256 = 0 ∧ 166 ≤ y % 256 := by decide +kernel
    exact fun r m y p => ⟨by rw [(this r m y p).1]; decide, (this r m y p).2, fun _ _ => by rw [(this r m y p).1]; exact on⟩
end CommitFirst.Small
#print axioms CommitFirst.Small.tests
#print axioms CommitFirst.Small.rel
#print axioms CommitFirst.Small.rel_gate
#print axioms CommitFirst.Small.fast_honest
#print axioms CommitFirst.Small.fast_nonvoid
#print axioms CommitFirst.Small.one_complete
#print axioms CommitFirst.Small.fast_both
#print axioms CommitFirst.Small.fast_ok1
#print axioms CommitFirst.Small.fast_named
#print axioms CommitFirst.Small.seal_premises
#print axioms CommitFirst.Small.circ_seal
