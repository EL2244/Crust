import FlatLedger.CombinedTheorem
import FlatLedger.HonestRuns
import FlatLedger.ProofSimulation
import Extraction.Example
/-! Honest wallets in the safety game: the pruned validator accepts every valid chain, honest compiled proofs pass Check,
and a run of honest provers meets the hypotheses of the bound when no two of its calls collide. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace FlatLedger.Honest
open Par
section trail
variable {W : Type} {P : Par W}
/-- The first n blocks of a chain, as moves. -/
def opsOf (ch : List P.Mined) (n : ℕ) : List (Op P) :=
  (List.range n).map fun t => .apply ((ch.filter (·.t = t)).map (·.f)) fun _ => true
theorem pre_succ {ch : List P.Mined} (s : ch.Pairwise (·.t ≤ ·.t)) (n) :
    pre ch (n + 1) = pre ch n ++ block n ((ch.filter (·.t = n)).map (·.f)) := by
  have e : block n ((ch.filter (·.t = n)).map (·.f)) = ch.filter (·.t = n) := by
    rw [block, List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    obtain rfl : x.t = n := by simpa using (List.mem_filter.mp hx).2
    rfl
  rw [e]; clear e
  induction ch with
  | nil => rfl
  | cons x ch ih =>
    obtain ⟨a, b⟩ := List.pairwise_cons.mp s
    have ih := ih b
    simp only [pre] at ih ⊢
    rcases lt_trichotomy x.t n with c | c | c
    · simp [List.filter_cons, c, c.ne, c.le, Nat.lt_succ_iff, ← ih]
    · have : ch.filter (·.t < n) = [] := List.filter_eq_nil_iff.mpr fun y hy => by have := a y hy; simp; omega
      rw [this] at ih
      rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega),
        List.filter_cons_of_pos (by simpa using c), this, ih]; rfl
    · simp [List.filter_cons, c.ne', c.not_gt, Nat.lt_succ_iff, c.not_ge, ← ih]
/-- The pruned validator accepts every chain that the unpruned rules accept. -/
theorem trail_valid {len ch} (V : Valid (P := P) len ch) (δ) :
    (trail δ (opsOf ch len)).1.len = len ∧ (trail δ (opsOf ch len)).2.map (·.1) = ch := by
  have : ∀ n, Inv δ (trail δ (opsOf ch n)) ∧ (trail δ (opsOf ch n)).1.len = n ∧ (trail δ (opsOf ch n)).2.map (·.1) = pre ch n := by
    intro n
    induction n with
    | zero => exact ⟨⟨rep0 δ, by simp [trail, opsOf]⟩, rfl, by simp [trail, opsOf, pre]⟩
    | succ n ih =>
      obtain ⟨I, a, b⟩ := ih
      have e : trail δ (opsOf ch (n + 1)) = trailStep δ (trail δ (opsOf ch n))
          (.apply ((ch.filter (·.t = n)).map (·.f)) fun _ => true) := by
        rw [trail, opsOf, List.range_succ, List.map_append, List.foldl_append]; rfl
      rw [e]
      refine ⟨I.step _, ?_⟩
      generalize trail δ (opsOf ch n) = u at *
      have R := I.1.apply ((ch.filter (·.t = n)).map (·.f))
      rw [a, b, ← pre_succ V.sorted] at R
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (R.2 (V.pre _))
      obtain ⟨-, e1, e2, -⟩ := R.1 r hr
      simp only [trailStep, hr, if_true]
      exact ⟨e2, by rw [List.map_append, List.map_fst_zip (by simp [e1, block]), a, b, pre_succ V.sorted]⟩
  exact ⟨(this len).2.1, (this len).2.2.trans (List.filter_eq_self.mpr fun x hx => decide_eq_true (V.below x hx))⟩
end trail

variable {W : Type} [AddCommGroup W] [Module Gate.F W] {P : Par W} [AddCommGroup P.K] [Module Gate.F P.K]
  {FB FK FF : Type} [Field FB] [Field FK] [Field FF] [Algebra PaymentProof.F2 FB] [Algebra PaymentProof.F2 FK] [Algebra FB FF]
  [Fintype FK] [Fintype FF] (D : Build P FB FK FF)
/-- An honest wallet: rows that meet its type's constraints, a table that the honest prover of the IOP may draw for them,
salts, nonces, and bytes that parse as its messages and columns. -/
structure Wallet where
  ty : D.Ty
  x : D.Stmt
  y : D.Port
  hid : (D.iop ty).Hid
  wt : (D.iop ty).Wit
  rel : (D.iop ty).Rel (x, y) wt
  ω : (D.iop ty).Orc
  hon : hid.Hon wt ω
  salt : ℕ → D.Salt
  non : ℕ → D.Nonce
  msg : List D.Chal → D.Msg
  pm_msg : ∀ l, D.pm ty (msg l) = (D.iop ty).next (x, y) ω (l.map (D.pc ty))
  col : ℕ → D.Sym
  ps_col : ∀ j, D.ps ty (col j) = (D.iop ty).colAt ω j
variable {D}
noncomputable def Wallet.prover (w : Wallet D) : Prover D.comp :=
  ⟨w.ty, w.x, w.y, fun j => (w.salt j, w.col j), w.msg, w.non⟩
/-- An honest wallet's compiled proof passes Check, whatever its nonces and the oracle's answers. -/
theorem Wallet.check (w : Wallet D) (ν a) : (w.prover.proof ν a).Check := by
  refine w.prover.check ν a (show (D.iop w.ty).t * (D.iop w.ty).n ≤ 2 ^ (9 + 7) by rw [(D.sized _).t, (D.sized _).n]; norm_num) ?_
  have k : ∀ e5 e4 e3 e2 e1 e0 : D.Chal, ((D.iop w.ty).iop (D.sized _).half).V (w.x, w.y)
      [(D.pc _ e4, D.pm _ (w.msg [e4, e3, e2, e1, e0])), (D.pc _ e3, D.pm _ (w.msg [e3, e2, e1, e0])),
        (D.pc _ e2, D.pm _ (w.msg [e2, e1, e0])), (D.pc _ e1, D.pm _ (w.msg [e1, e0])), (D.pc _ e0, D.pm _ (w.msg [e0]))]
      (D.pc _ e5) fun j => D.ps _ (w.col j) := ?_
  · exact k _ _ _ _ _ _
  intro e5 e4 e3 e2 e1 e0
  simp only [w.pm_msg, w.ps_col, List.map_cons, List.map_nil]
  refine (PaymentProof.Par.V_iff _ _ _ _ _ _ _ _ _).mpr ?_
  convert w.hid.complete w.rel w.hon _ using 1
  refine PaymentProof.Par.View.ext rfl (funext fun i => ?_) rfl rfl rfl rfl
  fin_cases i <;> rfl

/-- A chain made by K honest wallets, with N nonces a round. -/
structure Run (D : Build P FB FK FF) where
  (K N δ : ℕ)
  w : ℕ → Wallet D
  a0 : D.sys.Ans
  V : View P
  J : Job P
  it : ℕ → P.Mined × P.Ports
  items : V.items = (List.range K).map it
  clean : V.Clean
  rng : V.Rng D.G
  stm : ∀ j < K, D.stm (w j).x = stmt V.ch (it j).1.f ∧ D.port (w j).y = (it j).2 ∧ D.type (it j).1.f = some (w j).ty
  apart : ∀ j < K, (w j).prover.Apart N
namespace Run
variable (R : Run D)
theorem x_inj {j j'} (h : j < R.K) (h' : j' < R.K) (e : (R.w j).x = (R.w j').x) : j = j' := by
  have := R.clean.valid.forms
  rw [View.ch, R.items, List.map_map, List.pairwise_map] at this
  have f : (R.it j).1.f = (R.it j').1.f := congrArg (·.f) ((R.stm j h).1.symm.trans (e ▸ (R.stm j' h').1))
  by_contra c
  have k := List.pairwise_iff_getElem.mp this
  rcases Nat.lt_or_gt_of_ne c with c | c
  · exact k j j' (by simpa) (by simpa) c (by simpa using f)
  · exact k j' j (by simpa) (by simpa) c (by simpa using f.symm)
noncomputable def prf (s : ℕ → ℕ × D.sys.Ans) (j : ℕ) : D.sys.Proof :=
  (R.w j).prover.proof (fun i => (s (6 * j + i)).1) fun i => (s (6 * j + i)).2
/-- Step n is round n mod 6 of wallet n / 6. -/
noncomputable def q (n : ℕ) (s : ℕ → ℕ × D.sys.Ans) (ν : ℕ) : D.sys.Query := (R.prf (Function.update s n (ν, R.a0)) (n / 6)).q (n % 6)
noncomputable def tree : Tree D.sys.Query D.sys.Ans := rounds R.q R.N (6 * R.K) 0 fun _ => (0, R.a0)
noncomputable def fin (H : R.tree.Run) : Option (ℕ → ℕ × D.sys.Ans) := Honest.fin R.q R.N _ _ _ H
theorem spec (H : R.tree.Run) : (asked _ H).length ≤ 6 * R.K * R.N ∧ (asked _ H).Nodup ∧ ∀ s, R.fin H = some s → ∀ j < R.K,
    (∀ i ≤ 5, (s (6 * j + i)).1 < R.N) ∧ (R.prf s j).trace ⊆ R.tree.qlog H := by
  have up : ∀ n (s s' : ℕ → ℕ × D.sys.Ans) ν, (∀ j < n, s j = s' j) → (s' n).1 = ν → R.q n s ν = (R.prf s' (n / 6)).q (n % 6) :=
    fun n s s' ν h e => Prover.q_congr _ _ (fun j hj => by
      by_cases c : 6 * (n / 6) + j = n
      · rw [c, Function.update_self, e]
      · rw [Function.update_of_ne c, h _ (by omega)]) fun j hj => by rw [Function.update_of_ne (by omega), h _ (by omega)]
  obtain ⟨a, b, -, c⟩ := rounds_spec R.q R.N (fun u => 6 * (if h : ∃ j < R.K, (R.w j).x = u.x then h.choose else 0) + u.i) (6 * R.K)
    (fun n hn s ν => by
      have h : ∃ j < R.K, (R.w j).x = (R.q n s ν).x := ⟨n / 6, by omega, by rw [q, Sys.Proof.q_x]; rfl⟩
      have := R.x_inj h.choose_spec.1 (by omega : n / 6 < R.K) (h.choose_spec.2.trans (by rw [q, Sys.Proof.q_x]; rfl))
      simp only [dif_pos h, this]
      rw [q, Sys.Proof.q_i]; omega)
    (fun n hn s ν hν ν' hν' e => by
      have d := Sys.Proof.d_eq (Sys.Proof.of_q e).2.2
      have z : 6 * (n / 6) + n % 6 = n := Nat.div_add_mod n 6
      have o : ∀ j < n % 6, Function.update s n (ν', R.a0) (6 * (n / 6) + j) = Function.update s n (ν, R.a0) (6 * (n / 6) + j) :=
        fun j hj => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have := R.apart (n / 6) (by omega) (n % 6) (fun i => (Function.update s n (ν, R.a0) (6 * (n / 6) + i)).1)
        (fun i => (Function.update s n (ν', R.a0) (6 * (n / 6) + i)).1) (fun i => (Function.update s n (ν, R.a0) (6 * (n / 6) + i)).2)
        (fun j hj => congrArg Prod.fst (o j hj).symm) (by simpa only [z, Function.update_self]) (by simpa only [z, Function.update_self])
        (d.trans (congrArg (D.sys.D (R.w (n / 6)).ty (n % 6))
          ((R.w (n / 6)).prover.tau_congr _ (fun _ _ => rfl) fun j hj => congrArg (·.2.2) (o j hj))))
      simpa only [z, Function.update_self] using this)
    (fun n s s' h => funext fun ν => up n s _ ν (fun j hj => (h j hj).trans (Function.update_of_ne hj.ne _ _).symm)
      (by rw [Function.update_self])) (6 * R.K) 0 _ (by omega) H
  refine ⟨a, b, fun s e j hj => ⟨fun i hi => ((c s e).2 _ (by omega) (by omega)).1, fun u hu => ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  have hi : i < 6 := List.mem_range.mp hi
  have := ((c s e).2 (6 * j + i) (by omega) (by omega)).2
  rwa [up _ s s _ (fun _ _ => rfl) rfl, show (6 * j + i) / 6 = j by omega, show (6 * j + i) % 6 = i by omega] at this
/-- The main line: a run is accepted when every round finds its nonce; the adversary names and claims the view's openings. -/
noncomputable def line : D.Line R.tree where
  fresh H := (R.spec H).2.1.sublist (asked_spec _ H).2
  Acc H := R.fin H ≠ none
  Reader _ := True
  Clash _ := False
  view _ := R.V
  claims _ := R.V.named
  claims_named _ := List.Subset.refl _
  Rev _ _ := False
  job _ := R.J
  proofs H := (R.fin H).elim [] fun s => (List.range R.K).map (R.prf s)
  δ := R.δ
  ops _ := opsOf R.V.ch R.V.len
  pruned _ _ := ⟨(trail_valid R.clean.valid _).1.symm, (trail_valid R.clean.valid _).2.symm⟩
  tr _ _ := R.clean.tr
  approved _ := R.clean.approved
  ranged _ _ := R.rng
  read H a _ := by
    obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.mp a
    rw [e, R.items, Option.elim_some, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j hj
    have m : R.it j ∈ R.V.items := R.items ▸ List.mem_map_of_mem hj
    have hj := List.mem_range.mp hj
    obtain ⟨s1, s2, s3⟩ := R.stm j hj
    refine ⟨⟨?_, s2, ((R.spec H).2.2 s e j hj).2, rfl, (R.w j).check _ _, R.clean.tie _ m⟩, s3⟩
    have t := (trail_valid R.clean.valid R.δ).2
    have mc : (R.it j).1 ∈ R.V.ch := List.mem_map_of_mem m
    obtain ⟨z, hz, ez⟩ := List.mem_map.mp (t.symm ▸ mc)
    have := (trail_ok R.δ _).2 z hz
    rw [t, ez] at this
    exact (show ((R.it j).1, D.stm (R.w j).x) = z from Prod.ext ez.symm (s1.trans this.symm)) ▸ hz
theorem out {H π} (h : π ∈ R.line.play.game.line.Out H) : ∃ s, R.fin H = some s ∧ ∃ j < R.K, π = R.prf s j := by
  change π ∈ ite _ (List.toFinset ((R.fin H).elim [] _)) ∅ at h
  split_ifs at h
  · cases e : R.fin H with
    | none => rw [e] at h; simp at h
    | some s =>
      rw [e] at h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨s, rfl, j, List.mem_range.mp hj, rfl⟩
  · simp at h
/-- Replays from one query share all that its digests hash, and the table. -/
theorem same {s H H' π π'} (h : R.line.play.game.line.At s H π) (h' : R.line.play.game.line.At s H' π') :
    π.τ (R.tree.qry s).i = π'.τ (R.tree.qry s).i ∧ π.opn = π'.opn := by
  obtain ⟨-, ex, -, eρ, -⟩ := MainLine.candidates _ h h'
  obtain ⟨u, eu, j, hj, rfl⟩ := R.out h.2.1
  obtain ⟨u', eu', j', hj', rfl⟩ := R.out h'.2.1
  obtain rfl := R.x_inj hj hj' ex
  have hi : (R.tree.qry s).i ≤ 5 := h.2.2.1
  refine ⟨?_, rfl⟩
  rw [prf, prf, Prover.tau_eq, Prover.tau_eq]
  exact Prover.tau_of_ds _ (R.apart j hj) _ (fun i _ => ((R.spec H).2.2 u eu j hj).1 i (by omega))
    (fun i _ => ((R.spec H').2.2 u' eu' j hj).1 i (by omega)) (fun i hi => eρ i hi)
    (Sys.Proof.of_q (h.2.2.2.trans h'.2.2.2.symm)).2.2
theorem no_fail {H tp π i U} (hπ : π ∈ R.line.play.game.line.Out H) (hi : i ≤ π.last) :
    R.line.play.game.line.Fil i H tp π ≠ .fail U := fun h => by
  obtain ⟨s, hs, -⟩ := R.line.play.game.line.node_spec hπ i hi
  obtain ⟨hat, e⟩ := R.line.play.game.line.at_of_node hπ hi hs
  have all : ∀ u ∈ insert (π.val i) U, u.1 = π.τ i ∧ u.2 = none := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨rfl, R.line.play.game.line.label H π hπ⟩
    · simp only [MainLine.Fil, hs, Option.elim_some] at h
      obtain ⟨a, -, ha⟩ := (fail_spec _ _ _ _ _ h).2 u hu
      obtain ⟨π', b, rfl⟩ := R.line.play.game.line.val_eq.mp ha
      exact ⟨e ▸ (R.same b hat).1, R.line.play.game.line.label a π' b.2.1⟩
  rcases R.line.play.game.line.fail_solves hπ hi h with ⟨h1, -⟩ | ⟨u, hu, _, _, _, _, x, _⟩
  · obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp h1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact ne ((all u hu).1.trans (all v hv).1.symm)
  · cases (all u hu).2.symm.trans x
/-- The extractor finds no collision in a proof's tree, and what it returns is read from rows. -/
theorem ext {H tp π} (hπ : π ∈ R.line.play.game.line.Out H) : R.line.play.game.line.Ext H tp π = .nothing ∨
    ∃ wt, R.line.play.game.line.Ext H tp π = .wit (D.read π.id wt) := by
  obtain ⟨s, hs, -⟩ := R.line.play.game.line.node_spec hπ 0 (Nat.zero_le _)
  obtain ⟨hat, -⟩ := R.line.play.game.line.at_of_node hπ (Nat.zero_le _) hs
  simp only [MainLine.Ext, hs, Option.elim_some, MainLine.finish]
  split_ifs
  · rw [MainLine.close, dif_neg]
    · exact .inr ⟨_, rfl⟩
    · rintro ⟨z, -, a, b⟩
      obtain ⟨H', π', c, -, -, e⟩ := R.line.play.game.line.table_src _ _ _ _ a
      exact b (by rw [← e, (R.same c hat).2])
  · exact .inl rfl
/-- The hypotheses of the bound hold if no two calls collide, clear or read from any table at all. Only a read of small range
can meet this. -/
theorem holds {Q : ℕ} {T : ℝ} (hQ : 6 * R.K * R.N ≤ Q) (QT : Q ≤ T) (T4 : 4 ≤ T) (T113 : T ≤ 2 ^ 113)
    (ty : Fintype.card D.Ty ≤ 2 ^ 10) (n0 : R.J.r.n = 0) (s1 : ¬ R.V.ShortCol) (nc0 : NC P (R.V.all []))
    (nc : ∀ wt : ∀ j, (D.iop (R.w j).ty).Wit, NC P (R.V.all ((List.range R.K).map fun j => (D.read _ (wt j)).wit))) :
    R.line.At Q T where
  QT := QT
  T4 := T4
  T113 := T113
  types := ty
  queries H := (asked_spec _ H).1.trans_le ((R.spec H).1.trans hQ)
  reader := ((Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le).trans (by positivity)
  clash := (Law.P_false _).le.trans (by positivity)
  digest ty i hi := (TapeTheorems.Toy.never _ fun H tp ⟨π, hπ, _, U, hU, _⟩ => R.no_fail hπ hi hU).trans (by positivity)
  wide := (TapeTheorems.Toy.never _ fun H tp h => by
    unfold MainLine.ExtBrk at h
    rw [dif_neg (by rintro ⟨_, -, π, hπ, e⟩; rcases R.ext (tp := tp) hπ with c | ⟨_, c⟩ <;> cases c.symm.trans e)] at h
    refine R.line.play.brk_none (fun al => ?_) h
    have jw : R.J.wide R.V = [] := by simp [Job.wide, dwide, n0]
    change NC P (R.V.all (List.filterMap _ ((R.fin H).elim [] _)) ++ R.J.wide R.V)
    change ∀ π ∈ (R.fin H).elim [] _, _ at al
    rw [jw, List.append_nil]
    cases e : R.fin H with
    | none => exact nc0
    | some s =>
      rw [e] at al
      have : ∀ j, ∃ wt, j < R.K → R.line.play.game.line.wits H tp (R.prf s j) = some (D.read (R.w j).ty wt) := fun j => by
        by_cases hj : j < R.K
        · have a := al _ (List.mem_map_of_mem (List.mem_range.mpr hj))
          unfold MainLine.wits at a ⊢
          split_ifs at a ⊢ with c
          · rcases R.ext (tp := tp) c with x | ⟨wt, x⟩ <;> rw [x] at a ⊢
            · cases a
            · exact ⟨wt, fun _ => rfl⟩
          · cases a
        · exact ⟨(R.w j).wt, fun c => absurd c hj⟩
      choose wt hwt using this
      convert nc wt using 2
      rw [Option.elim_some, List.filterMap_map, ← List.filterMap_eq_map]
      exact List.filterMap_congr fun j hj => by simp only [Function.comp, hwt j (List.mem_range.mp hj)]; rfl).trans (by positivity)
  short := ((Law.P_mono _ fun H h => R.line.play.not_found P.bits (by
    have jw : R.J.short R.V = [] := by simp [Job.short, dshort, dwide, n0]
    change NoColl _ (R.V.short ++ R.J.short R.V)
    rw [jw, List.append_nil]; exact not_not.mp s1) h).trans (Law.P_false _).le).trans (by positivity)
/-- A run is refused only if some round fails at all N nonces. -/
theorem accepted : 1 - 6 * R.K * (1 - 1 / 2 ^ 20 : ℝ) ^ R.N ≤ R.line.play.game.line.law.P R.line.Acc := by
  have := rounds_prob R.q R.N D.sys.oracle (g := 1 / 2 ^ 20) (by norm_num) (fun n s ν => by
    change _ ≤ (1 / 2 : ℝ) ^ (if _ = 0 then 19 else if _ = 5 then 20 else 18)
    split_ifs <;> norm_num) (6 * R.K) 0 fun _ => (0, R.a0)
  refine le_trans ?_ (Law.P_not _ fun H => R.fin H = none).ge
  push_cast at this
  exact sub_le_sub_left this 1
end Run
end FlatLedger.Honest
