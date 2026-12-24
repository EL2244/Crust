import FlatLedger.RealWidthPremises
import FlatLedger.ReaderCheat
import FlatLedger.CodingRadius
import FlatLedger.Unmasked
import FlatLedger.PaymentProofClaims
import FlatLedger.StandardSigner
/-!
# The statements
Aliases of the main statements. The definitions they use: the ledger and its events, readiness and jobs (Ready, Beside, pick, Job), ranges (Fm, In, only, Rng), fronts, pruning, wiring, and the joint play (Play, brk, ShortCol, Premises); Sys, Game and the finders come from the compiled proof system.
-/
open TapeTheorems
namespace FlatLedger.MainResults
open Par
variable {W : Type} {P : Par W}

/-- Time: e ≤ era(t) ≤ e + p. -/
theorem window {l t : ℕ} (h0 : l ≤ t) (h : t < l + P.Λ) : P.era t = P.ix l ∨ (P.pb l = true ∧ P.era t = P.ix l + 1) :=
  era_window h0 h
/-- State: room makes files and trees fit. -/
theorem fits {len} {ch : List P.Mined} (V : Valid len ch) (f : ℕ) :
    (F ch f).length / 3 < 2 ^ P.dF ∧ (notes ch f).length ≤ 2 ^ P.dN :=
  ⟨F_length ch f ▸ lt_of_le_of_lt (Nat.div_le_div_right (era_room V.room f)) P.fitF,
    notes_length ch V.each f ▸ (era_room V.room f).trans P.fitN⟩

/-- The pruning lemma: what a form reads. -/
theorem pruned_reads {x : P.Mined} (h : x.Ok) (ch : List P.Mined) :
    (∀ g, P.ix x.f.l ≤ g → x.t + 1 < (g + 1) * P.E + P.γ + P.Λ) ∧ x.t < x.f.l + P.Λ ∧
    ∀ g < P.ix x.f.l, F (pre ch x.f.l) g = F ch g := ⟨fun _ => reads_below h, h.till, fun _ => F_complete ch⟩
/-- The pruning lemma: on any moves, with any tests of evidence on the derived statements, the pruned validator gives the
verdicts of the full one; its last state stands for a valid chain and holds names of a bounded span only. -/
theorem prune_agree (δ : ℕ) (ops : List (Op P)) :
    verdicts (St.step δ) P.st0 ops = verdicts (fullStep δ) (0, 0, []) ops ∧
    let s := ops.foldl (fun s o => (s.step δ o).1) P.st0
    Valid s.len (ops.foldl (fun u o => (fullStep δ u o).1) (0, 0, [])).2.2 ∧
    ∀ a ∈ s.held, a.1 < s.len ∧ s.hi + 1 < a.1 + P.E + P.γ + P.Λ + δ :=
  ⟨same_verdicts δ ops _ _ (rep0 δ), (rep_final δ ops _ _ (rep0 δ)).valid, (rep_final δ ops _ _ (rep0 δ)).window⟩

section steps
variable {len : ℕ} {es : List (En P)} {C C1 : List P.Cl} (X : Ctx len es C C1)
include X
theorem input_descends {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) :
    (∃ y ∈ es, y.x.t < e.x.f.l ∧ P.era y.x.t = e.β i ∧ ∃ j < y.n, y.out j = (e.w.op i).cm ∧ y.w.v' j = (e.w.ins i).v) ∧
    (∀ f, e.β i ≤ f → f < P.ix e.x.f.l → (e.w.op i).nf f ∉ F (chain es) f) ∧
    ∀ o : P.Opening, o.calls ⊆ C → (e.w.op i).cm = o.cm → e.w.op i = o := by
  obtain ⟨y, hy, a, b, j, hj, c⟩ := X.leaf he hi hr
  exact ⟨⟨y, hy, a, b, j, hj, c, X.value hy hj (X.opSub he hi) c⟩, fun _ => X.gap he hi hr,
    fun _ ho => opening_eq X.nc (X.opSub he hi) ho⟩
theorem message_fixes_plan {e} (he : e ∈ es) : (∀ s, Call.tx s ∈ C1 → P.tid e.x.f.sd = P.tid s → e.x.f.sd = s) ∧
    (∀ e' ∈ es, e.x.f.sd.a = e'.x.f.sd.a → e.plan.Same e'.plan) ∧
    ∀ q : P.Plan, q.calls ⊆ C → Call.nm q.B ∈ C1 → e.x.f.sd.a = P.name q.B → e.plan.Same q :=
  ⟨fun _ => X.same_m he, fun _ => X.same_a he, fun _ h1 h2 h3 => plan_same X.nc (X.planSub he) h1 (X.port_B he h2 h3)⟩
theorem no_repeat (k k' : Fin es.length) {i i'} (hi : i < es[k].n) (hi' : i' < es[k'].n) :
    (es[k].out i = es[k'].out i' → k = k' ∧ i = i') ∧
    (es[k].real i → es[k'].real i' → (es[k].w.op i).cm = (es[k'].w.op i').cm → k = k' ∧ i = i') :=
  ⟨X.leaves_differ hi hi', X.spent_once hi hi'⟩
theorem name_fixes_opening {e} (he : e ∈ es) {i} (hi : i < e.n) {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1) :
    (Shows e.x.f i o → e.real i ∧ e.w.op i = o) ∧ ∀ g < 2 ^ P.dE,
      (e.x.f.nf0 i = o.nf g → g = P.ix e.x.f.l) ∧ (e.x.f.nf1 i = o.nf g → g = P.ix e.x.f.l + 1) :=
  ⟨X.names_name he hw hs, fun _ => X.names_date he hi hw hs⟩
end steps

/-- The search over the calls C exhibits a collision of h under the cut g. -/
def Exhibits {B : Type} (g : W → B) (C : List P.Cl) : Prop :=
  ∃ x, search (fun c => g (P.h c)) C = some x ∧ Coll (fun c => g (P.h c)) x
/-- The safety theorem on witnesses: for any witnesses in range each event gives a collision on omega bytes among clear and witness
calls in range, a collision on the 254 bits among clear calls under nm and tx in range, or the event named. -/
theorem on_witnesses (G : Fm P) {V : View P} {ws : List P.Wit} (cl : V.Clean) (rg : V.Rng G) (hw : V.WitsR ws) (J : Job P)
    (Rev : ℕ → Prop) : Exhibits P.cut (G.only (V.all ws ++ J.wide V)) ∨ Exhibits P.bits (G.only (V.short ++ J.short V)) ∨
    ((∀ c ⊆ V.named, ¬ Sup V.ch c) ∧ ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named ∧
      (Lost V.A V.lg V.ch → Miss V.A V.lg) ∧ (V.Thf Rev → V.Forge Rev) ∧ (J.Frz V Rev → V.Forge Rev ∨ J.Repeat V)) := by
  by_cases nc : NC P (G.only (V.all ws ++ J.wide V))
  · by_cases s1 : NoColl (fun c => P.bits (P.h c)) (G.only (V.short ++ J.short V))
    · exact Or.inr (Or.inr (Fm.six cl rg hw J Rev nc s1))
    · exact Or.inr (Or.inl (search_spec _ _ s1))
  · exact Or.inl (search_spec _ _ nc)
/-- Ranges and encodings. -/
alias calls_in_range := Fm.all_in
alias scan_in_range := Fm.scan_rng
alias finder_in_range := Play.found_calls
alias enc_inj := Gate.OneCallLayout.fm_inj
alias enc_blocks := Gate.OneCallLayout.enc_blocks
alias enc_keccak := Gate.OneCallLayout.kec_h
alias signed_inj := Gate.OneCallLayout.ser_inj
alias request_format := Gate.OneCallLayout.req_fmt
alias opening_binds := Gate.OneCallLayout.opening_binds
alias live_without_sup := Gate.OneCallLayout.live_without_sup
alias on_strings := Gate.OneCallLayout.on_strings
/-- The pruning lemma as the main line uses it. -/
alias pruned_trail := trail_ok
alias pruned_trail_state := trailStep_state
/-- Restore: the sweep is approved, credited notes are leaves in range, and off Dev live notes are unlisted. -/
alias restore_approved := sweep_ok
alias restore_credited := scan_sound
alias restore_unlisted := live_unlisted

section bound
variable {S : Sys} {t : Tree S.Query S.Ans} (Y : Play S P t) {Q : ℕ} {κ T Wc m W' : ℝ} {Wd : S.Ty → ℕ → ℝ}
/-- The events of the two bounds. -/
theorem events (H) : let V := Y.view H
    (Y.Three H ↔ Sup V.ch (Y.claims H) ∨ Dbl V.ch V.named ∨ Dev V.A V.lg V.ch V.named) ∧
    (Y.Six H ↔ Y.Three H ∨ Lost V.A V.lg V.ch ∨ V.Thf (Y.Rev H) ∨ (Y.job H).Premise V (Y.Rev H) ∧ ¬ (Y.job H).Succeeds V) :=
  ⟨Iff.rfl, Iff.rfl⟩
/-- The plainest attacks are among them: distinct live notes worth more than the pool, a named note shown by two versions, a fee
above the approved cap, a spend of an unrevealed account's note under an identifier that it never logged. -/
theorem attacks (V : View P) (o : P.Opening) :
    (∀ cl : List P.Opening, cl.Nodup → (∀ o ∈ cl, o.Rng ∧ Live V.ch o) → pool V.ch < ((cl.map (·.v)).sum : ℕ) → Sup V.ch cl) ∧
    (o ∈ V.named → ∀ k k' : Fin V.ch.length, k ≠ k' → ∀ i i', Shows V.ch[k].f i o → Shows V.ch[k'].f i' o → Dbl V.ch V.named) ∧
    (∀ x ∈ V.ch, ∀ z ∈ V.lg, P.tid x.f.sd = P.tid (z.2.sd (V.A z.1)) → z.2.cap < x.f.fee → Dev V.A V.lg V.ch V.named) ∧
    (∀ b < V.U, o ∈ V.named → o.kd = (V.A b).kd → ∀ x ∈ V.ch, ∀ i, Shows x.f i o →
      (∀ r, (b, r) ∈ V.lg → P.tid (r.sd (V.A b)) ≠ P.tid x.f.sd) → V.Thf fun _ => False) :=
  ⟨fun _ n l h => ⟨n, l, h⟩,
    fun n k k' c i i' s s' => .inl ⟨o, n, k, k', i, i', fun e => c (Prod.mk.inj e).1, s, s'⟩,
    fun x hx z hz e c => ⟨x, hx, z, hz, e, .inr (.inl c)⟩,
    fun b hb n k x hx i s u => ⟨b, hb, id, o, n, x, hx, i, k, s, fun ⟨r, a, e, _⟩ => u r a e⟩⟩
/-- The safety theorem for Sup, Dbl and Dev. The error condition is a field of S.iop; Tr and rows are fields of Play. -/
theorem ledger_bound_first_form (h : Y.Premises Q κ T Wc m W' Wd) :
    Y.game.line.law.P (fun H => Y.Acc H ∧ Y.Three H) ≤ Play.epsC S Q κ T Wc m Wd + T / W' :=
  (Y.ledger_bound_first h.hyp.1 h.short).trans h.hyp.2
/-- The safety theorem for all six events, down to the chances of Forge, Miss and a repeated s, for Frz short of the caps. -/
theorem ledger_bound_second_form (h : Y.Premises Q κ T Wc m W' Wd) :
    Y.game.line.law.P (fun H => Y.Acc H ∧ Y.Six H) ≤ Play.epsC S Q κ T Wc m Wd + T / W' +
      Y.game.line.law.P Y.Forge + Y.game.line.law.P Y.Miss + Y.game.line.law.P Y.Repeat :=
  (Y.ledger_bound_second h.hyp.1 h.short).trans (by linarith [h.hyp.2])
/-- The same for any link size and list sizes. -/
alias ledger_bound_first_general := Play.ledger_bound_first
alias ledger_bound_second_general := Play.ledger_bound_second
end bound

section sized
variable {FB FK FF : Type} [Field FB] [Field FK] [Field FF] [Algebra PaymentProof.F2 FB] [Algebra PaymentProof.F2 FK] [Algebra FB FF]
  [Fintype FK] [Fintype FF]
/-- The safety theorem at the chosen sizes, Q <= T <= 2^113: the compiler (top nodes, chained digests), the IOP on any
parameters of these sizes with the error condition and the coding step proved, the word-level lemma, the pruned validator.
Assumed: the fields of Build (tables, encodings in range), Line, At. -/
theorem ledger_bound_sized [AddCommGroup W] [Module Gate.F W] [AddCommGroup P.K] [Module Gate.F P.K] {D : Build P FB FK FF}
    {t : Tree D.sys.Query D.sys.Ans} (L : D.Line t) {Q T} (h : L.At Q T) :
    L.play.game.line.law.P (fun H => L.play.Acc H ∧ L.play.Three H) ≤ Build.bound T ∧
    L.play.game.line.law.P (fun H => L.play.Acc H ∧ L.play.Six H) ≤ Build.bound T + L.play.game.line.law.P L.play.Forge +
      L.play.game.line.law.P L.play.Miss + L.play.game.line.law.P L.play.Repeat :=
  ⟨(ledger_bound_first_form L.play h.premises.1).trans h.premises.2,
    (ledger_bound_second_form L.play h.premises.1).trans (by linarith [h.premises.2])⟩
/-- The hypotheses At, written out. -/
theorem hypotheses [AddCommGroup W] [Module Gate.F W] [AddCommGroup P.K] [Module Gate.F P.K] {D : Build P FB FK FF}
    {t : Tree D.sys.Query D.sys.Ans} (L : D.Line t) (Q : ℕ) (T : ℝ) : let M := L.play.game.line
    L.At Q T ↔ Q ≤ T ∧ 4 ≤ T ∧ T ≤ 2 ^ 113 ∧ Fintype.card D.Ty ≤ 2 ^ 10 ∧ (∀ H, t.nq H ≤ Q) ∧
      M.law.P (fun H => L.Acc H ∧ ¬ L.Reader H) ≤ T / 2 ^ 116 + 2 * (T + 1) ^ 2 / 2 ^ 256 ∧ M.law.P L.Clash ≤ 2 * T ^ 2 / 2 ^ 256 ∧
      (∀ ty, ∀ i ≤ 5, M.PP.real (M.Ev (D.comp.FColl M ty i)) ≤ T * (M.MeanU fun H tp => M.FRuns ty i H tp).toReal / (√2 * 2 ^ 207)) ∧
      M.PP.real (M.Ev fun H tp => L.play.brk.Solved (M.ExtBrk L.play.brk H tp)) ≤ T * (M.MeanU M.ExtBrkTime).toReal / (√2 * 2 ^ 227) ∧
      M.law.P L.play.ShortCol ≤ T / (√2 * 2 ^ 126) :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩
/-- The same at real widths, with the encoding of calls built and the cuts fixed (see Kit.widths): 0.43 up to T = 2^112,
1/2 up to 2^112.1, 2^-20 up to 2^93.5. -/
theorem ledger_bound_real {Z : Gate.OneCallLayout.Side} {R : Gate.OneCallLayout.Kit Z FB FK FF} {t} (L : R.build.Line t) {Q T} (h : L.At Q T) :
    let p := L.play.game.line.law.P (fun H => L.play.Acc H ∧ L.play.Three H)
    p ≤ Build.bound T ∧ (T ≤ 2 ^ 112 → p ≤ 0.43) ∧ (T ^ 10 ≤ 2 ^ 1121 → p ≤ 1 / 2) ∧ (T ^ 2 ≤ 2 ^ 187 → p ≤ 1 / 2 ^ 20) :=
  have a := (ledger_bound_sized L h).1
  have n := Build.numbers (T := T) (by linarith [h.T4])
  ⟨a, fun x => a.trans (n.1 x), fun x => a.trans (n.2.1 x), fun x => a.trans (n.2.2 x)⟩
set_option exponentiation.threshold 1200 in
/-- The first bound of ledger_bound_sized is below 1 up to T = 2^112.6 and above 1 from T = 2^112.7. -/
theorem bound_range {T : ℝ} (h0 : 0 ≤ T) : (T ^ 10 ≤ 2 ^ 1126 → Build.bound T < 1) ∧ (2 ^ 1127 ≤ T ^ 10 → 1 < Build.bound T) := by
  refine ⟨fun h => (Build.bound_mono h0 (T' := 1.52 * 2 ^ 112) (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
    (h.trans (by norm_num)))).trans_lt ?_, fun h => lt_of_lt_of_le ?_ (Build.bound_mono (T := 1.62 * 2 ^ 112) (by positivity)
    (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) h0 (le_trans (by norm_num) h)))⟩ <;>
  norm_num [Build.bound, Build.mx]
end sized
alias widths := Gate.OneCallLayout.Kit.widths
alias digest_inputs := Gate.OneCallLayout.Kit.dig_real
alias no_escape := Gate.OneCallLayout.Kit.no_escape
alias pid_bound := Gate.OneCallLayout.pid_bound
alias errors_sized := PaymentProof.Par.Sized.errors
alias chosen_sized := PaymentProof.Rows.sized
alias digest_finder := Comp.fwin_eq
/-- The compiler against the definition of the compiled proof system. -/
alias tree_collision := Comp.emb_ok
alias top_nodes := Comp.path_ok
alias digest_collision := Comp.solves
/-- The IOP and its gate tables. -/
alias line_gap_step := PaymentProof.line_gap_step
alias bad_multipliers := PaymentProof.bad_uniform
alias payment_proof_ck := PaymentProof.payment_proof_ck
alias payment_proof_zk := PaymentProof.payment_proof_zk
alias at_size := PaymentProof.at_size
alias errors := PaymentProof.Rows.errors
alias rows_iff_form := Gate.rows_iff_form
alias rows_sound := Gate.rows_sound
alias rows_complete := Gate.rows_complete'
alias causal := PaymentProof.Par.causal
alias keccak_rounds := Gate.perm_eq_run
alias msg_inj := Gate.OneCallLayout.msg_inj
alias verify_standard := Gate.OneCallLayout.verify_standard
alias honest_rows := Build.honest_rows

/-- Honest runs. -/
alias trail_valid := Honest.trail_valid
alias honest_check := Honest.Wallet.check

/-- Non-vacuity. -/
alias toyA := Toy.toyA
alias toyRun := Toy.toyRun
alias toyB := Toy.toyB
alias toyR := ToyWidths.toyR
alias toyS := SpendWidths.toyS
alias kit_paying := SpendWidths.kit_paying
alias reader_cheat := SpendWidths.reader_cheat
/-- Tests that cannot be dropped. -/
alias replay_dbl := SpendWidths.replay_dbl
alias late_dev := SpendWidths.late_dev
alias add_wraps := Gate.add_wraps
alias radius_needed := PaymentProof.radius_needed
alias bare_leaks := PaymentProof.Par.bare_leaks
end FlatLedger.MainResults
