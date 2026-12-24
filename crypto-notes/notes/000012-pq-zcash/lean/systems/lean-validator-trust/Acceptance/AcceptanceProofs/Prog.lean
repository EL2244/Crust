import Acceptance.AcceptanceProofs.HonestGroup
import Acceptance.AcceptanceProofs.HonestApproval
import Acceptance.AcceptanceProofs.FrontLevels
import Acceptance.AcceptanceProofs.FileTests
import Authority.AuthorityProofs.ApprovalPlaces
import Validator.ValidatorProofs.WordChecks
/-! Honest strings give calls on which all rows of the programs vanish; front leaves a true claim; the tests on coins. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator
open SealFront LaidStrings ReferenceRows
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Prog.wf SealFront.covers PFile.covered ReferenceRows.rest ApprovalRefRows.rest LaidStrings.rows viewOf
theorem cut3_eq {w : ℕ → F} (h : ∀ k, w (4 * k + 3) = 0) : cut3 w = w := funext fun k => by
  unfold cut3; split; exacts [by rw [show k = 4 * (k / 4) + 3 by omega, h], rfl]
theorem cut1_eq {w : ℕ → F} (h : ∀ k, w (4 * k + 1) = 0) : cut1 w = w := funext fun k => by
  unfold cut1; split; exacts [by rw [show k = 4 * (k / 4) + 1 by omega, h], rfl]
/-- The rows of a program from the reference rows. -/
theorem rows_back {P : PFile} {fw fa T pair a} {W : ℕ → ℕ → F} (fx : P.fixedOk fw fa T) (ag : P.Agree fw T) (fd : P.fixedLaid fa T pair)
    (ad : ∀ x w, P.agreeLaid fw T x (cut3 w)) (w1 : ∀ j k, 40 ≤ j → W j (4 * k + 1) = 0) (w3 : ∀ j k, (pair → j < fa ∨ fa + 185 ≤ j) → W j (4 * k + 3) = 0)
    (g1 : ∀ q < 40, (col T q).ev (xOf a) (W q) + (msg T).ev (xOf a) (W q) = 0) (g2 : ∀ j, ∀ e ∈ ReferenceRows.rest T, ∀ z ∈ e, z.ev (xOf a) (W j) = 0)
    (g3 : ∀ j, ∀ e ∈ LaidStrings.rows T, e.ev (xOf a) (W j) = 0) (lk : Lks a (LaidStrings.links T))
    (ap : pair → (P.fixedA fw fa T ∧ P.AgreeA fw fa T ∧ Lks a (linksA T.ca (h0 T + 4))) ∧ (∀ j < 185, (ApprovalRefRows.col T.ca j).ev (xOf a) (W (fa + j)) +
      (ApprovalRefRows.msg T.ca).ev (xOf a) (W (fa + j)) = 0) ∧ ∀ j, ∀ z ∈ ApprovalRefRows.rest T.ca, z.ev (xOf a) (W j) = 0) (j) (l : j < P.nr) : P.row fw (xOf a) (W j) j = 0 := by
  simp only [PFile.fixedOk, PFile.fixedLaid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at fx fd
  obtain ⟨⟨⟨n1, -⟩, n2, o1⟩, fd⟩ := fd
  have r1 : (ReferenceRows.rows T).length = 40 + (ReferenceRows.rest T).length := by simp [ReferenceRows.rows]
  have r2 : (ApprovalRefRows.rows T.ca).length = 185 + (ApprovalRefRows.rest T.ca).length := by simp [ApprovalRefRows.rows]
  have m0 : 40 ≤ j → (msg T).ev (xOf a) (W j) = 0 := fun l => by simp only [msg, ev_add, ev_sum, ev_mul, ev_pub, w1 j _ l, mul_zero, sum_const_zero, add_zero]
  have fd' : (if pair then P.az.size = fa + (ApprovalRefRows.rows T.ca).length + 1 else P.az.size = fa) ∧ P.one (P.az.size - 1) ∧ ∀ j < P.fx.size, P.fxv (xOf a) j = 0 := by
    cases pair <;> simp only [Bool.and_eq_true, beq_iff_eq, if_true, Bool.false_eq_true, if_false] at fd ⊢
    exacts [⟨fd.1.2, fd.1.2 ▸ o1, covered_ok fd.2 lk⟩, ⟨fd.1.1.2, fd.1.2, covered_ok fd.2 (Lks_app.2 ⟨lk, (ap rfl).1.2.2⟩)⟩]
  by_cases c : pair ∧ fa ≤ j ∧ j < P.az.size - 1
  · obtain ⟨⟨fA, aA, -⟩, k1, k2⟩ := ap c.1
    have := aA (xOf a) (W j)
    rw [cut1_eq fun k => w1 j k (by omega)] at this
    simp only [PFile.agreeA, PFile.fixedA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at this fA
    rw [if_pos c.1] at fd'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le c.2.1
    have y : k < (ApprovalRefRows.rows T.ca).length := by omega
    have m : (_, fa + k) ∈ _ := List.mk_add_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem y)
    rw [PFile.row, if_pos (by omega), if_neg (by simp [(fA.2 _ m).1.2]), this.2, this.1 _ m]
    by_cases u : k < 185
    · simpa [ApprovalRefRows.rows, List.getElem_append_left, u] using k1 k u
    · rw [k2 _ _ (by simp only [ApprovalRefRows.rows]; rw [List.getElem_append_right (by simp; omega)]; exact List.getElem_mem _), zero_add]
      simp only [ApprovalRefRows.msg, ev_add, ev_sum, ev_mul, ApprovalRefRows.ev_a5, w3 (fa + k) _ fun _ => .inr (by omega), mul_zero, sum_const_zero, add_zero]
  have e3 : cut3 (W j) = W j := cut3_eq fun k => w3 j k fun p => by rw [if_pos p] at fd'; simp only [p, true_and] at c; omega
  have := ag (xOf a) (W j)
  have gd := ad (xOf a) (W j)
  rw [e3] at this gd
  simp only [PFile.agree, PFile.agreeLaid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this gd
  have fa' : fa ≤ P.az.size := by have := fd'.1; split_ifs at this <;> omega
  rw [PFile.row, this.2]
  by_cases u : j < 40
  · have m : (some (col T j), j) ∈ ReferenceRows.rows T := List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 u, rfl⟩)
    rw [if_pos (by omega), if_neg (by simp [(fx.2 _ m).1.2]), beq_iff_eq.1 (this.1 _ m), g1 j u]
  rw [m0 (by omega), add_zero]
  split_ifs with v o
  · rfl
  · have y : j - 40 < (ReferenceRows.rest T).length := by
      have : j ≠ fa - 1 ∧ j ≠ P.az.size - 1 := ⟨fun e => o (e ▸ o1), fun e => o (e ▸ fd'.2.1)⟩
      have := fd'.1
      split_ifs at this with p
      · simp only [p, true_and] at c; omega
      · omega
    have m : ((ReferenceRows.rest T)[j - 40], j) ∈ ReferenceRows.rows T := List.mem_append_right _ (by
      simpa only [show 40 + (j - 40) = j by omega] using (List.mk_add_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem y) : (_, 40 + (j - 40)) ∈ _))
    cases e : (ReferenceRows.rest T)[j - 40] <;> rw [e] at m
    · obtain ⟨n, x, z⟩ := List.getElem_of_mem (show j ∈ gaps T from List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m, rfl⟩, rfl⟩)
      have := gd _ (List.getElem_mem (l := (LaidStrings.rows T).zip (gaps T)) (n := n) (by simp; omega))
      rw [List.getElem_zip, z] at this
      exact this.trans (g3 _ _ (List.getElem_mem _))
    · exact (beq_iff_eq.1 (this.1 _ m)).trans (g2 j _ (List.getElem_mem y) _ e)
  · exact fd'.2.2 _ (by rw [PFile.nr] at l; omega)
theorem W2' {fl : Files Lib} {t : Item} (p : t.pair) (j k) : fl.W t j (4 * k + 2) = (fl.x.ap.words t.st.as t.st.m t.st.g t.ac).a2[k]! := by
  simp only [Files.W, Files.wd, p, word4, show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega, if_true, Nat.reduceEqDiff, if_false]
variable {fl : Files Lib} (ok : fl.Full)
include ok
/-- Calls for one item, whatever lies beside them. -/
theorem item_can {i : Item} {b d} (h : MadeBy fl i b d) : let G := if i.pair then fl.x.pair else fl.x.full
    Can (· ∈ callsOf fl i b d) 0 G.P.ncall fun a => Item0 fl.W G i a 0 := by
  obtain ⟨⟨-, f3⟩, ⟨x1, x2, x3⟩, ⟨a1, a2, a3⟩, a4⟩ := ok
  obtain ⟨⟨ow, io, -⟩, o, al, co, ap⟩ := h
  simp only [Files.fixedCoins, Files.agree3, Bool.and_eq_true] at f3 a4
  have low := Tables.low ow
  have g : ∀ j < 1447, j ≠ 33 → (fl.tb.gw fl.tb.pre i).w[j]! = rawAt i.st (i.pl fl.tb) j := fun j l e =>
    (Tables.gw_low _ (l.trans_le fl.tb.PC_ge)).trans (if_pos ⟨l, e⟩)
  have n3 : fl.tb.NP3 ≤ 1024 := by simp only [PFile.fixedOk, Bool.and_eq_true, decide_eq_true_eq] at x1; exact x1.1.1.1.1.1.2
  have z : ∀ u ∈ _, Ins (· ∈ callsOf fl i b d) u := fun u m y v => List.mem_append_right _ (List.mem_flatMap.2 ⟨u, m, v⟩)
  have c := can_laid o io.1 _ _ (List.forall_mem_append.1 z).1 fun m l => List.mem_append_left _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 l, .head _⟩)
  generalize eh' : (fun q : ℕ => (tab 40 (b.hint fl.tb i (fl.tb.gw fl.tb.pre i)))[q]!) = hn at c
  have eh : ∀ q < 40, hn q = phiInv (∑ j ∈ range fl.tb.ns, sym (b.cs (i.pl fl.tb)[q]!) (32 + 2 * j) *
      (fl.tb.gw fl.tb.pre i).w[fl.tb.PC + 64 * fl.tb.NB * q + (8 + j)]! + (∑ k ∈ range 7008, sym (b.ms i.st 6) (32 + 2 * k) * (fl.tb.gw fl.tb.pre i).p q k +
      ∑ k ∈ range 640, kw (b.ms i.st 1) k * (fl.tb.gw fl.tb.pre i).p q (7008 + k))) := fun q l => by
    have p : ∀ k : ℕ, ((fl.tb.gw fl.tb.pre i).w5 (tab 40 fun j => if j = q then 1 else 0))[k]! = (fl.tb.gw fl.tb.pre i).p q k := fun k => by
      rw [GW.w5_get, sum_eq_single_of_mem q (mem_range.2 l) fun j m n => by rw [tab_get _ (mem_range.1 m), if_neg n, zero_mul], tab_get _ l, if_pos rfl, one_mul]
    rw [← eh']
    simp only [tab_get _ l, GS.hint, sum_eq, p]
  have k := fun {P fw a} fx ag fd ad (L : Laid b i.st fl.tb ((i.pl fl.tb)[·]!) hn a) => @rows_back P fw fl.fa fl.tb i.pair a (fl.W i) fx ag fd ad
    (fun j k v => by rw [Files.W, if_pos (by omega), if_neg (by omega)])
    (fun j k v => by rw [Files.W, if_neg (by omega), if_pos (by omega)]; split; exacts [if_neg (by have := v ‹_›; omega), rfl])
    (fun q l => L.col (fl.W0 i q) l (fun k => by rw [Files.W, if_pos (by omega), if_pos (by omega), Nat.sub_zero, show (4 * k + 1) / 4 = k by omega]) (eh q l))
    (fun j => L.rest o io.1 (fl.W0 i j) low (fun e => by
      rw [g _ (by omega) (by omega), rawAt, show i.st.p = 0 by have := io.1.1; omega]; rfl) (fun q l => eh q l ▸ co q l) al n3)
    (fun j => L.more o io.1 (fl.W0 i j) (fun k l => by
      rw [g _ (by omega) (by omega), rawAt]; simp (disch := omega) only [if_neg, if_pos, Nat.add_sub_cancel_left]) low.p) (L.links o io.1)
  have d1 := f3.1.2
  have d2 := f3.2
  simp only [PFile.fixedLaid, Bool.and_eq_true, beq_iff_eq, if_true, Bool.false_eq_true, if_false] at d1 d2
  simp only [Item0, Nat.zero_add]
  cases e : i.pair <;> simp only [e, if_true, Bool.false_eq_true, if_false] at k ⊢
  · exact c.imp d2.2.1.1.symm fun a L => k x2 a2 f3.2 (fun x w => (a4 x w).2) L nofun
  · obtain ⟨od, ad⟩ := ap e
    have lp := (lens o io.1).1.2.2.1
    have lw := ApprovalWords.low fl.x.ap i.st.g ⟨io.2.2.2.1.trans (if_pos e), (lensA od io.1).2.2.2.1, io.2.2.2.2.trans (if_pos e)⟩
    rw [show ((apPlaces (i.ac.drop 1232)).getD · 0) = ((apPlaces (i.ac.drop 1232))[·]!) from funext fun q => by simp] at lw
    exact (c.and (can_laidA od io.1 lp _ _ fun u m => z u (List.mem_append_right _ (by rw [if_pos e]; exact m))) rfl).imp d1.2.1.1.1.symm fun a ⟨L, M⟩ => k x1 a1 f3.1.2 (fun x w => (a4 x w).1) L fun _ =>
      ⟨⟨x3, a3, M.links od io.1 lp L.rt⟩, fun j l => M.col (W2' e _) ad l fun k => by
        rw [Files.W, if_neg (by omega), if_pos (by omega), if_pos e, if_pos (by omega), Nat.add_sub_cancel_left, show (4 * k + 3) / 4 = k by omega],
      fun j => M.rest od io.1 lp (W2' e j) ad lw⟩
omit ok
theorem prog_calls : ProgCalls := fun _ _ _ _ ok p h => by
  have := item_can ok h
  rw [if_pos p] at this
  exact this.2.imp fun a x => ⟨x.2 a fun _ _ _ => rfl, fun m => x.1 m m.zero_le⟩
theorem prog_done : ProgDone Files.Full := fun fl i ok p ⟨u, b, x, y, z, w⟩ => (w p).elim fun a t =>
  (prog_calls fl i b a ok p ⟨u, x, y, z, fun _ => t⟩).imp fun _ => And.left
/-- Rows read only the program's own calls. -/
theorem SealFront.Item0.congr {ι : Type} {W} {G : Prog} (k : G.Wf) {t : ι} {a a' : ℕ → St} {c} (e : ∀ m < G.P.ncall, a' (c + m) = a (c + m)) (h : Item0 W G t a c) :
    Item0 W G t a' c := fun j l => by
  have v : ∀ i im z, G.vw i = some z → viewOf im (xOf fun m => a' (c + m)) z.2.1 z.2.2 = viewOf im (xOf fun m => a (c + m)) z.2.1 z.2.2 := fun i im z y => by
    have : ∀ l ∈ z.2.1 ++ z.2.2, ∀ b, lbit (xOf fun m => a' (c + m)) l b = lbit (xOf fun m => a (c + m)) l b := fun l m b => by
      unfold lbit; split; exacts [rfl, by rw [xOf, xOf, lnOf, lnOf, e _ ((k.ln i z y l m).resolve_left ‹_›)]]
    simp only [viewOf, ByteValidator.lsum_eq, fun b => lcongr fun l m => this l (List.mem_append_left _ m) b, fun b => lcongr fun l m => this l (List.mem_append_right _ m) b]
  have s : G.P.vals G.fw (xOf fun m => a' (c + m)) (W t j) = G.P.vals G.fw (xOf fun m => a (c + m)) (W t j) := by
    rw [PFile.vals, PFile.vals, ← Array.foldl_toList, ← Array.foldl_toList]
    refine List.foldl_ext _ _ _ fun u q m => congrArg _ (if_ctx_congr .rfl (fun t => ?_) fun _ => rfl)
    obtain ⟨i, y, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 m)
    have := v i ((G.P.img G.P.W[i].map)[·]!) (G.P.W[i].map, G.P.W[i].ln.take 2, G.P.W[i].ln.drop 2) (by rw [Prog.vw, if_pos (show i < G.n from y), getElem!_pos G.P.W i y]; exact if_pos t)
    exact this
  rw [← h j l, PFile.row, PFile.row, s]
  refine congrArg (· + _) (if_ctx_congr .rfl (fun _ => rfl) fun y => congrArg (· + _) ?_)
  have := v (G.n + 1 + (j - G.P.az.size)) (XB[·]!) _ ((if_neg (by omega)).trans (if_pos (by rw [PFile.nr] at l; unfold Prog.b; omega)))
  rwa [Nat.add_sub_cancel_left] at this
theorem Files.Full.parts (ok : fl.Full) : (fl.x.pair.wf ∧ fl.x.full.wf) ∧ covers [fl.x.pair, fl.x.full] ∧ fl.x.pair.P.ncall ≤ 4096 := by
  obtain ⟨⟨f1, f3⟩, -⟩ := ok
  simp only [Files.fixed, Files.fixedCoins, Bool.and_eq_true, decide_eq_true_eq] at f1 f3
  exact ⟨f1.1.1.2, f3.1.1⟩
theorem front_one {ι : Type} {wd W W'} (wl : WLin wd W) {G H : Prog} (k : G.wf) (c : covers [G, H]) {t : ι} {In} (e : W t = W' t) (h : Item0 W' G t In 0) :
    FrontC G.P.ncall (front wd [⟨G, #[t], 0⟩]) fun s => if s < G.P.ncall then In s else padIn := by
  have s : sites [(⟨G, #[t], 0⟩ : Grp ι)] = G.P.ncall := by simp [sites, maxL, Grp.len, Grp.s, Grp.bat]
  replace h : Item0 W G t In 0 := by unfold Item0; rwa [e]
  refine (congrArg (FrontC · _ _) s).mp (frontC wl c (by simp) (by simp) (by simp) _ ?_)
  rintro _ (_ | ⟨_, ⟨⟩⟩) j l
  obtain rfl : j = 0 := by simpa using l
  rw [Nat.zero_mul]
  exact h.congr (Prog.wf_of k) fun m y => if_pos (show 0 + m < _ by omega)
theorem front_done : FrontDone := fun f0 i In ok st p h => by
  have g : f0.groups [i] = [⟨(f0.on i.st.step).x.pair, #[i], 0⟩] := by
    obtain e | e : i.st.step = 0 ∨ i.st.step = 1 := by omega
    all_goals simp [Files.groups, groups, Grp.bat, e, p]
  have s : sites (f0.groups [i]) = (f0.on i.st.step).x.pair.P.ncall := by simp [g, sites, maxL, Grp.len, Grp.s, Grp.bat]
  refine ⟨s, s.trans_le ok.parts.2.2, ?_⟩
  rw [s, g]
  refine front_one (W := fun t => (f0.on t.st.step).W t) (W' := (f0.on i.st.step).W) (t := i) (fun t => ?_) ok.parts.1.1 ok.parts.2.1 (by dsimp only) h
  rw [← apply_ite Tables.pre]; exact (f0.on _).wlin t
theorem test_fewLaid (P : PFile) (fw fa T pair) (h : P.fixedOk fw fa T) (g : P.fixedLaid fa T pair) {x w} (n : ¬ P.agreeLaid fw T x (cut3 w)) {i : Fintype Coin} :
    PolyMultLevels.Pr (fun r : Coin => P.agreeLaid fw T (xR r) (cut3 (wR r)) = true) ≤ 1 / 2 ^ 125 := by
  have hx : ∀ l < 2 ^ 19, ∀ z < 64, LowDeg pack 1 (·.1 l z) := fun l a z b => .var ⟨64 * l + z, by omega⟩ fun ω => by
    rw [pack, if_pos (show 64 * l + z < _ by omega)]; exact congrArg₂ ω.1 (show l = (64 * l + z) / 64 by omega) (show z = (64 * l + z) % 64 by omega)
  have hw : ∀ k < 2 ^ 25, LowDeg pack 1 (cut3 ·.2 k) := fun k a => by
    unfold cut3; split
    · exact lowFil.zero
    · exact .var ⟨2 ^ 25 + k, by omega⟩ fun ω => by rw [pack, if_neg (show ¬ 2 ^ 25 + k < _ by omega)]; exact congrArg ω.2 (Nat.add_sub_cancel_left _ _).symm
  have e : ∀ r, pack (xR r, wR r) = r := fun r => funext fun i => by
    have := i.2
    unfold pack xR wR; split <;> refine congrArg r (Fin.ext ?_) <;> simp only [Fin.val_ofNat] <;> omega
  simp only [PFile.fixedOk, PFile.fixedLaid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h g
  have v := fun i : ℕ => lowFil.mono (P.low hx hw fw i) (show _ ≤ 8 by
    rw [getElem!_def]; cases k : (P.degs fw)[i]?
    exacts [Nat.zero_le _, by simpa using Array.all_eq_true'.1 h.1.1.2 _ (Array.mem_of_getElem? k)])
  simp only [PFile.agreeLaid, List.all_eq_true, beq_iff_eq, not_forall] at n ⊢
  obtain ⟨⟨z, j⟩, k, n⟩ := n
  exact (PolyMultLevels.Pr_mono fun r s => s _ k).trans (LowDeg.few (v P.az[j]!) (lowFil.mono (z.low hx hw) (g.1.1.2 _ (List.of_mem_zip k).1)) (ω := (x, w)) n e)
attribute [local irreducible] PFile.agreeLaid PFile.fixedOk PFile.fixedLaid
theorem eqLaid (P : PFile) (fw fa T pair) : Pr (fun r : Coin => (P.fixedOk fw fa T ∧ P.fixedLaid fa T pair ∧ P.agreeLaid fw T (xR r) (cut3 (wR r))) ∧
    ¬ ∀ x w, P.agreeLaid fw T x (cut3 w)) ≤ 1 / 2 ^ 125 := by
  rw [Pr_PC]
  by_cases h : (P.fixedOk fw fa T ∧ P.fixedLaid fa T pair) ∧ ¬ ∀ x w, P.agreeLaid fw T x (cut3 w)
  · obtain ⟨x, n⟩ := not_forall.1 h.2
    obtain ⟨w, n⟩ := not_forall.1 n
    exact (PolyMultLevels.Pr_mono fun r s => s.1.2.2).trans (test_fewLaid P fw fa T pair h.1.1 h.1.2 n)
  · exact (PolyMultLevels.Pr_false fun r s => h ⟨⟨s.1.1, s.1.2.1⟩, s.2⟩).trans_le (by positivity)
theorem fullA : FullA := fun fl => by
  refine (Pr_or fun r x => ?_).trans ((add_le_add (eqA fl.x.pair.P fl.x.pair.fw fl.fa fl.tb) ((Pr_or fun _ => id).trans (add_le_add (eqA fl.x.full.P fl.x.full.fw fl.fa fl.tb)
    ((Pr_or fun _ => id).trans (add_le_add (eqATest fl.x.pair.P fl.x.pair.fw fl.fa fl.tb) ((Pr_or fun _ => id).trans (add_le_add
    (eqLaid fl.x.pair.P fl.x.pair.fw fl.fa fl.tb true) (eqLaid fl.x.full.P fl.x.full.fw fl.fa fl.tb false)))))))).trans (by norm_num))
  obtain ⟨⟨o, f, g⟩, n⟩ := x
  have f' := f
  simp only [Files.tests, Files.fixedCoins, Files.agree3, Bool.and_eq_true] at o f' g
  obtain ⟨⟨⟨⟨o1, -⟩, o2⟩, o3⟩, o5⟩ := o
  have t := fun {u v : Bool} (h : (u && v) = true) => (Bool.and_eq_true_iff.1 h).1
  by_contra y
  simp only [not_or, not_and, not_not] at y
  exact n ⟨⟨o1, f⟩, ⟨t o2, t o3, t o5⟩, ⟨y.1 o2, y.2.1 o3, y.2.2.1 o5⟩, fun x w =>
    Bool.and_eq_true_iff.2 ⟨y.2.2.2.1 ⟨t o2, f'.1.2, g.1⟩ x w, y.2.2.2.2 ⟨t o3, f'.2, g.2⟩ x w⟩⟩
end ByteValidator
#print axioms ByteValidator.prog_calls
#print axioms ByteValidator.prog_done
#print axioms ByteValidator.front_done
#print axioms ByteValidator.fullA
