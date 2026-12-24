import Proof.ServiceRelation
import Proof.ServiceRootsColumns
import Proof.StepInterfaces
import ServiceChild.PolyTestEqual
/-! The service proof: the check on calls; acceptance from the parent's rows. -/
set_option linter.deprecated false
set_option maxRecDepth 8000
open Classical Finset
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.CellExtract
open TowerField Rows
open BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
/-- the step bound inside knowA -/
theorem stepR {α : Type} (N : HF) (p : IOP (List K) Cell (List K) α) (Φ) {ε : ℝ} (e0 : 1 / 2 ^ 192 ≤ ε) : bun.ideal.Step (N.sig.Rb (N.fmt.Bad ε (fun _ => norm p default) fun _ => Φ)) (2 ^ 131) (ρ * ε) (ρ * (1 / 2 ^ 256)) := by
  have e1 : 0 ≤ ε := le_trans (by positivity) e0
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 (zero_le_one.trans rho1)
  refine bun.step e1 (by positivity) ro.1 rp.1 rp.2
    (fun D x n => by have := N.wt.fwd (fun B x => N.fmt.bad_density _ _ e1 B x) D x n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this; exact this) fun D k y _ n => ?_
  refine le_trans (Nat.cast_le.2 (card_le_card fun v m => mf.2 ⟨mem_univ _, ?_⟩)) (sl_density.trans (mul_le_mul_of_nonneg_right (e0.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
  obtain ⟨f, c, -, b⟩ := (mf.1 m).2
  have : Sl (bun.own (k, v)).1 := by
    by_contra g
    refine ((Sig.flip fun u => ?_).1 b).elim n fun ⟨_, _, _, ⟨_, t, _⟩, _⟩ => g t.is.1.1.sl
    simp only [Sig.L1, Sig.forb, if_neg g, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
    obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Sum.inr.inj b); cases u
  dsimp only [bun] at this; unfold own at this; split at this; exacts [⟨_, ‹_›⟩, ⟨_, this.1⟩]
end TowerProofs.CellExtract
namespace ReadStatement.ServiceProof
open ReadStatement.InnerProofs CompiledCircuits CompiledCircuits.IndexedVerifierText CompiledCircuits.ServiceTables TowerField TowerProofs TowerProofs.CellExtract LedgerRules.ChainCircuits.ChildRows
open Rows (Out)
open TowerProofs.AgreeCount (u0 u1 s2 ptE cd)
variable {pk : LedgerRules.ChainCircuits.W4} {f : ReadStatement.Cf} {C : Set Call} {σ : ℕ → K}
theorem fF_eq (l : List FF) (g) : TowerProofs.AgreeCount.fF l g = TowerProofs.HiddenFolds.fF l g := by
  induction l generalizing g with | nil => rfl | cons a l i => exact i _
theorem back {μ l dec rp U rs g F} (d : ∀ c, dec c = dcl (lv μ l) l c) (h : (TowerProofs.AgreeCount.lv (sh l) dec rp).Back ptE ((TowerProofs.AgreeCount.lv (sh l) dec rp).orc U l) rs g F) :
    Bk (lv μ l) (sh l).R (fun q => (U[l]?.bind fun u => u (rp q)).map (dcl (lv μ l) l)) rs g F := by
  cases funext d
  refine ⟨_, h.1, fun x => mem_filter.trans ((and_iff_right (mem_univ _)).trans ⟨fun ⟨_, a, b⟩ => ?_, fun ⟨s, a, b⟩ => ⟨_, congrArg (Option.map _) a, fun r u => ?_⟩⟩), h.2.1, fun x m s e => ?_⟩
  · obtain ⟨s, c, rfl⟩ := Option.map_eq_some_iff.1 a; exact ⟨s, c, (b 0 one_pos).trans (congrFun (fF_eq ..) 0)⟩
  · cases Nat.lt_one_iff.1 u; exact b.trans (congrFun (fF_eq ..) 0).symm
  · obtain ⟨_, a, b⟩ := (mem_filter.1 (h.2.2 m)).2; cases a.symm.trans e; exact b
theorem dcl_s (μ l c) : TowerProofs.AgreeCount.dec3 (sh (l + 1)).nr c = dcl (lv μ (l + 1)) (l + 1) c := (congrArg (TowerProofs.HiddenFolds.dec3 · c) (Nat.mul_div_cancel_left _ three_pos).symm).trans (if_neg l.succ_ne_zero).symm
theorem cc_eq (r) : ServiceOpening.cvs σ r = t3 ((cc r).map σ) := by induction r with | nil => rfl | cons a r i => exact congrArg (_ :: ·) i
theorem rc_eq : ∀ l (E : List (List ℕ)) r, ServiceOpening.rcd σ (E.map fun c => t3 (c.map σ)) l r = ((rc E l r).1.map fun c => t3 (c.map σ), (rc E l r).2.map σ)
  | f :: l, E, _ :: _ :: r => by rw [ServiceOpening.rcd, rc, ← rc_eq l, cc_eq, List.map_append]; rfl
  | [], _, _ | _ :: _, _, [] | _ :: _, _, [_] => by simp only [ServiceOpening.rcd, rc]
theorem lv_ok (μ) : (∀ l < 3, InnerProofs.Ok (lv μ l) l (if l = 0 then 7 else 4) ∧ (sh l).R = if l = 0 then 7 else 4) ∧ ∀ l < 2, (lv μ (l + 1)).k = 2 ^ (lv μ (l + 1)).m ∧ 3 * (lv μ l).k = (lv μ (l + 1)).k * (lv μ (l + 1)).w := by
  unfold InnerProofs.Ok lv; dsimp only; decide +kernel
theorem lv_sh (μ) {l q} (a : l < 3) (x : q < (lv μ l).n) : (lv μ l).top q < (lv μ l).cm ∧ (lv μ l).w = t0.nw l ∧ ∃ n, Gd ((lv μ l).rt q) n ∧ (lv μ l).w ≤ 4 + 8 * n := by
  obtain ⟨d, w, n, h, c⟩ := (by decide +kernel : ∀ l < 3, let s := sh l; t0.dp l = s.d ∧ (if l = 0 then 64 else 3 * s.nr) = t0.nw l ∧ (t0.nc l < 99 ∧ t0.nw l ≤ 4 + 8 * (t0.nc l + 1)) ∧
    (IndexedVerifierText.hb (shape s.d) = s.d ∧ (shape s.d).length < 99 ∧ s.t * 2 ^ s.d ≤ 2 ^ 32) ∧ s.t ≤ (if s.d % 3 = 0 then 2 else 1) * (cl.getD l (0, 0)).1) l a
  unfold lv at *; dsimp only at *; rw [d]; generalize sh l = s at *
  have p : rpM 6 (.ofNat 64 μ) s q / 2 ^ s.d < s.t := by
    rw [rpM, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.and_le_left.trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))), zero_add]; exact Nat.div_lt_of_lt_mul (mul_comm s.t _ ▸ x)
  generalize rpM _ _ s q = i at *
  have j := Nat.mul_le_mul_left (2 ^ s.d) (Nat.succ_le_of_lt p); have := Nat.div_add_mod i (2 ^ s.d); have := Nat.mod_lt i (Nat.two_pow_pos s.d); rw [Nat.mul_succ, mul_comm _ s.t] at j
  exact ⟨by split <;> simp only [*, if_true, if_false] at c <;> omega, w, _, gd_rt (by omega) _ 0 _ _ (gd_ct ⟨by omega, by omega⟩ _ (by omega)).2 (.inl (ix_tg (k := 4) (by omega)).2.2.1) (by omega) (by rw [h.1]; omega), w ▸ n.2⟩
theorem tab_eq {μ v F x} (r : Reps (lv μ 0) 0 v F) : tabOf 12 pk x ((RH pk).W F) = ⟨2 ^ 12, T (v.getD · 0), port x, pk, LedgerRules.ChainCircuits.QuadByteHash.p12⟩ := by
  refine congrArg (Tab.mk _ · _ _ _) (funext₂ fun n a => UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun z u => ((tb_ofB _ z 64 le_rfl).trans ?_).trans (T_bit (lv 0 0) _ _ n a u).symm))
  rw [decide_eq_true u, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_iff]
  show cd (F (OracleLayers.gath (kap 10 2) ((z + 64 * a) / 2 ^ 5 + 2 ^ 10 * n))) ((z + 64 * a) % 2 ^ 5) = 1 ↔ _
  generalize OracleLayers.gath _ _ = i; have e : eu (tw ((lv 0 0).sy (v.getD · 0) i)) = F i := r i
  obtain ⟨w, -, b, c⟩ := tw_ex (TowerProofs.AgreeCount.cd_ex.choose_spec.1 (F i))
  rw [show (z + 64 * a) % 2 ^ 5 = z % 32 by omega, tw_cg.1 (e.trans ((TowerProofs.AgreeCount.cd_ex.choose_spec.2 _ (e ▸ tw_fix _)).trans c.symm)) _ (Nat.mod_lt _ (by omega))]; exact (b _ (Nat.mod_lt _ (by omega))).symm
def Bad (t : IndexedVerifierText.Text) (A : (ℕ → K) → Prop) (Ψ : (ℕ → K) → List (TowerProofs.Tab (List K)) → Prop) (ε : ℝ) := (hf t).sig.Rb ((hf t).fmt.Bad ε (fun _ => TowerProofs.CellExtract.norm (go t A t.sp 0 []) default) fun _ U a => ∀ σ, HiddenVerifierText.On σ a ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ → Ψ σ U)
theorem bad_le (w : World) (t A Ψ) : Le (fun _ _ E C => ∀ D, Sees bun E C D → Bad t A Ψ (1 / 2 ^ 140) D) (1 / 2 ^ 123) (1 / 2 ^ 244) := have r := zero_le_one.trans BlakeCipher.rho1; have s := stepR (hf t) _ _ (ε := 1 / 2 ^ 140) (by norm_num)
  (w.1 _ _ bun (fun _ => rfl) (Bad t A Ψ _) (fun _ _ => Bad t A Ψ _) _ _ 0 (by positivity) (by positivity) Sig.not_rb_empty s (fun _ _ => s) fun _ _ n => ⟨∅, by simp, fun _ _ => n⟩).mono (fun _ _ _ _ => id) (by norm_num [BlakeCipher.ρ]) (by norm_num [BlakeCipher.ρ])
theorem rec_eq (r) : let c := rc [cc (ServiceTables.sl (r.drop 345) 1 7)] [4, 4] ((r.drop 345).drop 8); ServiceOpening.recOf σ r = (c.1.map fun c => t3 (c.map σ), c.2.map σ) := by rw [ServiceOpening.recOf, cc_eq]; exact rc_eq _ [_] _
def Lq (f : ReadStatement.Cf) (C : Set Call) : Leaf.Calls := fun t l k p q a b => RecursiveGate.gr (cf f) t l k p q a b ∧ ofCu (t, l, k, p, q) ∈ C
section
variable {t : IndexedVerifierText.Text} {A : (ℕ → K) → Prop} (one : σ 168 = 1#64) (w : Wk t σ (fun b => Leaf.BK (Lq f C) (RowChecker.blk σ b)) t.sp [] [])
include one w
theorem runs {B} (l : Sub (Lq f C) B) (a : A σ) : ∃ o, (HiddenVerifierText.On σ o ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ) ∧ Ex B (hf t) (go t A t.sp 0 []) (hf t).fd [] [] o :=
  go_ex l one a _ [] [] _ _ nofun w.1 w.2.1 w.2.2 nofun nofun nofun
/-- off the bad event, what is sound holds of the trees under σ's own steps -/
theorem known {D : Finset _} {Ψ ε} (fn : ∀ z c c', (z, c) ∈ D → (z, c') ∈ D → c = c') (l : Sub (Lq f C) (prim (· ∈ D))) (a : A σ) (s : Sound t A Ψ ε) (n : ¬ Bad t A Ψ ε D) :
    Ψ σ (((rb t.sp []).map (·.map (zin σ))).mapIdx ((hf t).fmt.tab (· ∈ D) ())) := by
  obtain ⟨o, p, e⟩ := runs one w l a; obtain ⟨tr, e⟩ := e.acc fn [] default rfl rfl fun _ => .start
  exact pin one fn l w (L := []) e p.1 rfl rfl ▸ (hf t).fmt.readout (fun _ _ => id) n (norm_safe _ s) e σ p
/-- step n is a call of C with its tag; its digest keys step n + 1 -/
theorem steps {n} (l : n + 1 < t.sp.length) : let bs := t.sp.map (·.b); let U := fun n => cal (RowChecker.blk σ (bs.getD n 0)); (U n ∈ C ∧ (U (n + 1)).k = (f (U n)).1) ∧ (f (U n)).1 = ofD (Leaf.d4 σ (256 * bs.getD n 0 + 184)) ∧
    zc (U n) = zin σ (bs.getD n 0) ∧ HF.St (zc (U n)) n := by
  obtain ⟨⟨a, b, c⟩, d⟩ := w.at one (List.getElem?_eq_getElem (show n < _ by omega))
  replace d := d _ (List.getElem?_eq_getElem l); simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_eq_getElem (Nat.lt_of_succ_lt l), Option.map_some, Option.getD_some]
  generalize t.sp[n] = s, t.sp[n + 1] = y at *
  simp only [HiddenVerifierText.call, List.forall_mem_cons, HiddenVerifierText.cst_ok one, List.length_nil, zero_add] at a c
  have g : (σ (256 * s.b + 167)).getLsbD 56 = true ∧ σ (256 * s.b + 167) &&& 0xff000000ff = 0x1b00000040 := by rw [a.2.1]; cases s.hi <;> decide
  obtain ⟨_, ⟨p, q⟩, -⟩ := b.1 g.1; have p := congrArg (ofD ·.1) p
  have z : zc (cal (RowChecker.blk σ s.b)) = zin σ s.b := congrArg (fun x => Rows.In.mk _ ⟨_, _, _, x⟩ _ _) g.2
  exact ⟨⟨q, (congrArg eW.symm d).trans p.symm⟩, p, z, z ▸ ⟨⟨congrArg cT a.1, (ix_tg (by omega)).2.2.2⟩, by omega⟩⟩
end
theorem tx_f : let t := text (SP pk); t.mc = 247 ∧ t.jm = 6 ∧ t.dp = t0.dp ∧ t.nc = t0.nc ∧ t.nw = t0.nw ∧ t.rows = [] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
attribute [local irreducible] text zs IndexedVerifierText.go okS checkAsk ServiceOpening.okH ServiceOmPolys.omOk ServicePolyTest.omOk walk
local notation "τ" => text (SP pk)
local notation "bs" => List.map (fun x => IndexedVerifierText.Sp.b x) (IndexedVerifierText.Text.sp τ)
theorem flds {X : Tx} {a b c d e f g} (h : X = ⟨a, b, c, d, e, f, g⟩) : X.ok = a ∧ X.kind = b ∧ X.rq = c ∧ X.bl = d ∧ X.zs = e ∧ X.ds = f ∧ X.cx = g := h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem tx_sp : type_of% (flds (tx.eq_1 pk)) := flds (tx.eq_1 pk)
attribute [local irreducible] tx
theorem ar_iff : (∀ c, ∀ v ∈ (tx pk).zs.ev ⟨σ, c, fun _ _ => []⟩, v = 0) ↔ Ar (SP pk) σ := by simp only [tx_sp.2.2.2.2.1, GenericNodeText.ev_tup, List.forall_mem_map, List.forall_mem_flatMap, Ar, ServiceTables.inp]
theorem ok_sp (h : (tx pk).fit = true) : let c := rc [cc (ServiceTables.sl ((ServiceTables.rounds (τ).sp []).drop 345) 1 7)] [4, 4] (((ServiceTables.rounds (τ).sp []).drop 345).drop 8); (okAll (chid pk) = true ∧ ServiceOmPolys.omOk (SP pk) = true) ∧ (walk τ (τ).sp [] []).2.2 = true ∧
    rb (τ).sp [] = cl.map (fun c => (List.range c.1).map fun i => (bs).getD (c.2 + 1 - c.1 + i) 0) ∧ c.1.map List.length = [21, 12, 12] ∧ 3 * (sh 2).k ≤ c.2.length ∧ ∀ c ∈ cl, c.2 + 1 < (τ).sp.length := by
  have := (fit_sp h).1; simp only [tx_sp.1, Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨⟨Bool.and_eq_true_iff.2 this.1.1.1, (ServicePolyTest.omOk_eq _).symm.trans this.1.1.2⟩, this.1.2, this.2⟩
variable (h : Chk (tx pk) f σ) (m : ∀ u ∈ (tx pk).calls σ, u ∈ C)
include h m
theorem wk : Wk τ σ (fun b => Leaf.BK (Lq f C) (RowChecker.blk σ b)) (τ).sp [] [] := ⟨tx_sp.2.2.1 ▸ h.2.2.1, tx_sp.2.2.2.1 ▸ fun b u => have := bk_iff.1 (h.2.2.2.1 b u)
  ⟨fun o => (this.1 o).imp fun _ y => ⟨⟨y.1, m _ (List.mem_map_of_mem (List.mem_filter.2 ⟨u, o⟩))⟩, y.2⟩, this.2⟩, (ok_sp h.1).2.1⟩
theorem mask : (σ 247).toNat < 2 ^ 6 := by
  obtain ⟨_, ⟨-, a, -⟩, -⟩ := runs h.2.1 (wk h m) (A := fun _ => True) (B := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) trivial
  rw [tx_f.1, tx_f.2.1] at a; refine Nat.lt_pow_two_of_testBit _ fun j v => ?_
  by_cases c : j < 64; swap; exact BitVec.getLsbD_of_ge _ _ (by omega)
  have := congrArg (·.getLsbD j) a; simp only [BitVec.getLsbD_and, (by decide +kernel : ∀ j < 64, 6 ≤ j → (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 6)).getLsbD j = true) j c v, Bool.and_true, BitVec.getLsbD_zero] at this; exact this
omit h m
variable (pk) in
def Fits (V : Validator) : Prop := ∀ μ < 2 ^ 6, ∀ z : Shown, z.kind = ReadStatement.kd (192 + μ) → V.code z.kind = code (lv μ) ∧ V.pass z = pass (lv μ) z ∧ ∀ fl y v, V.sat fl ⟨y, z.kind, v⟩ ↔ ∀ r ∈ rows pk, r (asg y v (ins pk v)) = 0
theorem sig_pt (y : Item) {j} (l : j < 55) : sig (y.getD · 0) (193 + j) = (y.getD (43 + j) 0).toBitVec := by interval_cases j <;> rfl
/-- the parent's rows give an accepted item, on the parent's calls -/
theorem acc_of (e : RealEq) (o : (tx pk).fit = true) {T cap find pv m p L w} (c : checkAsk (SP pk) T cap find pv m p L = true) (t : Tb Leaf.RealLg T cap w) (u : ∀ j < cap, (w (256 * j + 167)).getLsbD 56 → cal (RowChecker.blk w j) ∈ C)
    (b : ∀ j < 8, (w ∘ m.c) (204 + 6 * j) = 0 ∨ (w ∘ m.c) (204 + 6 * j) = 1) (n) : ∃ z, On real C ((tx pk).acc · (InnerProofs.item n (w ∘ m.c)) = some z) ∧ (∃ d l, z.ds = d :: l ∧ ∃ u ∈ C, u.k = d) ∧ ∃ μ < 2 ^ 6, z.kind = ReadStatement.kd (192 + μ) := by
  obtain ⟨h, -, a⟩ := checkAsk_sound c
  simp only [IndexedVerifierText.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_map, ← tx_sp.2.2.1, ← tx_sp.2.2.2.1] at h
  have l : ∀ x, lcv w (m.l x) = lcv (w ∘ m.c) x := fun x => by induction x with | nil => rfl | cons _ _ ih => exact congrArg (fadd _) ih
  have r : ∀ r, (∀ x ∈ parts (m.r r), T[find x]? = some x) → r.Holds (w ∘ m.c) := fun r a => by
    have := (parts_iff w _).1 fun x u => t.2.2 x (Array.mem_of_getElem? (a x u))
    rwa [RowChecker.Row.Holds, HiddenVerifierText.Map.r, l, show ∀ p : List (Lc × Lc), dotv w (p.map fun p => (m.l p.1, m.l p.2)) = dotv (w ∘ m.c) p from fun p => by induction p <;> simp [dotv, *]] at this
  have k : ∀ b ∈ (tx pk).bl, ∀ j, 166 ≤ j → j < 193 → RowChecker.blk (w ∘ m.c) b j = RowChecker.blk w (m.b b) j := fun b u j _ c => by
    have := (h.1.2 b u).1; simp only [RowChecker.blk, Function.comp, HiddenVerifierText.Map.c]; rw [if_neg (by omega), if_pos (by omega)]; congr <;> omega
  obtain ⟨x, y⟩ := Chk.cg (X := tx pk) (f := real) («τ» := w ∘ m.c) ⟨o, t.1, fun q u => (holds_toRow q).1 ((RowChecker.holds_norm _ _).2 (r _ (h.2.1 q u))), fun b u => (bk_cg (k b u)).2.trans (bk_iff.2 (have := t.2.1 _ (h.1.2 b u).2
    ⟨fun o => (this.1 o).imp fun _ y => ⟨e ▸ real_graph _ _ _ _ _ _ _ y.1, y.2⟩, this.2⟩)), ar_iff.2 (a w t.1 t.2.2).1, b⟩ fun _ => sig_item (n := n)
  have s : ∀ v ∈ (tx pk).calls (w ∘ m.c), v ∈ C := List.forall_mem_map.2 fun b q => have q := List.mem_filter.1 q
    (bk_cg (f := real) (k b q.1)).1 ▸ u _ (h.1.2 b q.1).2 ((congrArg (BitVec.getLsbD · 56) (k b q.1 167 (by omega) (by omega))).symm.trans q.2)
  rw [← y] at s; have g := steps x.2.1 (wk x s) ((ok_sp o).2.2.2.2.2 _ (.head _))
  exact ⟨_, on_iff.2 ⟨acc_iff.2 ⟨x, rfl⟩, s⟩, ⟨_, _, congrArg (List.map _) tx_sp.2.2.2.2.2.1, _, (steps x.2.1 (wk x s) (((ok_sp o).2.2.2.2.2 _ (.tail _ (.head _))).trans' (by omega))).1.1, g.1.2.trans g.2.1⟩, _, mask x s, by rw [Tx.out, tx_sp.2.1]⟩
theorem few (μ) {l} (a : l < 3) : let L := lv μ l; (L.n ≤ 2 ^ 26 ∧ L.w * L.k ≤ 2 ^ 30 ∧ L.w ≤ 2 ^ 12) ∧ (L.n : ℤ) * (L.a - (L.k - 1 : ℕ)) < ((99 : ℕ) + 1) * (L.a ^ 2 - L.n * (L.k - 1 : ℕ)) := by
  unfold lv; dsimp only; revert l; decide +kernel
end ReadStatement.ServiceProof
