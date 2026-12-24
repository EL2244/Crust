import PaidTheft.UsedAccepted
import PaidTheft.PaidTheftCase
/-! The closed statement: a case of thief_bytes in which the named note of a secret key is spent under its device's approval. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace PaidTheft
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit (un w6 port port_w6 k0 w64 Dev zs zs_len rd_zero six Same same good good_half acc_zero one one' tie0 fwd past_len)
open PayingToy (Led)
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open PayingToy (Victim)
open LoggedLedger.Theft
open GroupKit (mv_sealed)
/-- The parties see the device's word, run p, ask the device for one approval, which it does not refuse, rebuild its record x from the answer, run q and output.
The only approval in a marked block is x. The payment spends note; the policy filed has the device's word as its one key and holds note.
Against the real device, V ends on the mint and the real payment, with note and policy named and that one request in the log, but for chance 2^-8. -/
def Spends (a : Case) : Prop := ∀ o, (∀ id, (a.T o).appr id → a.ap id) ∧ (a.T o).G = (side a o).fm ∧ ∃ D : Led (side a o), D.Real ∧
  ∃ (r : (side a o).par.Req) (note : (side a o).par.Opening) (file : Wd 48 → (side a o).par.File), r.sd = D.f.sd ∧
    (Shows D.f 0 note ∧ 0 < note.v ∧ (minted (P := (side a o).par) 0 D.mint).map (·.cm) = [note.cm]) ∧
    (∀ Y, (file Y).t = 1 ∧ (file Y).N = 1 ∧ (file Y).Y 0 = Y ∧ (file Y).raw 0 = none ∧ (file Y).kd = note.kd) ∧
    (∀ Ys, ∃ (p : Wp (a.G o).W (a.G o).A (bytes a.C).Rec) (e : ((a.X o).Pv Ys).Req) (nv q out idle : _), a.t o Ys = .use p e nv q out idle ∧
      ((a.X o).who Ys e).2 = r ∧ ((a.G o).full (((a.X o).Pv Ys).x e) ∧ (a.G o).need (((a.X o).Pv Ys).x e) = []) ∧ (∀ b ∈ idle.sealed, b.ents = []) ∧
      ∀ g x, ∀ b ∈ (out g x).sealed, ∀ z ∈ b.shown, (a.T o).appr z.1.rc.id → z.1.rc = x) ∧
    1 - 1 / 2 ^ 8 ≤ (a.W o).Pr (Spent D r note file)
namespace Used
section
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) {r : NRow} (k : r.Holds) (K0 : r.K = 0) (V : Side K) {ek} (rd : Wd 48 ≃ (Fin 3 → K)) (hrd : V.rd = rd)
  (dv : ∀ a, Dev T {V with hm := a} ek) (D : ∀ a, Led {V with hm := a}) (A : ∀ a, Victim (D a)) {w : CRow} (row : w ∈ trows)
noncomputable def env (a : Hm K) : Env (Hs V) {V with hm := a} := ⟨fun h => (h a).1, fun h => (h a).2, (D a).q, fun a => ((D a).x, (D a).w), hash2 V.H⟩
theorem fits (a) : Fits (env V D a) (A a) fun Y a => ((D a).x, (A a).w Y) := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
noncomputable def cast (G : ∀ a, Spec (sys T (env V D a) r)) : Cast :=
  { C := car T (Hs V), E := E, B := B, Gc := Gc, Gs := Gs, Cs := Cs, Sp := Sp, A := Tg, K := Fin 32, K' := Fin 32, K4 := K', K1 := K1, Cp := Fin 4
    Bs := K', Ks := K, Kt := K, Yy := ι, J := Fin 128, Bk := K, Ω := Hm K, Us := Unit, p := T.p, σ := T.σ, Z := T.Z, P := T.Pk, F := T.Fk
    wit := fun k z => (fun a => ((D a).x, (D a).w), k, z), ν := .uniform _, rd := rd, R := fun a => kit T (env V D a) r
    R0 := fun a => framed {kit T (env V D a) r with h := hB T.sy T.P.p} (std T (Hs V)).w, D := std T (Hs V), Q := fun a => Q T (Hs V) {V with hm := a}
    U := fun a => press T (env V D a) r (hd0 (env V D a) (D a)) ⟨zero 112, zero_len _⟩, V0 := V, hm := fun a => a, T := fun a => setup r (dv a) (fits V D A a) hrd
    unif := unif_of_pr uniform_P, hU := by simp, δ := fun a => (D a).δ, n := fun _ => 2 ^ 101, m := fun _ => 2 ^ 101, Zs := blocks T.P.p
    Ys := fun a => bytesB T.sy T.P.p (std T (Hs V)) {kit T (env V D a) r with h := hB T.sy T.P.p} rfl, r := r, kit := k, K0 := K0, π := fun _ _ _ => 0, ap := (· = false)
    built := fun a => built T (env V D a) r k _, G := G, c := (0 : ℕ), w := w, row := row, d0 := fun a => (g0 T (env V D a) r (D a), eta T (env V D a) r (D a))
    b0 := fun _ => b1 T (Hs V), o0 := fun a => o0 T (env V D a) r (A a) }
section
variable {G : ∀ a, Spec (sys T (env V D a) r)} (Θ : ∀ a, Closer K' K K ι (Fin 128) (Z r (dv a) (fits V D A a)) (G a) K)
  (p : ∀ a, Wd 48 → Wp (G a).W (G a).A (sys T (env V D a) r).Rec) (q : ∀ a, (sys T (env V D a) r).Rec → (sys T (env V D a) r).Rec → Wp (G a).W (G a).A Unit)
  (cs : ∀ a Ys, (prog r (dv a) (fits V D A a) hrd (p a) (q a) Ys).Costs (2 ^ 101) (2 ^ 101))
  (hdec : ∀ a τ y v, (Θ a).dec τ ((Θ a).key y) v = dc T (env V D a) r (D a) y) (off : ∀ a w, (p a w).Within ((G a).Off (0 : ℕ)) (2 ^ 60))
theorem whole (a Ys) : (prog r (dv a) (fits V D A a) hrd (p a) (q a) Ys).All (Z r (dv a) (fits V D A a)).Whole1 :=
  Pw.lift_all (A := fun _ => True) (fun g _ x => by
    cases x with
    | none => exact whole1 r (dv a) (fits V D A a)
    | some x => exact Pw.Quiet.all (by rintro _ ⟨_, _, -, rfl⟩; exact whole1 r (dv a) (fits V D A a)) _ (Pw.rest_quiet _ _ _ _ _ g x)) _ (Wp.outs_top _)
noncomputable def crew : Crew := ⟨cast T k K0 V rd hrd dv D A row G, Θ, fun a => prog r (dv a) (fits V D A a) hrd (p a) (q a), cs, fun _ => rfl, whole T V rd hrd dv D A p q⟩
local notation "c" => crew T k K0 V rd hrd dv D A row Θ p q cs
include off
theorem h1 {n : ℕ} (lo : 2 * 2 ^ 101 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a) : ((c).L a).flat.Fix (2 ^ 101) n x y := fix r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a) (off a) _ lo hx hy
theorem h5 (a) : ((c).W a).world.salts ≤ 0 ∧ ((c).W a).world.words ≤ 0 ∧ ∀ {α : _ → Type} [∀ Ys, Fintype (α Ys)] ν qf,
    ((c).W a).world.Hit (fun Ys => (((c).W a).world.Pv Ys).kl) (fun Ys => (((c).W a).world.Pv Ys).first) ≤ ((c).W a).world.Hit (α := α) ν qf :=
  (by rintro _ rfl; exact gaps r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a) (off a) : ∀ X, X = (Y r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a)).world → X.salts ≤ 0 ∧ X.words ≤ 0 ∧ ∀ {α : _ → Type} [∀ Ys, Fintype (α Ys)] ν qf,
    X.Hit (fun Ys => (X.Pv Ys).kl) (fun Ys => (X.Pv Ys).first) ≤ X.Hit (α := α) ν qf) ((c).W a).world rfl
include hdec
theorem h2 {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y) (a) : ((c).L a).flat.excess t x y ≤ 0 :=
  (by rintro _ rfl _ _; exact no_excess r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a) (hdec a) (off a) ht hx hy :
    ∀ Γ, Γ = gm r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a) → ∀ leaf wh, (Γ.low false leaf wh).flat.excess t x y ≤ 0) ((c).W a).world.game rfl _ _
theorem h3 (a H) : ¬ ((c).W a).world.game.ledgerGame.ShortCol H := no_short r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a) (hdec a) (off a) H
theorem h4 (a H) : ¬ ((c).L a).Split H :=
  (by rintro _ rfl _ _; exact no_split r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a) (hdec a) (off a) :
    ∀ Γ, Γ = gm r (dv a) (fits V D A a) hrd (Θ a) (p a) (q a) (cs a) → ∀ leaf wh H, ¬ (Γ.low false leaf wh).Split H) ((c).W a).world.game rfl _ _ H
noncomputable def theCase (n : ℕ) (lo : 2 ^ 102 ≤ n) (hn : (n : ℝ) ^ 10 ≤ 2 ^ w.bits) : Case :=
  have w0 : ∀ m, 0 < w.W m := fun m => div_pos (wf0 _) (Nat.cast_pos.2 (trows_hold _ row).1.1)
  ⟨c, n, 0, 0, 0, hn, fun _ => (by omega : 2 ^ 101 ≤ 8 * n), h1 T k K0 V rd hrd dv D A row Θ p q cs off (by omega) (w0 60) (w0 62),
    Law.E_le _ (h2 T k K0 V rd hrd dv D A row Θ p q cs hdec off n.cast_nonneg (w0 60) (w0 62)),
    Law.E_le _ fun a => ((Law.P_mono _ (h3 T k K0 V rd hrd dv D A row Θ p q cs hdec off a)).trans (Law.P_false _).le).trans (by positivity),
    Law.E_le _ fun a => ((Law.P_mono _ (h4 T k K0 V rd hrd dv D A row Θ p q cs hdec off a)).trans (Law.P_false _).le).trans (div_nonneg n.cast_nonneg (w0 _).le),
    Law.E_le _ fun a => (h5 T k K0 V rd hrd dv D A row Θ p q cs off a).1, Law.E_le _ fun a => (h5 T k K0 V rd hrd dv D A row Θ p q cs off a).2.1,
    (Law.E_mono _ fun a => (h5 T k K0 V rd hrd dv D A row Θ p q cs off a).2.2 _ _).trans (add_zero _).ge⟩
end
theorem only {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} {N : Env Hd V} {r : NRow} {D : Led V} {A : Victim D} {hy : Wd 48 → Hd} (w g x) :
    ∀ b ∈ (out T N r A w g x (decide (Ok T N r D hy w g x))).sealed, ∀ z ∈ b.shown, z.1.rc.id = false → z.1.rc = x := fun b u z v i => by
  obtain ⟨e, v1, v2⟩ := List.mem_flatMap.1 v
  obtain ⟨t, rfl⟩ := mv_sealed rfl u v1
  rcases List.mem_pair.1 v2 with rfl | rfl
  exacts [(nomatch (of_decide_eq_true t).1.1.1.symm.trans i), rfl]
include k K0 hrd dv A row in
theorem case_met (re : ∀ a, (D a).Real) (n : ℕ) (lo : 2 ^ 102 ≤ n) (hn : (n : ℝ) ^ 10 ≤ 2 ^ w.bits) : ∃ a : Case, a.w = w ∧ a.Tm = n ∧ a.V0.H = V.H ∧ a.Keyed ∧ Spends a := by
  choose G Θ p q cs hdec off _ ok pr using fun a => met r (dv a) (fits V D A a) (rd := rd) hrd
  exact ⟨theCase T k K0 V rd hrd dv D A row Θ p q cs hdec off n lo hn, rfl, rfl, rfl,
    ⟨Fintype.card_unit, fun _ _ => ⟨(), trivial⟩, ⟨true, nofun, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩, fun a => ⟨fun _ => id, rfl, D a, re a, (A a).r, (A a).note, (A a).file,
      (A a).sd, (A a).spent, (A a).held, fun Ys => ⟨_, _, _, _, _, _, rfl, rfl, ok a _,
        fun b u => List.eq_nil_iff_forall_not_mem.2 fun y v => (nomatch (mv_sealed rfl u v).1), only (Ys ())⟩, pr a⟩⟩
end
end Used
/-- **All premises of thief_bytes hold together with the named note spent under the device's approval**, at every row and every T from 2^102 to the row's bound. -/
theorem thief_spends {w : CRow} (row : w ∈ trows) (n : ℕ) (lo : 2 ^ 102 ≤ n) (hn : (n : ℝ) ^ 10 ≤ 2 ^ w.bits) :
    ∃ a : Case, a.w = w ∧ a.Tm = n ∧ a.V0.H = PayingToy.toyH ∧ a.Keyed ∧ Spends a := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, -, -, -, dj, -⟩ := full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  let l : Hm K → PayingToy.Lnk K := fun a => ⟨fun k => T.Pk.fn (ek k), fun z => rd.symm (T.Fk.fn (ek z)), rd, a, k0, k0⟩
  exact Used.case_met T n0_60_1a_ok rfl (PayingToy.side PayingToy.toyH (l 0)) (ek := ek) rd rfl (fun _ => ⟨fun _ => rfl, fun _ => rd.apply_symm_apply _, dj⟩)
    (fun a => PayingToy.led (PayingToy.good (l a)) 0) (fun a => PayingToy.victim (l a) 0) row (fun a => PayingToy.led_real (PayingToy.good (l a)) 0) n lo hn
/-- The instance at the figure of 114 bits: T = 2^114, probability 1/2. -/
theorem spent_114 : ∃ a : Case, a.Tm = 2 ^ 114 ∧ a.w.level = 1 / 2 ∧ a.Keyed ∧ Spends a := by
  obtain ⟨a, e, t, -, s⟩ := thief_spends (.head _) (2 ^ 114) (by norm_num) (by
    rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact ⟨a, t, e ▸ rfl, s⟩
end PaidTheft
#print axioms PaidTheft.thief_spends
#print axioms PaidTheft.spent_114
