import PaidTheft.TheftPremises
import Premises.TheftPremisesMet
/-! The closed statement: a case of thief_bytes in which a payment is mined and the device of a secret key answers one request. -/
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
open PayingToy (Ask)
open LoggedLedger.Theft
/-- The ledger's side for the constants o. -/
noncomputable abbrev side (a : Case) (o : a.Ω) : Side a.C.K := {a.V0 with hm := a.hm o}
/-- The parties run a program p that never sees the device or its word, then ask the device for one approval, which it does not refuse, and drop the answer.
So the payment spends their own note under an approval that they make from their own key D.z. The request is on the payment's signed data. No policy is filed.
Against the real device, V ends on the mint and the real payment, with that one request in the log, but for chance 2^-8. -/
def Mines (a : Case) : Prop := ∀ o, (∀ id, (a.T o).appr id → a.ap id) ∧ (a.T o).G = (side a o).fm ∧ ∃ D : Led (side a o), D.Real ∧
  ∃ (r : (side a o).par.Req) (p : Wp (a.G o).W (a.G o).A _) (e : ∀ Ys, ((a.X o).Pv Ys).Req), r.sd = D.f.sd ∧
    (∀ Ys, a.t o Ys = .thenPress p (e Ys) ∧ ((a.X o).who Ys (e Ys)).2 = r ∧ (a.G o).full (((a.X o).Pv Ys).x (e Ys)) ∧ (a.G o).need (((a.X o).Pv Ys).x (e Ys)) = []) ∧
    p.Outs (fun x => x.lg = [] ∧ x.claims = D.claims ∧ x.named = D.named ∧ x.files = []) ∧ 1 - 1 / 2 ^ 8 ≤ (a.W o).Pr (Paid D r)
section
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) {r : NRow} (k : r.Holds) (K0 : r.K = 0) (V : Side K) {ek} (rd : Wd 48 ≃ (Fin 3 → K)) (hrd : V.rd = rd)
  (dv : ∀ a, Dev T {V with hm := a} ek) (D : ∀ a, Led {V with hm := a}) (A : ∀ a, Ask (D a)) {w : CRow} (row : w ∈ trows)
/-- A header holds a statement and a witness for each value of the constants. -/
def Hs := ∀ a : Hm K, (Side.par {V with hm := a}).Stmt × (Side.par {V with hm := a}).Wit
noncomputable def env (a : Hm K) : Env (Hs V) {V with hm := a} := ⟨fun h => (h a).1, fun h => (h a).2, (D a).q, fun a => ((D a).x, (D a).w),
  hash V.H (pc0 T (D a)).1 (w6 (six _ (D a).x 0 (D a).w)).1 ((Side.par {V with hm := a}).tid (D a).x.f.sd).1⟩
theorem fits (a) : Fits T (env T V D a) (D a) := ⟨rfl, rfl, rfl⟩
noncomputable def cast (G : ∀ a, Spec (sys T (env T V D a) r)) : Cast :=
  { C := car T (Hs V), E := E, B := B, Gc := Gc, Gs := Gs, Cs := Cs, Sp := Sp, A := Tg, K := Fin 32, K' := Fin 32, K4 := K', K1 := K1, Cp := Fin 4
    Bs := K', Ks := K, Kt := K, Yy := ι, J := Fin 128, Bk := K, Ω := Hm K, Us := Unit, p := T.p, σ := T.σ, Z := T.Z, P := T.Pk, F := T.Fk
    wit := fun k z => (fun a => ((D a).x, (D a).w), k, z), ν := .uniform _, rd := rd, R := fun a => kit T (env T V D a) r
    R0 := fun a => framed {kit T (env T V D a) r with h := hB T.sy T.P.p} (std T (Hs V)).w, D := std T (Hs V), Q := fun a => Q T (Hs V) {V with hm := a}
    U := fun a => press T (env T V D a) r (hd0 (env T V D a) (D a)) ⟨zero 112, zero_len _⟩, V0 := V, hm := fun a => a, T := fun a => setup r (dv a) (A a) (fits T V D a) hrd
    unif := unif_of_pr uniform_P, hU := by simp, δ := fun a => (D a).δ, n := fun _ => 2 ^ 101 + 8, m := fun _ => 2 ^ 102 + 4, Zs := blocks T.P.p
    Ys := fun a => bytesB T.sy T.P.p (std T (Hs V)) {kit T (env T V D a) r with h := hB T.sy T.P.p} rfl, r := r, kit := k, K0 := K0, π := fun _ _ _ => 0, ap := (· = false)
    built := fun a => built T (env T V D a) r k _, G := G, c := (0 : ℕ), w := w, row := row, d0 := fun a => (g0 T (env T V D a) r (D a), eta T (env T V D a) r (D a))
    b0 := fun _ => b1 T (Hs V), o0 := fun a => o0 T (env T V D a) r (A a) }
section
variable {G : ∀ a, Spec (sys T (env T V D a) r)} (Θ : ∀ a, Closer K' K K ι (Fin 128) (Z r (dv a) (fits T V D a)) (G a) K)
  (p : ∀ a, Wp (G a).W (G a).A (Out (F T (env T V D a) r) (Side.par {V with hm := a})))
  (cs : ∀ a Ys, (Pw.thenPress (P := (X r (dv a) (A a) (fits T V D a) hrd).Pv Ys) (p a) ⟨(), trivial⟩).Costs (2 ^ 101 + 8) (2 ^ 102 + 4))
  (hdec : ∀ a τ y v, (Θ a).dec τ ((Θ a).key y) v = dc (env T V D a) r (D a) (dv a) y) (off : ∀ a, (p a).Within ((G a).Off (0 : ℕ)) (2 ^ 101))
  (sh : ∀ a, (p a).Outs fun o => ∃ g u mo, (mo = true → (lp T (env T V D a) r (D a)).Gives g ∧ (la (env T V D a) r (D a) (dv a)).Gives u) ∧ o = out T (env T V D a) r (A a) g u mo)
noncomputable def crew : Crew := ⟨cast T k K0 V rd hrd dv D A row G, Θ, fun a _ => .thenPress (p a) ⟨(), trivial⟩, cs, fun _ => rfl,
  fun a _ => Pw.lift_all (by rintro _ ⟨_, _, _, -, rfl⟩ _; exact whole1 r (dv a) (A a) (fits T V D a)) _ (sh a)⟩
local notation "c" => crew T k K0 V rd hrd dv D A row Θ p cs sh
include off
theorem h1 {n : ℕ} (lo : 2 * (2 ^ 101 + 8) ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a) : ((c).L a).flat.Fix (2 ^ 101 + 8) n x y :=
  (Y r (dv a) (A a) (fits T V D a) hrd (Θ a) (p a) (cs a)).late_fix (fun _ => rfl) rfl (off a) (sh a) _ lo hx hy
theorem h5 (a) : ((c).W a).world.salts ≤ 0 ∧ ((c).W a).world.words ≤ 0 ∧ ∀ {α : _ → Type} [∀ Ys, Fintype (α Ys)] ν qf,
    ((c).W a).world.Hit (fun Ys => (((c).W a).world.Pv Ys).kl) (fun Ys => (((c).W a).world.Pv Ys).first) ≤ ((c).W a).world.Hit (α := α) ν qf :=
  Raid.late_gaps ((c).W a) (c0 := (0 : ℕ)) (p := p a) (e := fun _ => ⟨(), trivial⟩) (fun _ => rfl) (fun _ _ => rfl) rfl (off a) (sh a) (by rintro _ ⟨_, _, _, -, rfl⟩; rfl)
include hdec
theorem h2 {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y) (a) : ((c).L a).flat.excess t x y ≤ 0 :=
  (by rintro _ rfl _ _; exact no_excess r (dv a) (A a) (fits T V D a) hrd (Θ a) (p a) (cs a) (hdec a) (off a) (sh a) ht hx hy :
    ∀ Γ, Γ = gm r (dv a) (A a) (fits T V D a) hrd (Θ a) (p a) (cs a) → ∀ leaf wh, (Γ.low false leaf wh).flat.excess t x y ≤ 0) ((c).W a).world.game rfl _ _
theorem h3 (a H) : ¬ ((c).W a).world.game.ledgerGame.ShortCol H := no_short r (dv a) (A a) (fits T V D a) hrd (Θ a) (p a) (cs a) (hdec a) (off a) (sh a) H
theorem h4 (a H) : ¬ ((c).L a).Split H :=
  (by rintro _ rfl _ _; exact no_split r (dv a) (A a) (fits T V D a) hrd (Θ a) (p a) (cs a) (hdec a) (off a) (sh a) :
    ∀ Γ, Γ = gm r (dv a) (A a) (fits T V D a) hrd (Θ a) (p a) (cs a) → ∀ leaf wh H, ¬ (Γ.low false leaf wh).Split H) ((c).W a).world.game rfl _ _ H
noncomputable def theCase (n : ℕ) (lo : 2 ^ 103 ≤ n) (hn : (n : ℝ) ^ 10 ≤ 2 ^ w.bits) : Case :=
  have w0 : ∀ m, 0 < w.W m := fun m => div_pos (wf0 _) (Nat.cast_pos.2 (trows_hold _ row).1.1)
  ⟨c, n, 0, 0, 0, hn, fun _ => (by omega : 2 ^ 102 + 4 ≤ 8 * n), h1 T k K0 V rd hrd dv D A row Θ p cs off sh (by omega) (w0 60) (w0 62),
    Law.E_le _ (h2 T k K0 V rd hrd dv D A row Θ p cs hdec off sh n.cast_nonneg (w0 60) (w0 62)),
    Law.E_le _ fun a => ((Law.P_mono _ (h3 T k K0 V rd hrd dv D A row Θ p cs hdec off sh a)).trans (Law.P_false _).le).trans (by positivity),
    Law.E_le _ fun a => ((Law.P_mono _ (h4 T k K0 V rd hrd dv D A row Θ p cs hdec off sh a)).trans (Law.P_false _).le).trans (div_nonneg n.cast_nonneg (w0 _).le),
    Law.E_le _ fun a => (h5 T k K0 V rd hrd dv D A row Θ p cs off sh a).1, Law.E_le _ fun a => (h5 T k K0 V rd hrd dv D A row Θ p cs off sh a).2.1,
    (Law.E_mono _ fun a => (h5 T k K0 V rd hrd dv D A row Θ p cs off sh a).2.2 _ _).trans (add_zero _).ge⟩
end
include k K0 hrd dv A row in
theorem case_met (re : ∀ a, (D a).Real) (n : ℕ) (lo : 2 ^ 103 ≤ n) (hn : (n : ℝ) ^ 10 ≤ 2 ^ w.bits) : ∃ a : Case, a.w = w ∧ a.Tm = n ∧ a.V0.H = V.H ∧ a.Keyed ∧ Mines a := by
  choose G Θ p cs hdec off sh ok pr using fun a => met r (dv a) (A a) (fits T V D a) (rd := rd) hrd
  refine ⟨theCase T k K0 V rd hrd dv D A row Θ p cs hdec off sh n lo hn, rfl, rfl, rfl,
    ⟨Fintype.card_unit, fun _ _ => ⟨(), trivial⟩, ⟨true, nofun, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩, fun a => ⟨fun _ => id, rfl, D a, re a, (A a).r, p a, fun _ => ⟨(), trivial⟩,
      (A a).sd, fun _ => ⟨rfl, rfl, ok a _⟩, (sh a).imp ?_, pr a⟩⟩
  rintro _ ⟨_, _, _, -, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
end
/-- **All premises of thief_bytes hold together with a payment mined and one approval asked**, at every row and every T from 2^103 to the row's bound. -/
theorem thief_pays {w : CRow} (row : w ∈ trows) (n : ℕ) (lo : 2 ^ 103 ≤ n) (hn : (n : ℝ) ^ 10 ≤ 2 ^ w.bits) :
    ∃ a : Case, a.w = w ∧ a.Tm = n ∧ a.V0.H = PayingToy.toyH ∧ a.Keyed ∧ Mines a := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, -, -, -, dj, -⟩ := full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  let l : Hm K → PayingToy.Lnk K := fun a => ⟨fun k => T.Pk.fn (ek k), fun z => rd.symm (T.Fk.fn (ek z)), rd, a, k0, k0⟩
  exact case_met T n0_60_1a_ok rfl (PayingToy.side PayingToy.toyH (l 0)) (ek := ek) rd rfl (fun _ => ⟨fun _ => rfl, fun _ => rd.apply_symm_apply _, dj⟩)
    (fun a => PayingToy.led (PayingToy.good (l a)) 0) (fun a => PayingToy.ask (PayingToy.good (l a)) 0) row (fun a => PayingToy.led_real (PayingToy.good (l a)) 0) n lo hn
/-- The instance at the figure of 114 bits: T = 2^114, probability 1/2. -/
theorem paid_114 : ∃ a : Case, a.Tm = 2 ^ 114 ∧ a.w.level = 1 / 2 ∧ a.Keyed ∧ Mines a := by
  obtain ⟨a, e, t, -, s⟩ := thief_pays (.head _) (2 ^ 114) (by norm_num) (by
    rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact ⟨a, t, e ▸ rfl, s⟩
end PaidTheft
#print axioms PaidTheft.thief_pays
#print axioms PaidTheft.paid_114
