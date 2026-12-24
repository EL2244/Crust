import TowerBytes.TwoLaneImageTest
import TowerProofs.QuantumDecodeSteps
/-! Step G on bytes for all images: every file that passes the test, opened by calls of G itself. One event; classical and quantum parties. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.ByteImages.FTwoLanes
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL Im
variable (σ τ ρ : Type)
def Adm (m : ByteArray) (z : ListProofImage.Ad σ × (ℕ → AdF)) : Prop := ∃ (aL : ℕ → AdL τ ρ) (row pin : _), (opn m).ok z.1 z.2 aL row pin = true
theorem gd_fd (I : Im) (tv i) : (I.gd tv i).fd = I.fd := by unfold Im.gd; dsimp only; split_ifs <;> rfl
/-- the admissible images -/
@[reducible] noncomputable def all : Fam where
  ι := {m : ByteArray // m.size < 2 ^ 64 ∧ ∃ z, Adm σ τ ρ m z}
  m := (·.1)
  inj := Subtype.val_injective
  sz i := i.2.1
  t i := (opn i.1).tLanes i.2.2.choose.1 i.2.2.choose.2
  s i := (opn i.1).gs i.2.2.choose.1 i.2.2.choose.2
  ok i := have ⟨_, _, _, o⟩ := i.2.2.choose_spec; (ok_all o).2.2
  one _ _ _ := (gd_fd ..).trans (gd_fd ..).symm
/-- open m by calls, then the check under the digest so found -/
def chkAt (m : ByteArray) (ptr : Tm → ℕ) (pa : Array Q → ℕ) (e : Ob) : P := let I := opn m; let p := I.pre ptr pa; fdP m fun d => I.chk (fun i => let q := p i; ({ q.1 with fd := d }, q.2)) e
def DownA (D : TShort.LgShort) : Prop := ∀ (i : (all σ τ ρ).ι) ptr pa e, (chkAt i.1 ptr pa e).Runs (GSeal.prim (· ∈ D)) true → ∃ x : ((all σ τ ρ).t i).St, (x.i.1, x.nt, x.L) = (e.1, e.2.1, e.2.2.1) ∧ (all σ τ ρ).Got D ⟨i, x⟩
variable {σ τ ρ}
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch checkRef GSeal.ImagePinning.gd Im.gd GSeal.ImagePinning.d32 cps W.pw tabP tabN Im.em wire in
theorem chk_at {I : Im} {a : ListProofImage.Ad σ} {f ptr pa d} (o : renOk a.VT (a.μ 0) I.R.P = true) {B e c} (h : (I.chk (fun i => let q := I.pre ptr pa i; ({ q.1 with fd := d }, q.2)) e).Runs B true) : let t := I.tLanes a f
    ∃ x : t.St, (x.i.1, x.nt, x.L) = (e.1, e.2.1, e.2.2.1) ∧ (t.gd x.i).adm x.n x.L ∧ ∃ ρ, ∀ {γ : Type} (p : IOP _ _ _ γ) y, (cx0 1024 (t.gd x.i).tv ρ (t.Nq.stm x)).Run p ((t.gd x.i).ref ()) y → GSeal.Top B (t.Nq.at c d) x p y := by
  obtain ⟨v, w⟩ := tv_ren (t := (I.t0 a f).toNt) (fun _ => rfl) o
  unfold Im.pre at h; rw [v] at h
  obtain ⟨u, h⟩ := gd_ok h
  let x : (I.tLanes a f).St := ⟨⟨e.1, u.1⟩, GSeal.ImagePinning.d32 e.2.2.2 0, _, _, _, u.2.1⟩
  refine ⟨x, rfl, u.2.2.1, checkRef_ok (N := (I.tLanes a f).Nq.at c d) (x := x) (fun _ r => ?_) h⟩
  dsimp only at r; split at r; swap; exact test_ok (lift_ok _) r
  exact (show (I.gd (I.t0 a f).tv e.1).tv = (I.t0 a f).tv by unfold Im.gd; dsimp only; split_ifs <;> first | rfl | tauto).symm ▸ test_ok w r
attribute [local irreducible] opn tLanes gs Im.chk Im.pre in
theorem downA {D} (k : (all σ τ ρ).Know D) : DownA σ τ ρ D := fun i _ _ _ => have ⟨_, _, _, o⟩ := i.2.2.choose_spec; k i _ _ fun _ => chk_at (c := (all σ τ ρ).M.cv i) (ok_all o).2.1
theorem finIdeal : (∀ (β : Type) (Q : ℕ) (A : OP _ _ β), (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ DownA σ τ ρ (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
    ∀ (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] (T : ℕ), QG Hs T (¬ DownA σ τ ρ ·) (8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256)) :=
  ⟨fun _ _ A a => (Ideal.Pr_mono _ fun _ => mt downA).trans (Fam.stepG _ A a), fun _ _ _ _ => Fam.qg _ fun _ => mt downA⟩
/-- under a function G this is the pinned check -/
theorem chkAt_run {m ptr pa e} (h : (chkAt m ptr pa e).run gB = true) : ((opn m).chk ((opn m).pre ptr pa) e).run gB = true := by
  unfold chkAt at h; dsimp only at h
  have := fdP_run h
  have u : ∀ i, ((opn m).pre ptr pa i).1.fd = fdOf gB m := fun i => gd_fd (opn m) _ i
  generalize (opn m).pre ptr pa = p at *
  exact (show (fun i => (({ (p i).1 with fd := fdOf gB m } : GD 1), (p i).2)) = p from funext fun i => by rw [← u i]) ▸ this
#print axioms finIdeal
#print axioms chkAt_run
end TowerProofs.ByteImages.FTwoLanes
