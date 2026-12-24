import LedgerRules.VerifierAssembly
import LedgerRules.ChildOpeningOracle
import LedgerRules.BuiltFieldGen
import LedgerRules.TiesValues
/-! Extraction for the history proof (the child) at its fixed format: a witness of the value circuit V yields a table in the child's relation. -/
namespace CompiledCircuits.HiddenChild
open TowerField TowerProofs Finset Classical LedgerRules.ChainCircuits.ChildWeights
open TowerProofs.HiddenFolds (ek cd s0 s1 s2)
open CompiledCircuits.MaskedVerifierText (Tb Hy)
variable (pk : LedgerRules.ChainCircuits.W4)
def chid : List ℕ := [pk.a.toNat, pk.b.toNat, pk.c.toNat, pk.d.toNat]
abbrev SP := pinned (chid pk)
/-- the log is a function; every witness of V's table has a table f near the first tree of ITS accepted run, with the relation on the port words x -/
def DownC (T : Array RowChecker.Row) (cap : ℕ) (m : HiddenVerifierText.Map) (pv : List ℕ) (D : Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell)) : Prop := let B := TowerProofs.ChildLayoutSteps.prim (· ∈ D); let t := text (SP pk); (∀ z y y', B (z, y) → B (z, y') → y = y') ∧
  ∀ w, Tb (Hy B) T cap w → pv.map w = shown (SP pk) (w ∘ m.c) ∧ ∃ tr a x f, (MaskedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.ChildLayoutSteps.norm (MaskedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On (w ∘ m.c) a ∧ (∀ j < 55, w (m.c (193 + j)) = x.getD j 0) ∧
    (∃ u ∈ ((MaskedVerifierText.hf t).fmt.tabs (· ∈ D) () tr)[0]?, (MaskedVerifierText.L0 s0 64 8 54 x).Cand HiddenFolds.ptE 7 ((MaskedVerifierText.L0 s0 64 8 54 x).orc [u] 0) f) ∧ ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 14 pk x ((RH pk).W f)).Holds)
variable {pk} (k : okAll (chid pk) = true) (o : OmPolyForm.omOk (SP pk) = true)
attribute [local irreducible] text zs MaskedVerifierText.go okS checkAsk MaskedVerifierText.check ChildOpening.okH OmPolyForm.omOk
include k o
theorem fol {σ} (a : Ar (SP pk) σ) : let t := text (SP pk); (∀ j < 55, σ (193 + j) = ((pc t).map σ).getD j 0) ∧ (σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 → MaskedVerifierText.Rn t σ (· = (pc t).map σ) t.sp 0 [] (MaskedVerifierText.VH (RH pk) [s1, s2] s0 64 8 54)) :=
  have k := Bool.and_eq_true_iff.1 k; follows (num HiddenChild.gen (.inr rfl)) k.1 (fun ρ => ⟨ht_ok HiddenChild.gen pk, ho pk o, ChildOpening.hq k.2⟩) σ fun x m => ev_zero (a _ x m)
/-- Follows holds for the text of SP pk: its arithmetic rows make the oracle proof accept on its words -/
theorem h2 : MaskedVerifierText.Follows (pc (text (SP pk))) (text (SP pk)) (Ar (SP pk)) (MaskedVerifierText.VH (RH pk) [s1, s2] s0 64 8 54) := fun _ a => (fol k o a).2
omit o in
theorem mi8 : (text (SP pk)).mi < 8 := by have := (Bool.and_eq_true_iff.1 k).1; unfold okS at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; unfold SP; omega
/-- no hash in it: every round errs at most 2^-160 -/
theorem child_sound (mca : ∀ u ∈ [s0, s1, s2], HiddenFolds.MCA HiddenFolds.ptE (u.t * 2 ^ u.d) u.k u.a u.B) : MaskedVerifierText.Sound (text (SP pk)) (Ar (SP pk)) (fun σ U => MaskedVerifierText.Near (RH pk) s0 64 8 54 U ((pc (text (SP pk))).map σ)) (1 / 2 ^ 160) := MaskedVerifierText.link (by positivity) (mi8 k) (φ := fun σ x => x = (pc (text (SP pk))).map σ)
    (Φ := MaskedVerifierText.Near (RH pk) s0 64 8 54) (fun _ _ x σ y => by obtain ⟨_, rfl, b⟩ := x σ y.1 y.2; exact b) _ _ _ _ _ _ fun σ _ y => ⟨MaskedVerifierText.VH_safe 64 8 54 (num HiddenChild.gen (.inr rfl)) ⟨rfl, rfl, (by decide : 14 ≤ 20)⟩ HiddenFolds.hcChild mca, h2 k o σ y.2 y.1⟩
/-- one event for all files -/
theorem child_all (mca : ∀ u ∈ [s0, s1, s2], HiddenFolds.MCA HiddenFolds.ptE (u.t * 2 ^ u.d) u.k u.a u.B) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∀ {T cap find pv m p L}, checkAsk (SP pk) T cap find pv m p L = true → DownC pk T cap m pv (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun d T cap find pv m p L h => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => ?_, fun w x => ?_⟩).trans (TowerProofs.ChildLayoutSteps.knowH (N := MaskedVerifierText.hf (text (SP pk))) (child_sound k o mca) (by norm_num) q P hQ)
  · have g := TowerProofs.ChildLayoutSteps.bun.ideal.log_gr ω P ∅ fun _ m => (notMem_empty _ m).elim
    cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := MaskedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨u, z, f, b, r⟩ := r _ y
  exact ⟨e.2, tr, a, _, f, n, y.1, (fol k o e.1).1, ⟨u, z, b⟩, fun be => holds HiddenChild.gen (fun _ _ => HiddenFolds.cd_ex.choose_spec.1 _ _) be r⟩
/-- mca: at the three levels; mca_hcChild proves it -/
theorem child_step (mca : ∀ u ∈ [s0, s1, s2], HiddenFolds.MCA HiddenFolds.ptE (u.t * 2 ^ u.d) u.k u.a u.B) {T cap find pv m p L} (h : checkAsk (SP pk) T cap find pv m p L = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownC pk T cap m pv (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt (· h)).trans (child_all k o mca q P hQ)
omit k o in
/-- at most 99 (4) tables are near one tree -/
theorem list99 (mca : ∀ u ∈ [s0, s1, s2], HiddenFolds.MCA HiddenFolds.ptE (u.t * 2 ^ u.d) u.k u.a u.B) (x u) : ∃ P : Finset (ℕ → FF), #P ≤ rung(99, 4) ∧ ∀ f, f ∈ P ↔ (MaskedVerifierText.L0 s0 64 8 54 x).Cand HiddenFolds.ptE 7 ((MaskedVerifierText.L0 s0 64 8 54 x).orc [u] 0) f :=
  have := HiddenFolds.chain_ok (MaskedVerifierText.rpM 8 (x.getD 54 0)) _ _ (HiddenFolds.dec0 64) HiddenFolds.hcChild.1 mca; HiddenFolds.Lv.list this.2.1 this.1 _ _
omit k o in
/-- below 1 at 1.41 x 2^128 calls (128.49 bits) -/
theorem bitsC : BlakeCipher.ρ * ((141 * 2 ^ 128 / 100 : ℝ) * (1 / 2 ^ 160) + 1 / 2 * (141 * 2 ^ 128 / 100) ^ 2 / 2 ^ 256) < 1 := by norm_num [BlakeCipher.ρ]
#print axioms list99
#print axioms h2
#print axioms child_sound
#print axioms child_all
#print axioms child_step
end CompiledCircuits.HiddenChild
