import TowerZeroKnowledge.ClaimsPhaseProver
import TowerZeroKnowledge.MaskedNodeAborts
import TowerZeroKnowledge.MaskedNodeZk
import TowerZeroKnowledge.NodeHidingConditions
/-! Hiding of the masked node at the built format (mkV, the verifier of safeM that VMX refines): WI, ZK with a simulator that reads the statement only, true coins. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
namespace Mk
open MkT (Col encC ans)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (dX : S → T3 K)
  (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
noncomputable def sv (x D St) (ω : Z.g.Om N (Z.Y N) Fq) := view St (Z.simul N dX x enc Fq Mc Ac JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2))
variable {V Ky O : Type} [Fintype V] [Fintype Ky] [Fintype O] [Nonempty V] [Nonempty Ky] (T : Ky → V → Col Fq)
/-- digests from their marginals, the simulator's view, opened salts conditioned -/
noncomputable def simC (x D) (hs : Fin N.L0.c.n → Col Fq × V → O) (St : Ky → (Fin N.L0.c.n → O) → List (List K) → Cell) :=
  ideal T hs (fun k d v a => a ∈ MkT.pos N (St k d) v) (fun k d => ans N Fq (St k d)) fun k d => Z.sv N dX enc Fq Mc Ac Rc JR p0 x D (St k d)
variable {Z N dX enc Fq Mc Ac Rc JR p0 T}
theorem coset_zk (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1) {ε} (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (hT : DU T)
    (D0 : S → _) (B0 : ∀ x, Z.g.Bd0 N dX (Z.Y N) x Fq p0 (D0 x)) (x : List (Out (Fin N.L0.c.n) V Ky O (Option (List (List K)))) → S) (D : List _ → _) (B : ∀ l, Z.g.Bd N dX Z.Rel (Z.Y N) (x l) Fq p0 (D l))
    (hs : List _ → _) (St : List _ → _) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    |seq (fun l => Z.realC N dX enc Fq Mc Ac Rc JR p0 T (x l) (D l) (hs l) (St l)) m [] φ - seq (fun l => Z.simC N dX enc Fq Mc Ac Rc JR p0 T (x l) (D0 (x l)) (hs l) (St l)) m [] φ| ≤
      √(m * (N.L0.c.n * (Fintype.card O / Fintype.card V)) / 2) := by
  have a := many (fun _ => real_ex ..) (fun _ => ideal_ex ..) (fun l => one_tree (h := hs l) (op := fun k d v a => a ∈ MkT.pos N (St l k d) v) (an := fun k d => ans N Fq (St l k d))
    (vw := fun k d => Z.vw N dX enc Fq Mc Ac Rc JR p0 (x l) (D l) (St l k d)) (sv := fun k d => Z.sv N dX enc Fq Mc Ac Rc JR p0 (x l) (D0 (x l)) (St l k d)) hT (MkG.leaf_unif z m0 g0 (B l)) none
    (fun k d v n => by obtain _ | v := v; exacts [(n rfl).elim, zk z h hd (B l) (B0 _) _ v]) fun k d ω a e => ans_ok z (B l) _ ω a (of_decide_eq_true e)) m φ h0 h1
  rwa [Fintype.card_fin] at a
end Mk
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK un : Msg → ℕ → Q) (enc : List Q → Msg) (pub : Msg → ℕ → ℕ → Q) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : TowerProofs.T2 Q) (D : Pads) (q : Lv) (p : LvC) (adv : ℕ → Bool) (s0 : ℕ)
/-- every honest table has a builder, equal to it off the free words; perfect WI; true coins, any column hashes, built key, n adaptive proofs, released views, and cut traces of aborts;
a simulator that reads the statement only (its table is 0 off the free words): perfect on views, and on true coins -/
def Hides : Prop := let Z := mkV c f P TB D; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))
  let dX := fun x => (kl f).x (pub x); let p0 := brev f.sp s0; let Bd := fun x => Z.g.Bd N dX Z.Rel (Z.Y N) x (fix Q 32) p0
  let Ac := (fun a => 256 * (f.nU - 1) ≤ a ∧ a < 256 * (f.nU - 1) + 192); let Rc := (fun a => 256 * (f.nU - 1) + 192 ≤ a ∧ a < 256 * (f.nU - 1) + 256); let JR := (Ico (128 * (256 * (f.nU - 1) + 192)) (128 * (256 * (f.nU - 1) + 256)))
  let near := fun (W : Z.g.La N (Z.Y N) → ℕ → Q) (g : ℕ → Q) => ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (shS ((kl f).slot P)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b
  let vw := Z.vw N dX enc (fix Q 32) (· < 1024) Ac Rc JR p0; let T := fun β (a : Fin (32 + 1 + 5 - 1) → Q) (s : Fin 5 → Q) => Et β (hank a s); let δ := fun n : ℕ => √(n * (2 ^ (q.lk + lg q.nco) : ℕ) / 2 ^ 385)
  (∀ x g, Z.g.Hon N dX Z.Rel (Z.Y N) x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Bd x W ∧ near W g) ∧
  (∀ x W W', Bd x W → Bd x W' → ∀ St y, pr (vw x W St · = some y) = pr (vw x W' St · = some y)) ∧
  (∀ β (x : List _ → Msg) (W : Bool → List _ → _), (∀ b l, Bd (x l) (W b l)) → ∀ (hs : List _ → _ → _ → Fin (2 ^ 256)) (St : List _ → _) (n : ℕ) φ, (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => Z.realC N dX enc (fix Q 32) (· < 1024) Ac Rc JR p0 (T β) (x l) (W b l) (hs l) (St l)) n [] φ; |re false - re true| ≤ 2 * δ n) ∧
  (∀ β (x : List _ → Msg) (W : Bool → List _ → _), (∀ b l, Bd (x l) (W b l)) → ∀ (hs : List _ → _ → _ → Fin (2 ^ 256)) (St : List _ → _) (n : ℕ) φ, (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => Z.realA N dX enc (fix Q 32) (· < 1024) Ac Rc JR p0 (T β) (x l) (W b l) (hs l) (St l)) n [] φ; |re false - re true| ≤ 2 * δ n) ∧
  ∃ W0 : Msg → _, (∀ x, near (W0 x) 0) ∧ (∀ x W, Bd x W → ∀ St y, pr (vw x W St · = some y) = pr (Z.sv N dX enc (fix Q 32) (· < 1024) Ac Rc JR p0 x (W0 x) St · = some y)) ∧
    ∀ β (x : List _ → Msg) (W : List _ → _), (∀ l, Bd (x l) (W l)) → ∀ (hs : List _ → _ → _ → Fin (2 ^ 256)) (St : List _ → _) (n : ℕ) φ, (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
      |seq (fun l => Z.realC N dX enc (fix Q 32) (· < 1024) Ac Rc JR p0 (T β) (x l) (W l) (hs l) (St l)) n [] φ - seq (fun l => Z.simC N dX enc (fix Q 32) (· < 1024) Ac Rc JR p0 (T β) (x l) (W0 (x l)) (hs l) (St l)) n [] φ| ≤ δ n
variable {c enc f P TB D q p adv s0} {u r v s role prod nx}
theorem bd0M (h : GoodM f P TB D q u r p v s) (m : 4096 ≤ c.n) (k : mzOK f D p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (y : runOK f nx) (x)
    (t : PadCensus.cenB P f.C f.H adv role prod f.sp s0 nx ((iM f D).map D.lw) = true) : let Z := mkV c f P TB D; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))
    ∃ W, Z.g.Bd0 N (fun x => (kl f).x (pub x)) (Z.Y N) x (fix Q 32) (brev f.sp s0) W ∧ ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (0) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (shS ((kl f).slot P)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b := by
  intro Z N
  obtain ⟨_, _, C⟩ := cenM (Z := Z.g) (Rel := Z.Rel) (Y := Z.Y N) (x := x) (pub := pub) (L0 := lvM c un f q p) h.ok.2.1 ⟨rfl, rfl, rfl⟩ ⟨⟨k.1.1, h.num.1, k.1.2.1⟩, by
    have := (h.lv.2.2.2.1.fit m).2.2.2.2.1; rw [h.lv.2.2.2.2.2.1] at this; show 2 * p.k ≤ _; rw [pow_succ]; omega, k.2⟩ (fun V V' e => by
    have a : ∀ s < nx, rd1 f.sp (V 0 3) (some (brev f.sp s)) = rd1 f.sp (V' 0 3) (some (brev f.sp s)) := fun s l => by
      simp only [rd1, TowerProofs.rd, (e 0 (Nat.two_pow_pos _) _ (brev_lt f.sp s)).2 (by rwa [brev_brev (l.trans_le y.1)])]
    have E : (Z.Y N).E V V' := ⟨fun i => a _ (by have := brev_lt (lg f.clm.length) i; have := y.2.1; omega), fun j (l : j < f.fac.length) i => by
      have := y.2.2 _ (List.getElem_mem l); rw [← List.getD_eq_getElem _ 0 l] at this
      show rd1 f.sp _ (if _ then _ else _) = rd1 f.sp _ (if _ then _ else _)
      split_ifs; exacts [a _ (by omega), rfl]⟩
    refine ⟨E, fun R i l => ?_⟩
    rw [← E.1 i, R i l]; refine congrArg _ (congrArg ((clms f TB).tens · 8) (funext fun j => ?_))
    unfold Clms.vec; cases w : (clms f TB).fa i j with
    | none => rfl
    | some n => exact funext (E.2 n (h.ok.2.2.2.2 _ _ _ w).1)) t
  exact MkG.bd0_ex (mz dK un h m k.1) C (f := 0) (fun _ => zero_mem _) fun _ _ => rfl
theorem hides (h : GoodM f P TB D q u r p v s) (m : 4096 ≤ c.n) (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dp : q.lk + lg q.nco ≤ 32) (k : mzOK f D p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (o : rpOK f D)
    (l : ∀ t ∈ D.rl, Leaf f P D (k2M f + t.2.1) (k2M f + t.2.2)) (y : runOK f nx) (t : PadCensus.cenB P f.C f.H adv role prod f.sp s0 nx ((iM f D).map D.lw) = true) : Hides c dK un enc pub f P TB D q p adv s0 := by
  have z := mz dK un h m k.1; have a := mkV_ok dK h m (lvM c un f q p); have H := And.intro a (Mk.yok a (mrp h o l) hd)
  have g0 : ∀ a : Fin (lvM c un f q p).c.n, (lvM c un f q p).c.gen a 0 = 1 := fun a => (if_pos (a.2.trans_le (Nat.pow_le_pow_right two_pos dp))).trans (by simp)
  have e := fun β => top_key β (Fintype.card_fin (2 ^ 256))
  choose W0 B0 n0 using fun x => bd0M dK un pub h m k y x t
  refine ⟨fun x => bdM dK un h m k y pub x t, fun _ _ _ B B' => Mk.hide z H hd B B', fun β x W B hs St n φ a0 a1 => ?_, fun β x W B hs St n φ a0 a1 => ?_, W0, n0, fun x _ B => Mk.zk z H hd B (B0 x), fun β x W B hs St n φ a0 a1 => ?_⟩
  all_goals beta_reduce; rw [← (e β n _).2]
  exacts [Mk.coset_many z (by omega) g0 H hd (e β 0 0).1 x W B hs St n φ a0 a1, Mk.abort_many (by omega) g0 (e β 0 0).1 x z H hd W B hs St n φ a0 a1, Mk.coset_zk z (by omega) g0 H hd (e β 0 0).1 W0 B0 x W B hs St n φ a0 a1]
#print axioms hides
end ReferenceVerifier
end TowerProofs
