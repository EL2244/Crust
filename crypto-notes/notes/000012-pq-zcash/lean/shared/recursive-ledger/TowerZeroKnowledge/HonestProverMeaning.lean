import TowerZeroKnowledge.ClaimsPhaseProver
import TowerZeroKnowledge.MaskedNodeIndependence
import TowerZeroKnowledge.NodeHidingConditions
import TowerZeroKnowledge.VerifierLockstep
/-! What "honest" and "prover" mean: Hon is the relation that Mk.sound extracts; VMX's own tree accepts the prover up to the eighth fold, with a true claim on the row it then commits. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (PR pinm D2 m8)
namespace Mk
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} {A : Clms K} {Z : Mk K Cell P A} {N : Core K Msg Cell S} {dX : S → T3 K} {x : S} {f p : ℕ → K}
theorem hon_of (ln : P.ln = 0) (fi : ∀ I, (Z.fi I).1 < 4 ∧ (Z.fi I).2.1 < 128 ∧ (Z.fi I).2.2 < 2 ^ N.Y.ne) (s : ∀ i, f i = ∑ c ∈ range 32, N.TF c * N.cd (f i) c)
    (r : N.Y.Rows N.nJ (N.bits f) 3 ∧ P.Rows (dX x) N.nJ (N.bits f) ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX x) N.nJ (N.bits f) j) 3)) : Z.g.Hon N dX Z.Rel (Z.Y N) x f := by
  have k : ∀ T, ¬ N.Y.Nz T → ∀ y < 2 ^ (Z.ni + 13), Sys.fT Z.ni Z.fi T y = 0 := fun T n y l => by_contra fun e =>
    n ⟨_, (fi _).1, _, (fi _).2.1, _, (fi _).2.2, _, Nat.div_lt_of_lt_mul (by rwa [← pow_add]), e⟩
  refine ⟨⟨k _ r.1.1, fun j l => k _ (r.1.2 j l)⟩, ⟨fun j l q m => (Z.g_row _ _).trans (r.2.1 j l q m), r.2.2 0 (by positivity)⟩, fun j l i _ => ?_, s⟩
  obtain rfl : j = 0 := by rw [ln] at l; omega
  rfl
theorem join_fq {enc ε Fq Mc Ac Rc JR p0 η} (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : Z.g.Hon N dX Z.Rel (Z.Y N) x f) :
    let D : Pd K := ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩
    PT.Fq enc id (fun d a => a.2.2.1 = ip N.L0.nv a.2.1 d) ((Z.JJoin N dX x enc p0 η f p).bind fun o => .send (m8 N η f p o.1 o.2.2.2.1) <| chal N.L0.fch fun y => .ret (D2 f p o.1.2.2 y))
      ((Z.V7 N dX x D).bind fun a => .send 0 fun m => IP.chal N.L0.fch fun z => .ret (a.1 ++ [z], fun i => a.2.1 i + z * (cf a.2.2.1 i - a.2.1 i), quad (a.2.2.1 0) (N.dK m 0) (N.dK m 1) z,
        fun p => a.2.2.2 p + (z - (D.eta p).getD 7 0) * N.dK m (2 + p))) := by
  refine (P0_fq h hd z.tf.2.1 H z.k.2.2.2.2.1 z.k.2.2.2.1 _).join.1.bind ?_
  rintro ⟨o, a⟩ _ ⟨rfl, -, e1, e2⟩
  refine .send (.chal fun y => .ret ?_)
  dsimp only at e1 e2 ⊢; rw [e1, e2]
  simp only [hd, id, m8, quad, List.map_id, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, D2, ip, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring
end Mk
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f P TB D q u r p v s} (h : GoodM f P TB D q u r p v s)
include h
theorem honM (dX x) : let Z := mkV c f P TB D; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)); let S := shS ((kl f).slot P)
    ∀ g : ℕ → Q, (∀ i, g i ^ 2 ^ 32 = g i) → N.Y.Rows N.nJ (N.bits g) 3 ∧ S.Rows (dX x) N.nJ (N.bits g) ∧ (∀ j < 2 ^ S.ln, (clms f TB).Holds S.n (S.val (S.env (dX x) N.nJ (N.bits g) j) 3)) →
      Z.g.Hon N dX Z.Rel (Z.Y N) x g := fun g a => Mk.hon_of h.num.1 (fun I => by
  have : 4 ≤ f.NE := h.ok.2.1.ne.1
  show (fiP f.NE _ I).1 < 4 ∧ (fiP f.NE _ I).2.1 < 128 ∧ (fiP f.NE _ I).2.2 < 2 ^ f.NE
  obtain ⟨k, e⟩ : ∃ k, f.NE = k + 4 := ⟨f.NE - 4, by omega⟩
  simp only [fiP, e, Nat.add_sub_cancel]
  generalize brev (9 + f.NT - 9) _ = E
  have := brev_lt 3 (I % 8); have := brev_lt 6 (I / 2 ^ (9 + f.NT - 6)); have := brev_lt k (E % 2 ^ k); have := Nat.mul_le_mul_left (2 ^ k) (Nat.le_of_lt_succ (brev_lt 4 (E / 2 ^ k)))
  rw [pow_add]; omega) fun i => Coin.cdQ_ok.2 _ (a i)
/-- the tree inside VMX never rejects the prover's words, and ends in a true claim on D'' -/
theorem accM (g : GoodX f P) (m : 4096 ≤ c.n) {enc p0} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (k : mzOK f D p.k p0) (o : rpOK f D) (l : ∀ t ∈ D.rl, Leaf f P D (k2M f + t.2.1) (k2M f + t.2.2)) (x η w t) :
    let Z := mkV c f P TB D; let L0 := lvM c un f q p; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg)); let dX := fun x => (kl f).x (pubV f (words dK f x))
    Z.g.Hon N dX Z.Rel (Z.Y N) x w → PT.Fq enc id (fun d a => ∃ A, Ext L0.nv a.2.1 A ∧ a.2.2.1 = TowerProofs.ip L0.nv A d)
      ((Z.JJoin N dX x enc p0 η w t).bind fun o => .send (m8 N η w t o.1 o.2.2.2.1) <| chal N.L0.fch fun y => .ret (D2 w t o.1.2.2 y))
      ((((Z.midX dK (c.src f.X) f.X IndexMaps.ns (plM f P) (slotM f P TB (words dK f x)) (w1s (f.nU - 1)) (D.gb + f.X + 64) L0.nv (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind
        fun b => mfoldX dK f.X Z.sq L0 Z.cb2 Z.k4 ⟨N.L0.eta η, dK (enc (pinm N η (PR N η w t))), sh N.L0.np (dK (enc (pinm N η (PR N η w t))))⟩ b.1.1 b.1.2 fun i => (b.2.getD i (AV.c 0)).1).bind .ret) := fun H =>
  have a := mkV_ok dK h m (lvM c un f q p)
  (LS.fq (Mk.join_fq (mz dK un h m k) ⟨a, Mk.yok a (mrp h o l) hd⟩ hd H) (lsM dK un h g x _)).mono fun _ _ ⟨b, y, e⟩ => ⟨b.2.1, y.2.1, y.2.2.2 ▸ e⟩
#print axioms honM
#print axioms accM
end ReferenceVerifier
end TowerProofs
