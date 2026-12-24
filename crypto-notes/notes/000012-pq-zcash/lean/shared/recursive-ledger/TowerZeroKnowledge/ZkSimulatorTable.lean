import TowerZeroKnowledge.MaskedTopZeroKnowledge
import TowerZeroKnowledge.CensusBuilders
/-! The simulator's table: any table that meets the rows (no list, no anchors) has a builder if the census passes. -/
open Finset Classical
namespace TowerProofs.ReferenceVerifier
open PT WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} {dK : Msg → ℕ → Q} {f : Fmt} {P : SlotProgramsModel.Prog} {adv role prod} {s0 : ℕ} (un : Msg → ℕ → Q) {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
theorem bd0L (h : GoodT f P TB D 4 q u r p v s) (y : lb + 4 ≤ f.sp) (m : 4096 ≤ c.n) (k : lzOK f p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (pub : Msg → ℕ → ℕ → Q) (T : Msg → ℕ → Q × Q) (x c0)
    (t : PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.iL (k1L f) la (f.gg + lb) (ktL f lb la) (fun k => kpT f 4 (f.gg + k)) ++ [])).map D.lw) = true) :
    let Z := mkL c f P D; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let Rel := fun (_ : Msg) (_ : ℕ → T2 Q) => True
    let Y := (soS (shO f) ((kl f).slot P.z12)).preL (f.sp - 4 - lb) lb la (T x) (c.src f.X) c0 (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    ∀ g, Z.Hon N (fun x => (kl f).x (pub x)) Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Z.Bd N (fun x => (kl f).x (pub x)) Rel Y x (fix Q 32) (brev f.sp s0) W ∧ ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b := by
  intro Z N Rel Y g H z
  obtain ⟨_, _, C⟩ := cen_of (Z := Z) (Rel := Rel) (Y := Y) (x := x) (pub := pub) (L0 := lvM c un f q p) h.ok.2 ⟨h.num.2.2.2.2.2.2.2, h.num.2.2.2.2.2.1⟩ ⟨rfl, rfl, rfl⟩ ⟨k.1, by have := (h.lv.2.2.2.1.fit m).2.2.2.2.1; rw [h.lv.2.2.2.2.2.1] at this; show 2 * p.k ≤ _; rw [pow_succ]; omega, k.2⟩ (fun V V' e => by
    have := rel_ext (S := (soS (shO f) ((kl f).slot P.z12))) (a := f.sp - 4 - lb) (la := la) (T := T x) (by show f.sp = _; omega) e
    exact ⟨this.1, id⟩) t
  exact MkG.bd_ex (lz dK un h m k.1 rfl) C H z
#print axioms bd0L
theorem bd0S (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp) (m : 4096 ≤ c.n) (k : lzOK f p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (pub : Msg → ℕ → ℕ → Q) (T : Msg → ℕ → Q × Q) (x c0)
    (t : PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.tT (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) 0 ++
      PadCensus.iL (k1L f + k2S f lb) la (f.gg + lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) ++ [])).map D.lw) = true) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let Rel := fun (_ : Msg) (_ : ℕ → T2 Q) => True
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    ∀ g, Z.Hon N (fun x => (kl f).x (pub x)) Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Z.Bd N (fun x => (kl f).x (pub x)) Rel Y x (fix Q 32) (brev f.sp s0) W ∧ ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b := by
  intro Z N Rel Y g H z
  rw [tT_eq] at t
  obtain ⟨_, _, C⟩ := cen_of (Z := Z) (Rel := Rel) (Y := Y) (x := x) (pub := pub) (L0 := lvM c un f q p) h.ok.2 ⟨h.num.2.2.2.2.2.2.2, h.num.2.2.2.2.2.1⟩ ⟨rfl, rfl, rfl⟩ ⟨k.1, by have := (h.lv.2.2.2.1.fit m).2.2.2.2.1; rw [h.lv.2.2.2.2.2.1] at this; show 2 * p.k ≤ _; rw [pow_succ]; omega, k.2⟩ (fun V V' e => by
    have := rel_ext (S := (soS (shO f) ((kl f).slot P.z12))) (a := f.sp - 4 - lb) (la := la) (T := T x) (by show f.sp = _; omega) e
    exact ⟨⟨this.1, fun J l => this.2.1 _ (by omega)⟩, id⟩) t
  exact MkG.bd_ex (sz dK un h m k.1 rfl) C H z
#print axioms bd0S
end TowerProofs.ReferenceVerifier
