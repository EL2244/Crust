import TowerZeroKnowledge.ProductTreeListPhase
import TowerZeroKnowledge.AbortedTopHiding
/-! Hiding of the top at the format of hideS: released views, and cut traces of aborted attempts. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open PT CosetLeafHiding WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell O : Type} [Fintype Cell] [Fintype O] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- released views -/
theorem topS (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) (dp : q.lk + lg q.nco ≤ 32)
    {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (β) (hO : Fintype.card O = 2 ^ 256) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := fun x => (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    ∀ (x : List (Out (Fin N.L0.c.n) (Fin 5 → Q) (Fin (32 + 1 + 5 - 1) → Q) O (Option (List (List Q)))) → Msg) (W : Bool → ∀ l, Z.La N (Y (x l)) → ℕ → Q), (∀ b l, Z.Bd N dX Rel (Y (x l)) (x l) (fix Q 32) p0 (W b l)) →
    ∀ (hs : List _ → _) (St : List _ → _) (n : ℕ) (φ), (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => Z.realC N dX pre (Y (x l)) enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256)
      (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 (fun a s => Et β (hank a s)) (x l) (W b l) (hs l) (St l)) n [] φ
    |re false - re true| ≤ 2 * √(n * (2 ^ (q.lk + lg q.nco) : ℕ) / 2 ^ 385) := by
  intro Z N c0 pre Rel Y x W B hs St n φ a0 a1
  rw [← (top_key β hO n _).2]
  exact MkG.coset_many (by omega) (fun a => (if_pos (a.2.trans_le (Nat.pow_le_pow_right two_pos dp))).trans (by simp)) (top_key β hO 0 0).1 x Y (fun _ => sz dK un h m k rfl)
    (fun x => hideS dK un h y m k hd dX L T x) W B hs St n φ a0 a1
/-- aborted attempts shown -/
theorem topSA (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) (dp : q.lk + lg q.nco ≤ 32)
    {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (β) (hO : Fintype.card O = 2 ^ 256) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := fun x => (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    ∀ (x : List (Out (Fin N.L0.c.n) (Fin 5 → Q) (Fin (32 + 1 + 5 - 1) → Q) O (List (List Q))) → Msg) (W : Bool → ∀ l, Z.La N (Y (x l)) → ℕ → Q), (∀ b l, Z.Bd N dX Rel (Y (x l)) (x l) (fix Q 32) p0 (W b l)) →
    ∀ (hs : List _ → _) (St : List _ → _) (n : ℕ) (φ), (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => Z.realA N dX pre Rel (Y (x l)) enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256)
      (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 (fun a s => Et β (hank a s)) (x l) (W b l) (hs l) (St l)) n [] φ
    |re false - re true| ≤ 2 * √(n * (2 ^ (q.lk + lg q.nco) : ℕ) / 2 ^ 385) := by
  intro Z N c0 pre Rel Y x W B hs St n φ a0 a1
  rw [← (top_key β hO n _).2]
  exact MkG.abort_many (by omega) (fun a => (if_pos (a.2.trans_le (Nat.pow_le_pow_right two_pos dp))).trans (by simp)) (top_key β hO 0 0).1 x Y (fun _ => sz dK un h m k rfl)
    (fun x => hideS dK un h y m k hd dX L T x) W B hs St n φ a0 a1
#print axioms topS
#print axioms topSA
end TowerProofs.ReferenceVerifier
