import WrittenTop.CensusBuilder
/-! The view statement for the written-out top.  Theorems: patch_eq, star; starS, bdAS at the built format. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
  {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} (z : Z.TZ N Y Fq Mc Ac Rc JR p0)
  {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (A : ∀ g U, AL enc g (Y.q U) (pre x))
include z h hd A
theorem patch_eq {f p} (H : Z.Hon N dX Rel Y x f) (z0 : K) (ok) (k : z0 ≠ 0 ∧ z0 ≠ 1 ∨ ∀ y, ok y → y = z0) (cs) :
    view (fx cs) (Z.proverM N dX pre Y x enc Fq Mc JR p0 f p none ok) = view (fx cs) (Z.proverM N dX pre Y x enc Fq Mc JR p0 f p (some z0) ok) := by
  cases e : N.L0.pin (cs 1) with | none => simp [view, proverM, play_chal, show fx cs [[]] = cs 1 from rfl, e] | some η => ?_
  by_cases n : play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] = none
  · have : ∀ md, view (fx cs) (Z.proverM N dX pre Y x enc Fq Mc JR p0 f p md ok) = none := fun md => Option.eq_none_iff_forall_ne_some.mpr fun v y => by
      simp only [view, proverM, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at y
      obtain ⟨_, ⟨⟨_, _⟩, a, -⟩, -⟩ := y
      obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
      cases n.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)
    rw [this, this]
  obtain ⟨X1, X2, o1, b1, o2, F, r⟩ := run_exA z h hd A n
  rw [view_runA e r, view_runA e r]
  split_ifs; swap; rfl
  cases N.L0.fch _ with | none => rfl | some y => ?_
  simp only [Option.bind_some]; split_ifs with gy; swap; rfl
  have g : z0 ≠ 0 ∧ z0 ≠ 1 := k.elim id fun k => k y gy.2 ▸ gy.1
  have : m8M N η f p none o2 F = m8M N η f p (some z0) o2 F := by
    have nz : z0 + z0 ^ 2 ≠ 0 := by rw [pow_two, ← mul_one_add]; exact mul_ne_zero g.1 fun e => g.2 (by linear_combination e - two0 (K := K))
    simp only [m8M, m8, Option.elim]; congr 3
    rw [eq_div_iff nz, run_e z h hd H r]
    simp only [ip, mul_sum, sum_mul, mul_add, ← sum_add_distrib, D2]
    exact sum_congr rfl fun i _ => by
      linear_combination (z0 * folds o2.2.2 o2.2.1.1 i * folds o2.2.2 f i - folds o2.2.2 o2.2.1.1 i * folds o2.2.2 f i - z0 * folds o2.2.2 o2.2.1.1 i * p i - z0 * cf F i * folds o2.2.2 f i) * two0 (K := K)
  rw [this]
/-- Generic list phase: the prover on an honest builder D and P*(z0) on ANY builder D0 release each view with coin z = z0 with one probability, against every strategy -/
theorem star (z0 : K) {D D0} (B : Z.Bd N dX Rel Y x Fq p0 D) (B0 : Z.BdA N dX Y x Fq p0 D0) (St v) :
    (pr fun ω : Z.Om N Y Fq => view St (Z.proverM N dX pre Y x enc Fq Mc JR p0 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) none (· = z0)) = some v) =
      pr fun ω : Z.Om N Y Fq => view St (Z.proverM N dX pre Y x enc Fq Mc JR p0 (Z.fO N Y Fq Mc Ac Rc D0 ω) (ex0 ω.2.2) (some z0) (· = z0)) = some v := by
  rw [← hideA z h hd A z0 ⟨B.mem, B.fix, B.pad, B.rab⟩ B0 St v]
  simp only [view_fx St, patch_eq z h hd A (fO_hon z B _) z0 _ (.inr fun _ e => e)]
end MkG
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s} {adv role prod} {s0 : ℕ}
/-- the view statement at the built format (hypotheses and lets of hideS) -/
theorem starS (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) (z0 : Q) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let V := fun md St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.proverM N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2) md (· = z0))
    ∀ W W0, Z.Bd N dX Rel Y x (fix Q 32) p0 W → Z.BdA N dX Y x (fix Q 32) p0 W0 → ∀ St y, (pr fun ω => V none St W ω = some y) = pr fun ω => V (some z0) St W0 ω = some y :=
  fun _ _ B B' St w => MkG.star (sz dK un h m k rfl) ⟨mkS_ok dK h y m _ L T, fun _ ρ z R => Slot.preS_fr hd (by show f.sp = _; omega) y.2.1 y.2.2.2
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 (j + 4) (Nat.add_lt_add_right l 4) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl))
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 j (l.trans_le (Nat.le_add_left 4 (f.gg + lb))) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl)) R,
    IP.safe_chal0 le_rfl fun _ => RL.bind (j := 4 + 0 + 1) (mptree_rl _ _ _) fun _ _ => RL.any _ fun _ _ => RL.resid (k := 4 + 0) (RL.bind (mptree_rl _ _ _) fun _ => by exact rfl), Slot.preS_tg, Slot.preS_sy⟩ hd (fun _ _ => preS_al _) z0 B B' St w
/-- if the census passes, every table g over the symbol field that is zero from 128 * p.k on, such as g = 0, has a builder that changes mask and product words only -/
theorem bdAS (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp) (m : 4096 ≤ c.n) (k : lzOK f p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (pub : Msg → ℕ → ℕ → Q) (T : Msg → ℕ → Q × Q) (x c0)
    (t : PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.tT (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) 0 ++
      PadCensus.iL (k1L f + k2S f lb) la (f.gg + lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) ++ [])).map D.lw) = true) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    ∀ g, (∀ i, (g : ℕ → Q) i ∈ fix Q 32) → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Z.BdA N (fun x => (kl f).x (pub x)) Y x (fix Q 32) (brev f.sp s0) W ∧ ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b := by
  intro Z N Y g H z
  rw [tT_eq] at t
  obtain ⟨_, _, C⟩ := cen_of (Z := Z) (Rel := fun _ _ => True) (Y := Y) (x := x) (pub := pub) (L0 := lvM c un f q p) h.ok.2 ⟨h.num.2.2.2.2.2.2.2, h.num.2.2.2.2.2.1⟩ ⟨rfl, rfl, rfl⟩ ⟨k.1, by have := (h.lv.2.2.2.1.fit m).2.2.2.2.1; rw [h.lv.2.2.2.2.2.1] at this; show 2 * p.k ≤ _; rw [pow_succ]; omega, k.2⟩ (fun V V' e => by
    have := rel_ext (S := (soS (shO f) ((kl f).slot P.z12))) (a := f.sp - 4 - lb) (la := la) (T := T x) (by show f.sp = _; omega) e
    exact ⟨⟨this.1, fun J l => this.2.1 _ (by omega)⟩, id⟩) t
  exact MkG.bdA_ex (sz dK un h m k.1 rfl) C H z
end ReferenceVerifier
end TowerProofs
