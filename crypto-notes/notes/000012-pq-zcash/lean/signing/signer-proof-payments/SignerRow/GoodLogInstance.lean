import SignerRow.TheftStep
import SignerRow.ReleasedRuns
import SignerRow.DeviceReleases
/-! A small instance of GoodX: for every secret key and request, some function gives a log that meets GoodX and holds an accepted key proof. It is the log of one run, so the device counts as leaked. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.CosetLeafHiding TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
attribute [local irreducible] fK fD pr okD SqueezeOracle.all Ideal.Pr Ideal.log OP.run Ln.Know Sig.Col Sgn.run
theorem good_inst {c : CompiledCircuits.BlakeRowVerifier.Par} {net chid m φ G j} (t : okD c net chid m = true) (y : ∀ g < G, (c.at (φ g).1).lay = true) (v : j < G ∧ (φ j).1.1 ≤ (φ j).2) (u : c.nr < 256 ∧ c.s.m < 62 + 2 * c.s.LR ∧ c.s.x ≤ 22 ∧ c.s.gq ≤ 25)
    (s : SqueezeOracle.all c ≤ 2 ^ 60 ∧ G ≤ 2 ^ 60 ∧ c.s.LR ≤ 2 ^ 60) (a : Leaf.Dg × Leaf.Dg) (r : SqueezeOracle.Req) : ∃ D w, GoodX (fun _ : Unit => a) [((), r)] [()] c net chid m φ G D D ∧ RecU c net chid m φ G D D r.f (hashT net chid 202 [r.al, decW (tkB net chid a)]) w := by
  have o := t; unfold okD at o; simp only [Bool.and_eq_true] at o
  let p := (signerB c net chid m).sgn.run a r default; let R := fmB c net chid m ∘ φ
  have a1 := (Pr_eq ro (i := inferInstance) _).trans_le (knowB (fun g => (R g).N) (fun g l => (fmB_ok o.1.1 o.2.1 (y g l)).safe) (by positivity) p fun ω => ((run_only t ..).len _).trans s.1)
  have a2 : pr (fun ω => (p.run (ro.ans ω)).1 = none) ≤ (34 + c.s.LR) / 2 ^ 126 := by
    let e : ro.Ω × ro.Ω ≃ ro.Ω × ro.Ω := Function.Involutive.toPerm (fun x => (up 0 x.1 x.2, up 0 x.2 x.1)) fun x => Prod.ext (funext fun z => by simp only [up]; split <;> rfl) (funext fun z => by simp only [up]; split <;> rfl)
    refine le_trans (le_of_eq ?_) ((pr_equiv e fun x => (p.run (ro.ans x.1)).1 = none).ge.trans (pr_prod (by positivity) (releases t u a r default)))
    rw [pr_swap, pr_avg]; exact (av_const _).symm
  obtain ⟨ω, b⟩ : ∃ ω, ¬ (_ ∨ _) := not_forall.1 fun x => by
    have z := (pr_or (r := fun _ => True) fun ω _ => x ω).trans (add_le_add a1 a2)
    have g : (G : ℝ) * (1 / 2 ^ (128 + c.s.x)) ≤ 2 ^ 60 * (1 / 2 ^ 128) := by gcongr; exacts [by exact_mod_cast s.2.1, one_le_two, Nat.le_add_right ..]
    have l : (c.s.LR : ℝ) ≤ 2 ^ 60 := by exact_mod_cast s.2.2
    rw [pr_eq, if_pos trivial, av_const] at z; push_cast at z; linarith
  obtain ⟨b, d⟩ := not_or.1 b; obtain ⟨e, z, f, g⟩ := released t (y j v.1) v.2 ω a r default d
  refine ⟨_, _, ⟨⟨ω, ro.log_gr _ _ _ fun _ m => (notMem_empty _ m).elim⟩, Subset.rfl, fun g l e w x => ⟨?_, fun _ n => (n (.head _)).elim⟩⟩, j, v.1, e, z, f, (congrArg (decW <| CompiledCircuits.dg · 0) g).symm, (congrArg (decW <| CompiledCircuits.dg · 4) g).symm, rfl⟩
  have := (not_not.1 b).2 g l; unfold Ln.Know at this; exact this _ _ _ _ x.1 x.2.1 x.2.2
/-- the numbers at the fixed parameters -/
theorem pin_nums : let c := pinU cidH; (c.nr < 256 ∧ c.s.m < 62 + 2 * c.s.LR ∧ c.s.x ≤ 22 ∧ c.s.gq ≤ 25) ∧ SqueezeOracle.all c ≤ 2 ^ 21 ∧ priv c = 4220 ∧ c.s.w = 5 ∧ nM c < 636 ∧ c.s.t * 2 ^ c.s.d = 1792 ∧ c.s.x = 4 ∧ c.s.LR ≤ 4 := by
  decide +kernel
#print axioms good_inst
#print axioms pin_nums
end LedgerRules.RecursiveRows.RecursiveSoundness
