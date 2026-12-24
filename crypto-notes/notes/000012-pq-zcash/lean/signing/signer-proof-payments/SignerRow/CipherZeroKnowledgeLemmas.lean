import SignerRow.CipherZeroKnowledge
/-! Zero knowledge under the cipher against holders of the device secret se: k = KM(request, dr), KM a random function that A may ask, dr drawn anew at each press. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding TowerField Sq CompiledCircuits.BlakeRowVerifier
open BlakeCipher (ρ rho1)
attribute [local irreducible] fK fD
/-- calls of the cipher, calls of KM, requests -/
inductive GmD (Rq Rl : Type) : Type
  | ret (b : Bool)
  | ask (q : Qy) (k : En → GmD Rq Rl)
  | km (x : Rq × Leaf.Dg) (k : Out → GmD Rq Rl)
  | sign (r : Rq) (k : Rl → GmD Rq Rl)
namespace GmD
variable {Rq Rl : Type} [Fintype Rq]
inductive Bd : GmD Rq Rl → ℕ → ℕ → ℕ → Prop
  | ret {b a q n} : Bd (.ret b) a q n
  | ask {x k a q n} : (∀ e, Bd (k e) a q n) → Bd (.ask x k) (a + 1) q n
  | km {x k a q n} : (∀ e, Bd (k e) a q n) → Bd (.km x k) a (q + 1) n
  | sign {r k a q n} : (∀ e, Bd (k e) a q n) → Bd (.sign r k) a q (n + 1)
variable (run : Rq → Out → Rl) (an : Qy → En) (κ : Rq × Leaf.Dg → Out) (n : ℕ)
/-- THE GAME: the chance that A outputs true -/
noncomputable def val : GmD Rq Rl → ℝ
  | .ret b => if b then 1 else 0
  | .ask q k => val (k (an q))
  | .km x k => val (k (κ x))
  | .sign r k => av fun dr => val (k (run r (κ (r, dr))))
def adv : GmD Rq Rl → Adv (Rq × Leaf.Dg) Out Rq Out
  | .ret b => .ret b
  | .ask q k => adv (k (an q))
  | .km x k => .ask x fun y => adv (k y)
  | .sign r k => .prove r fun y => adv (k (run r y))
/-- A with KM inside; each request gets a number -/
def tag : GmD Rq Rl → ℕ → GmP Unit Unit (Rq × Fin (n + 1)) Rl Bool
  | .ret b, _ => .ret b
  | .ask q k, m => .ask q fun e => tag (k e) m
  | .km x k, m => tag (k (κ x)) m
  | .sign r k, m => .sign () (r, .ofNat _ m) fun l => tag (k l) (m - 1)
def dr (r : Rq) : Sch (Rq × Leaf.Dg) Out Unit Out Unit Leaf.Dg Out := { nm _ := (), P _ s _ _ := (r, s), a _ s f _ := f (r, s), rel _ g := g (), op _ _ _ := False, sim _ θ := (θ, fun _ => none) }
theorem dr_ok (r : Rq) : (dr r).OK (1 / 2 ^ 256) := by
  letI : DecidableEq Unit := fun a b => propDecidable (a = b)
  have o : ∀ s g, (dr r).out () s g = (g (), fun _ => none) := fun s g => Prod.ext rfl (funext fun x => by simp [Sch.out, tb, dr])
  have ms : ∀ z : Rq × Leaf.Dg, pr (fun s => (r, s) = z) ≤ 1 / 2 ^ 256 := fun z => (pr_mono fun s e => e ▸ rfl).trans (one z.2 cD.ge)
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => funext_iff, fun _ z => (av_comm _).le.trans ((av_le fun _ => (pr_eq _).ge.trans (ms z)).trans (av_const _).le), fun () z G g0 => ?_, fun () G => ?_⟩ <;> simp only [o, av_const]
  · refine (av_comm _).le.trans ((av_le fun g => (av_le fun s => ?_).trans ((av_mul ..).le.trans ((mul_le_mul_of_nonneg_left ((pr_eq _).ge.trans (ms z)) (g0 _)).trans_eq (mul_comm ..)))).trans (av_mul ..).le)
    split
    · next x => rw [if_pos (show (r, s) = _ from x.1), mul_one]
    · exact mul_nonneg (g0 _) (by split <;> norm_num)
  · exact av_equiv (Equiv.funUnique Unit Out) fun θ => G (θ, fun _ => none)
variable {run an κ n} {A : GmD Rq Rl} {a q m : ℕ} {IM J : Rq × Fin (n + 1) → Type} [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] {S : Sgn Unit (Rq × Fin (n + 1)) Rl IM J Out} {f : ro.Ω}
theorem val_eq : val run an κ A = ShapeFamily.VR dr κ (adv run an A) := by induction A <;> simp only [val, adv, ShapeFamily.VR, *]; rfl
variable (h : A.Bd a q m)
include h
theorem bds : CosetLeafHiding.Bd (adv run an A) q m ∧ ∀ j, (tag κ n A j).Bd a m := by
  induction h with
  | ret => exact ⟨.ret, fun _ => .ret⟩
  | ask _ ih => exact ⟨(ih _).1, fun _ => .ask fun _ => (ih _).2 _⟩
  | km _ ih => exact ⟨.ask fun _ => (ih _).1, (ih _).2⟩
  | sign _ ih => exact ⟨.prove fun _ => (ih _).1, fun _ => .sign fun _ => (ih _).2 _⟩
theorem low {x x'} (l : m ≤ n) (e : ∀ y : Rq × Fin (n + 1), y.2 ≤ m → x y = x' y) : S.outG ((), x) f (fun _ q => (an q, ())) (tag κ n A m) () = S.outG ((), x') f (fun _ q => (an q, ())) (tag κ n A m) () := by
  induction h with
  | ret => rfl
  | ask _ ih | km _ ih => exact ih _ l e
  | sign _ ih => simp only [tag, Sgn.outG]; rw [e _ (Nat.mod_le ..)]; exact ih _ (by omega) fun y u => e y (by omega)
theorem sim_eq (u : ∀ r i k, (S.run () (r, i) k).run (ro.ans f) = run r k) (l : m ≤ n) : pr (fun x => S.outG ((), x) f (fun _ q => (an q, ())) (tag κ n A m) () = true) = ShapeFamily.VS dr (adv run an A) κ := by
  induction h with
  | ret => simp [tag, Sgn.outG, adv, ShapeFamily.VS, pr_eq, av_const]
  | ask _ ih | km _ ih => exact ih _ l
  | @sign r k _ _ m h ih =>
    rw [pr_eq, av_upd (r, .ofNat _ (m + 1)), av_comm]
    refine congrArg av (funext fun s => (pr_eq _).symm.trans (.trans (congrArg pr (funext fun x => ?_)) (ih _ (by omega))))
    simp only [tag, Sgn.outG, update_self, u]
    exact congrArg (· = true) (low (h _) (by omega) fun y v => update_of_ne (fun e => by have : y.2.1 = (m + 1) % (n + 1) := e ▸ rfl; rw [Nat.mod_eq_of_lt (by omega)] at this; omega) ..)
end GmD
attribute [local irreducible] pr av simP Sgn.outG GmD.val GmD.tag GmD.adv ShapeFamily.VS ShapeFamily.VR SqueezeOracle.all priv Sgn.run in
/-- ROWS HIDE FROM HOLDERS OF ALL KEYS, se too: a calls of the cipher either way, q of KM, n presses; the simulator reads (f, u) -/
theorem row_zkC {Rq c net chw m} [Fintype Rq] (t : okD c net chw m = true) (w5 : c.s.w = 5) (w : Rq → Out × Req) {A : GmD Rq (Dev.Rl c)} {a q n} (h : A.Bd a q n) : let Q := a + n * all c; Q ≤ 2 ^ 131 →
    let r := av fun ω : Cw => av fun κ => A.val (fun r k => ((signerB c net chw m).sgn.run (w r).1 (w r).2 k).run (ro.ans (fo ω))) ((SC.cip ff).ans ω) κ
    let s := av fun κ => simP c (fun r => (signerB c net chw m).x (tkB net chw (w r.1).1) (w r.1).2) a (A.tag κ n n)
    let δ := n * (2 * (a * priv c : ℕ) + n * priv c) * (1 / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192); let η : ℝ := n * (2 * q + n) * (1 / 2 ^ 256)
    r ≤ ρ ^ (4 * Q) * (s + δ) + η ∧ 1 - r ≤ ρ ^ (4 * Q) * (1 - s + δ) + η := by
  intro Q q0 r s δ η
  have b := fun κ => row_indC t w5 (fun r : Rq × Fin (n + 1) => w r.1) ((GmD.bds (run := default) (an := default) (κ := κ) h).2 n) q0
  let u := fun κ => pr fun z : (_ → _) × Cw => (sgU c net chw m (fun r : Rq × Fin (n + 1) => w r.1) fun _ v => v).outG ((), z.1) (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) (A.tag κ n n) () = true
  have e : |r - av u| ≤ η := (congrArg (|r - ·|) ((congrArg av (funext fun κ => (pr_swap _).trans (pr_av _))).trans (av_comm _))).trans_le (av_abs fun ω => by
    have := ShapeFamily.zk GmD.dr_ok (l := 1) (fun _ => by simp) (by positivity) (GmD.bds (κ := default) (n := n) (run := fun r k => ((signerB c net chw m).sgn.run (w r).1 (w r).2 k).run (ro.ans (fo ω))) (an := (SC.cip ff).ans ω) h).1
    rw [Nat.cast_one, mul_one] at this
    exact (congrArg₂ (|av · - av ·|) (funext fun _ => GmD.val_eq) (funext fun κ => GmD.sim_eq h (fun r i k => congrArg _ (sgU_run c net chw m (fun r : Rq × Fin (n + 1) => w r.1) (fun _ v => v) (r, i) k)) le_rfl)).trans_le this)
  have n1 : ∀ g : (Rq × Leaf.Dg → Out) → ℝ, (av fun κ => 1 - g κ) = 1 - av g := fun g => eq_sub_of_add_eq ((av_add ..).symm.trans ((congrArg av (funext fun _ => sub_add_cancel ..)).trans (av_const _)))
  have b1 := av_le fun κ => (b κ).1; have b2 := av_le fun κ => (b κ).2
  rw [av_mul, av_add, av_const] at b1 b2; rw [n1, n1] at b2; have e := abs_le.1 e
  exact ⟨(sub_le_iff_le_add'.1 e.2).trans (add_le_add_left b1 _), le_trans (by linarith [e.1]) (add_le_add_left b2 _)⟩
/-- what KM reads for k after the account's name: cid, bd, dr, u, al, nu, f, 0 -/
def kIn (u : Req → Leaf.Dg) (x : (Leaf.Dg × Leaf.Dg × Leaf.Dg) × Req) : List Leaf.Dg := [x.1.1, x.1.2.1, x.1.2.2, u x.2, LedgerRules.ChainCircuits.encW x.2.al, x.2.nu, LedgerRules.ChainCircuits.encW x.2.f, Leaf.Z]
theorem kIn_inj (u) : Injective (kIn u) := fun _ _ e => congrArg (fun l : List Leaf.Dg => ((l.getD 0 Leaf.Z, l.getD 1 Leaf.Z, l.getD 2 Leaf.Z), (⟨LedgerRules.ChainCircuits.decW (l.getD 6 Leaf.Z), LedgerRules.ChainCircuits.decW (l.getD 4 Leaf.Z), l.getD 5 Leaf.Z⟩ : Req))) e
#print axioms kIn_inj
#print axioms row_zkC
end TowerProofs.SqueezeOracle
