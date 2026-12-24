import SignerRow.ForgeryCollision
import SignerRow.SeedDerivation
import SignerRow.CipherZeroKnowledgeLemmas
/-! The game of forgery_pin can be lost: by a signer whose reply shows its key, and by any signer once its key has leaked. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
namespace TowerProofs.SqueezeOracle
variable {Key Rq Rl Sd ι X β : Type} {IM J : Rq → Type}
/-- the attacker runs the program p on calls of its own, and stops -/
def GmN.of : OP In Ent β → GmN ι X Rq Rl Unit
  | .ret _ => .ret ()
  | .ask z k => .ask z fun e => GmN.of (k e)
theorem Only.ofN {φ d n} {p : OP In Ent β} (h : Only φ p d) : (GmN.of p : GmN ι X Rq Rl Unit).Bd d n := by
  induction h with
  | ret => exact .ret
  | ask _ _ ih => exact .ask ih
/-- the signer S, with the key added to each reply -/
def Sgn.leaky (S : Sgn Key Rq Rl IM J Sd) : Sgn Key Rq (Rl × Key) IM J Sd := ⟨S.lab, S.ix, S.mp, S.cb, fun a r g h => (S.pub a r g h).bind fun v => .ret (v, a)⟩
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] (S : Sgn Key Rq Rl IM J Sd)
theorem Sgn.leaky_run (a r s) : S.leaky.run a r s = (S.run a r s).bind fun v => .ret (v, a) := by
  have e : ∀ {α β γ} (p : OP In Ent α) (f : α → OP _ _ β) (g : β → OP _ _ γ), (p.bind f).bind g = p.bind fun a => (f a).bind g := fun p _ _ => by induction p <;> simp only [OP.bind, *]
  simp only [run, e]; rfl
theorem Sgn.gameF_of {x : ι → _} {ω R L} (p : OP In Ent β) : ∀ D0 D, let P := S.gameF x (GmN.of p) R L D0; P.run (ro.ans ω) = ((), R, L, ro.log ω p D0) ∧ ro.log ω P D = ro.log ω p D := by
  induction p with
  | ret => exact fun _ _ => ⟨rfl, rfl⟩
  | ask _ _ ih => exact fun _ _ => ih ..
/-- The budgets of the other games allow every move: a call, a request, a call of the key derivation and a leak. -/
theorem budgets {Se} (i : ι) (r : Rq) (z : In) (q : Qy) (s : Se) (y : Rq × Leaf.Dg) :
    (Gm.ask z fun _ => .sign r fun _ => .ret () : Gm Rq Rl Unit).Bd 1 1 ∧ (GmD.ask q fun _ => .km y fun _ => .sign r fun _ => .ret true : GmD Rq Rl).Bd 1 1 1 ∧
    (let A : GmP ι X Rq Rl Unit := .ask q fun _ => .sign i r fun _ => .leak i fun _ => .ret (); A.Bd 1 1 ∧ A.Per i 1) ∧
    (GmK.ask q fun _ => .sign i r fun _ => .km s fun _ => .leak i fun _ => .ret () : GmK ι Se X Rq Rl Unit).Bd 1 1 1 :=
  ⟨.ask fun _ => .sign fun _ => .ret, .ask fun _ => .km fun _ => .sign fun _ => .ret, ⟨.ask fun _ => .sign fun _ => .leak fun _ => .ret, .ask fun _ => .own fun _ => .leak fun _ => .ret⟩,
    .ask fun _ => .sign fun _ => .km fun _ => .leak fun _ => .ret⟩
#print axioms budgets
end TowerProofs.SqueezeOracle
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.CosetLeafHiding TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
attribute [-instance] Sigma.instDecidableEqSigma instDecidableEqSigma
attribute [local irreducible] fK fD fR pr okD SqueezeOracle.all Ideal.Pr Ideal.log OP.run Ln.Know Sig.Col Sgn.run cidH Par.lay hashT Fm.dec
/-- a run of the fixed format's signer under the key a -/
noncomputable abbrev runPin (a : Leaf.Dg × Leaf.Dg) (r : SqueezeOracle.Req) := (signerB (pinU cidH) 1 chid 332).sgn.run a r default
/-- Whoever runs the signer without a refusal, with its log inside a D that holds no collision, holds an accepted key proof, and it decodes to the signer's own opening, which is no collision. -/
theorem own_run {ω a r D} (n : ((runPin a r).run (ro.ans ω)).1 ≠ none) (s : ro.log ω (runPin a r) ∅ ⊆ D) (c : ¬ sig.Col (· ∈ D)) : ∃ w,
    RecU (pinU cidH) 1 chid 332 (phiU cidH) 15 (ro.log ω (runPin a r) ∅) D r.f (hashT 1 chid 202 [r.al, decW (tkB 1 chid a)]) w ∧ ∀ {ι} (b : ι → _) i, b i = a → ¬ Collides b 1 chid 332 i r.al w := by
  obtain ⟨e, z, f, g, d⟩ := released_own (okD_pin cidH) (by decide) (lay_pinned cidH 14) (le_refl 4) ω a r default n
  obtain ⟨d0, d1, d2⟩ := d D s c
  refine ⟨_, ⟨14, by decide, e, z, f, (congrArg (decW <| CompiledCircuits.dg · 0) g).symm, (congrArg (decW <| CompiledCircuits.dg · 4) g).symm, rfl⟩, ?_⟩
  rintro ι b i rfl (x | x) <;> exact x.1 (by erw [d0, d1]; try erw [d2]; rfl)
theorem refusal_rare (a r) : pr (fun ω => ((runPin a r).run (ro.ans ω)).1 = none) ≤ 38 / 2 ^ 126 := by
  obtain ⟨u, -, -, -, -, -, -, l⟩ := pin_nums
  let e : ro.Ω × ro.Ω ≃ ro.Ω × ro.Ω := Function.Involutive.toPerm (fun x => (up 0 x.1 x.2, up 0 x.2 x.1)) fun x => Prod.ext (funext fun z => by simp only [up]; split <;> rfl) (funext fun z => by simp only [up]; split <;> rfl)
  have l : ((pinU cidH).s.LR : ℝ) ≤ 4 := by exact_mod_cast l
  refine le_trans (le_of_eq ?_) (((pr_equiv e fun x => ((runPin a r).run (ro.ans x.1)).1 = none).ge.trans (pr_prod (by positivity) (releases (okD_pin cidH) u a r default))).trans (by gcongr; linarith))
  rw [pr_swap, pr_avg]; exact (av_const _).symm
theorem collision_rare {β} {p : OP In Ent β} {φ} (h : Only φ p (2 ^ 22)) : pr (fun ω => sig.Col (· ∈ ro.log ω p ∅)) ≤ 1 / 2 ^ 200 :=
  let R := fmB (pinU cidH) 1 chid 332 ∘ phiU cidH
  (pr_mono fun _ x y => y.1 x).trans (((Pr_eq ro (i := inferInstance) _).trans_le (knowB (G := 0) (ε := 0) (fun g => (R g).N) (p := fun g => (R g).V) (Φ := fun _ _ _ _ => True) nofun le_rfl p fun _ => h.len _)).trans (by norm_num))
theorem pin_only (a r k) : Only (fun _ => True) ((signerB (pinU cidH) 1 chid 332).sgn.run a r k) (2 ^ 21) := (run_only (okD_pin cidH) a r k).mono (fun _ => id) pin_nums.2.1
/-- A BROKEN SIGNER LOSES. Against the signer that adds its key to each reply, one request and 2^21 calls win the game of forgery_pin almost surely. -/
theorem leaky_loses (r0 r : SqueezeOracle.Req) (n : r0.f ≠ r.f) : ∃ A : _ → GmN Unit _ _ _ Unit, (∀ e, (A e).Bd (2 ^ 21) 1) ∧
    pr (¬ Wins (pinU cidH) 1 chid 332 (phiU cidH) 15 (Sgn.sum fun _ : Unit => (signerB (pinU cidH) 1 chid 332).sgn).leaky A ·) ≤ 1 / 2 ^ 120 := by
  refine ⟨fun _ => .sign () ⟨(), r0⟩ fun l => .of (runPin l.2 r), fun _ => .sign fun _ => (pin_only ..).ofN, pr_prod (by positivity) fun x => ?_⟩
  let a := (x ()).1; let p := (signerB (pinU cidH) 1 chid 332).sgn.run a r0 ((x ()).2 ⟨(), r0⟩)
  refine (pr_or (p := fun ω => sig.Col (· ∈ ro.log ω (p.bind fun _ => runPin a r) ∅)) (q := fun ω => ((runPin a r).run (ro.ans ω)).1 = none) fun ω w => by_contra fun b => w ?_).trans
    ((add_le_add (collision_rare ((pin_only ..).bind fun _ => pin_only ..)) (refusal_rare a r)).trans (by norm_num))
  obtain ⟨b, d⟩ := not_or.1 b; rw [Ideal.log_bnd] at b
  obtain ⟨w, u, v⟩ := own_run d (by rw [Ideal.log_cup _ _ _ (ro.log ω p ∅)]; exact subset_union_right) b
  unfold Wins; simp only [Sgn.gameF, Sgn.leaky_run, Sgn.sum_run (fun _ : Unit => (signerB (pinU cidH) 1 chid 332).sgn), run_bnd, Ideal.log_bnd, OP.run, Ideal.log, Sgn.gameF_of]
  erw [(Sgn.gameF_of _ _ ∅ ∅).1]
  exact ⟨(), r.f, r.al, w, ⟨nofun, fun q m => by cases List.mem_singleton.1 m; exact n, u⟩, v _ _ rfl⟩
/-- A LEAK IS THE KEY. After a leak, 2^21 calls and no request give an accepted key proof under the device's key that decodes to no collision. This holds whatever the signer S is, so the game has to exempt leaked devices. -/
theorem leak_forges {Rl : Type} {IM J : ReqB Unit → Type} [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)]
    (S : Sgn (Leaf.Dg × Leaf.Dg) (ReqB Unit) Rl IM J (Leaf.Dg × Leaf.Dg)) (r : SqueezeOracle.Req) : ∃ A : GmN Unit (DevB Unit) (ReqB Unit) Rl Unit, A.Bd (2 ^ 21) 0 ∧
    pr (fun z : (Unit → DevB Unit) × ro.Ω => let P := S.gameF z.1 A [] [] ∅; let y := P.run (ro.ans z.2)
      ¬ ∃ w, Forged (fun j => (z.1 j).1) (y.2.1.map fun x => (x.1, x.2.2)) [] (pinU cidH) 1 chid 332 (phiU cidH) 15 y.2.2.2 (ro.log z.2 P ∅) () r.f r.al w ∧ ¬ Collides (fun j => (z.1 j).1) 1 chid 332 () r.al w) ≤ 1 / 2 ^ 120 := by
  refine ⟨.leak () fun x => .of (runPin x.1 r), .leak fun _ => (pin_only ..).ofN, pr_prod (by positivity) fun x => ?_⟩
  let a := (x ()).1
  refine (pr_or (p := fun ω => sig.Col (· ∈ ro.log ω (runPin a r) ∅)) (q := fun ω => ((runPin a r).run (ro.ans ω)).1 = none) fun ω w => by_contra fun b => w ?_).trans
    ((add_le_add (collision_rare ((pin_only ..).mono (fun _ => id) (by norm_num))) (refusal_rare a r)).trans (by norm_num))
  obtain ⟨b, d⟩ := not_or.1 b; obtain ⟨w, u, v⟩ := own_run d Subset.rfl b
  simp only [Sgn.gameF, Sgn.gameF_of]; erw [(Sgn.gameF_of _ _ ∅ ∅).1]
  exact ⟨w, ⟨nofun, nofun, u⟩, v _ _ rfl⟩
/-- The fixed format's signer meets the conditions on a device. -/
theorem signer_pin_ok : (signerB (pinU cidH) 1 chid 332).OK := signerB_ok (okD_pin cidH)
#print axioms signer_pin_ok
#print axioms own_run
#print axioms leaky_loses
#print axioms leak_forges
end LedgerRules.RecursiveRows.RecursiveSoundness
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding TowerField Sq PT SlotPrograms CompiledCircuits.BlakeRowVerifier LedgerRules.RecursiveRows.RecursiveSoundness
open BlakeCipher (ρ rho1)
open LedgerRules.ChainCircuits (W4 encW decW hashT)
attribute [-instance] TowerProofs.BlakeCipher.finK
set_option maxRecDepth 20000
attribute [local irreducible] fK fD instFintypeQ pr av simP hashT Sgn.outG SqueezeOracle.all priv okD cidH in
/-- row_indUC for the fixed format, at 2^100 calls and 2^30 requests -/
theorem indUC_pin {Rq X Θ : Type} [Fintype Rq] [Fintype Θ] [Nonempty Θ] (f : Rq → W4) (w : Bool → Θ → Rq → (Leaf.Dg × Leaf.Dg) × W4 × Leaf.Dg) {A : GmP Unit X Rq (W4 × Dev.Rl (pinU cidH)) Bool} {a n} (h : A.Bd a n) (ha : a ≤ 2 ^ 100) (hn : n ≤ 2 ^ 30) :
    let u := fun b θ r => hashT 1 chid 202 [(w b θ r).2.1, decW (tkB 1 chid (w b θ r).1)]
    let R := fun b => av fun θ => pr fun z : (Rq → _) × Cw => (sgU (pinU cidH) 1 chid 332 (fun r => ((w b θ r).1, ⟨f r, (w b θ r).2.1, (w b θ r).2.2⟩)) fun _ v => v).outG ((), z.1) (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) (A.tell (u b θ)) () = true
    let D := fun b => av fun θ => simP (pinU cidH) (fun r => (encW (f r)).l ++ (encW (u b θ r)).l) a (A.tell (u b θ))
    |R false - R true| ≤ (1 + 1 / 2 ^ 152) * |D false - D true| + 1 / 2 ^ 88 := by
  intro u R D; obtain ⟨-, l, v, w5, -⟩ := pin_nums
  have q : a + n * all (pinU cidH) ≤ 2 ^ 101 := by have := Nat.mul_le_mul hn l; omega
  refine (row_indUC (okD_pin cidH) w5 f w h (by omega)).trans ?_
  change ρ ^ _ * (|D false - D true| + _ + 1) - 1 ≤ _
  have x0 := abs_nonneg (D false - D true); generalize |D false - D true| = x at x0 ⊢; generalize a + n * all (pinU cidH) = Q at q ⊢
  have p : ∀ k : ℕ, (k : ℝ) ≤ 2 ^ 103 → ρ ^ k ≤ 1 + 1 / 2 ^ 152 := fun k b => by
    refine (pow_le_pow_left₀ (zero_le_one.trans rho1) ((add_comm ..).trans_le (Real.add_one_le_exp (1 / 2 ^ 256))) k).trans ?_
    rw [← Real.exp_nat_mul]
    exact (Real.exp_le_exp.2 (show _ ≤ (1 / 2 ^ 153 : ℝ) by linarith)).trans ((Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num))
  have p := p (4 * Q) (by exact_mod_cast (by omega : 4 * Q ≤ 2 ^ 103))
  have r : ρ ≤ 2 := by unfold ρ; norm_num
  have r0 := zero_le_one.trans rho1
  replace ha : (a : ℝ) ≤ 2 ^ 100 := by exact_mod_cast ha
  replace hn : (n : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hn
  rw [v]; push_cast
  have u : (n : ℝ) * (2 * (a * 4220) + n * 4220) ≤ 2 ^ 30 * 2 ^ 114 := mul_le_mul hn (by linarith) (by positivity) (by positivity)
  have y : a * ((ρ + 1) / 2 ^ 192) ≤ 2 ^ 100 * (3 / 2 ^ 192) := mul_le_mul ha (by linarith) (by positivity) (by positivity)
  exact (sub_le_sub_right (mul_le_mul p (show _ ≤ x + 1 / 2 ^ 89 + 1 by linarith) (by positivity) (by positivity)) 1).trans (by linarith)
#print axioms indUC_pin
end TowerProofs.SqueezeOracle
