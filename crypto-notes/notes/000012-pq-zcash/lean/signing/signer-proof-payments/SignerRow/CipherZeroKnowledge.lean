import SignerRow.CipherUnforgeability
import SignerRow.RowZeroKnowledge
/-! Zero knowledge under the cipher asked both ways (k uniform and shut); and real against dummy rows with u in the reply, down to a test on the values u alone. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding TowerField Sq
open BlakeCipher (ρ rho1)
attribute [local irreducible] fK fD instFintypeQ
variable {Key Tk Rq Rl X Θ σ : Type} {IM J : Rq → Type}
theorem av_abs [Fintype X] [Nonempty X] {f g : X → ℝ} {e} (h : ∀ x, |f x - g x| ≤ e) : |av f - av g| ≤ e :=
  have k : ∀ {f g : X → ℝ}, (∀ x, |f x - g x| ≤ e) → av f - av g ≤ e := fun h => sub_le_iff_le_add.2 ((av_le fun x => sub_le_iff_le_add.1 (le_of_abs_le (h x))).trans_eq ((av_add ..).trans (congrArg (· + _) (av_const _))))
  abs_sub_le_iff.2 ⟨k h, k fun x => (abs_sub_comm ..).trans_le (h x)⟩
theorem pr_not [Fintype X] [Nonempty X] (g : X → Bool) : pr (g · = false) = 1 - pr (g · = true) := by
  rw [eq_sub_iff_add_eq, pr_eq, pr_eq, ← av_add]; exact (congrArg av (funext fun x => by cases g x <;> simp)).trans (av_const _)
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype Rq] [Fintype Θ]
namespace Sgn
variable (N : List K) (f0 : ro.Ω)
/-- THE SIMULATED GAME over (counter, block): a new request draws all blocks' answers h and a tape, releases sm, writes tb; a repeat is answered from M -/
noncomputable def SP (tb : ∀ r, (J r ⊕ J r → Ov) → Rl → K × Out → Option Ov) (sm : ∀ r, (J r ⊕ J r → Ov) → Θ → Rl) : GmC Rq Rl (Finset Ent) → (Rq → Option Rl) → (K × Out → Ov) → ℝ
  | .ret x, _, _ => if x = ∅ then 1 else 0
  | .ask z k, M, f => SP tb sm (k (ro.ans (mixC N f0 (f (z.1, z.2.2) ·.2.1)) z)) M f
  | .peek t w k, M, f => SP tb sm (k fun v => mixC N f0 (f (t, w) ·.2.1) (t, v, w)) M f
  | .sign r k, M, f => (M r).elim (av fun h => av fun θ => SP tb sm (k (sm r h θ)) (update M r (sm r h θ)) (ov f (tb r h (sm r h θ)))) fun l => SP tb sm (k l) M f
/-- both kinds of call become reads of the block under the counters N; output true = the empty set -/
noncomputable def onC : GmP Unit X Rq Rl Bool → List Out × Finset Pt → GmC Rq Rl (Finset Ent)
  | .ret b, _ => .ret (if b then ∅ else {default})
  | .ask q k, s => peekL (q.elim id id).1 N fun g => let e := anF (mixC N f0 fun z => g z.1 z.2.1) s q; onC (k e.1) e.2
  | .sign _ r k, s => .sign r fun l => onC (k l) s
  | .leak _ _, _ => .ret {default}
/-- THE GAME: the bit that A outputs; x.2 = the secrets, never shown -/
noncomputable def outG (S : Sgn Key Rq Rl IM J (Leaf.Dg × Leaf.Dg)) (x : Key × (Rq → Leaf.Dg × Leaf.Dg)) (f : ro.Ω) (an : σ → Qy → En × σ) : GmP Unit X Rq Rl Bool → σ → Bool
  | .ret b, _ => b
  | .ask q k, s => outG S x f an (k (an s q).1) (an s q).2
  | .sign _ r k, s => outG S x f an (k ((S.run x.1 r (x.2 r)).run (ro.ans f))) s
  | .leak _ _, _ => false
variable {N f0} {S : Sgn Key Rq Rl IM J (Leaf.Dg × Leaf.Dg)} {x : Key × (Rq → Leaf.Dg × Leaf.Dg)} {a n d : ℕ} {A : GmP Unit X Rq Rl Bool}
theorem onC_bd (h : A.Bd a n) : ∀ s, (onC N f0 A s).Bd (a * N.length) n := by
  induction h with
  | ret | leak => exact fun _ => .ret
  | ask _ ih => intros; rw [Nat.succ_mul]; exact peek_bd _ _ fun _ => ih ..
  | sign _ ih => exact fun _ => .sign fun _ => ih ..
attribute [local irreducible] pr Tr sm in
theorem transO {φ} (b : ∀ x r k, Only φ (S.run x r k) d) (h : A.Bd a n) (v) : ∀ T U, Kn T U → #U + 4 * (a + n * d) ≤ 2 ^ 133 → Tr (4 * (a + n * d)) U (fun ω => S.outG x (fo ω) (fun _ q => ((SC.cip ff).ans ω q, ())) A () = v)
    fun f => (pr fun τ : Fin a → Out => S.outG x f (anF f) A (.ofFn τ, T) = v) + a * ((ρ + 1) / 2 ^ 192) := by
  have r0 := zero_le_one.trans rho1
  induction h with
  | ret | leak => intros; simp only [outG]; exact (Tr.leaf _).mono (Nat.zero_le _) (fun _ _ => id) (sum_le_sum fun _ _ => le_add_of_le_of_nonneg ((pr_eq _).trans (av_const _)).ge (by positivity)) fun _ => by split <;> norm_num
  | @sign j r k a n _ ih =>
    intro T U t l; rw [Nat.succ_mul n, ← add_assoc a, mul_add] at l ⊢
    exact Tr.prog (b x.1 r (x.2 r)) (X := fun y _ ω => S.outG x (fo ω) (fun _ q => ((SC.cip ff).ans ω q, ())) (k y) () = v) (Y := fun y _ f => (pr fun τ : Fin a → Out => S.outG x f (anF f) (k y) (.ofFn τ, T) = v) + a * ((ρ + 1) / 2 ^ 192))
      (fun _ _ _ => add_nonneg (pr_nonneg _) (by positivity)) U ∅ (by omega) fun y _ V u => ih y T V (t.ext u) (by have := u.2.1; omega)
  | @ask q k a n _ ih =>
    intro T U t l
    refine (Tr.pick (m := 4 * (a + n * d)) (B := a * ((ρ + 1) / 2 ^ 192)) (by omega) t (by positivity) (fun _ _ => ⟨le_add_of_nonneg_left (pr_nonneg _), (add_comm ..).trans_le (add_le_add_right (pr_le_one _) _)⟩)
      (fun e V u w => ih e _ V w (by omega)) q).mono (by omega) (fun _ _ => id) (sum_le_sum fun f _ => le_of_eq ?_) fun _ => add_nonneg (av_nn fun _ => add_nonneg (pr_nonneg _) (by positivity)) (by positivity)
    rw [av_add, av_const, Nat.cast_succ, add_mul, one_mul, add_assoc, ← pr_equiv (Fin.consEquiv fun _ => Out), pr_avg]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]; rfl
theorem _root_.TowerProofs.SqueezeOracle.Tr.all {m E Y} (h : Tr m ∅ E Y) : pr E ≤ ρ ^ m * av Y := by
  have u : cn ff ∅ = univ := eq_univ_of_forall fun _ => mC.2 fun _ m => (notMem_empty _ m).elim
  have v : cF ∅ = univ := eq_univ_of_forall fun _ => mF.2 fun _ m => (notMem_empty _ m).elim
  have p : (0 : ℝ) < Fintype.card ro.Ω := by exact_mod_cast Fintype.card_pos
  have c : (0 : ℝ) < Fintype.card Cw := by exact_mod_cast Fintype.card_pos
  have := h (Fintype.card Cw / Fintype.card ro.Ω) (by positivity) (by rw [u, v, card_univ, card_univ, div_mul_cancel₀ _ p.ne'])
  rw [u, v] at this; exact (pr_card this).trans_eq (by rw [av]; field_simp)
variable {F : Key → Tk} {nu nm opn pt l} (o : S.OK F nm opn pt (1 / 2 ^ 512) l) (t : S.Ctr N nu)
include o t
theorem onC_eq {f} (A : GmP Unit X Rq Rl Bool) : let ω := mixC N f0 f; ∀ s D, (S.resC ω x (onC N f0 A s) D).1 = ∅ ↔ S.outG x ω (anF ω) A s = true := by
  intro ω; induction A with
  | ret b => intros; cases b <;> simp [onC, resC, outG]
  | leak => intros; simp [onC, resC, outG]
  | sign j r k ih => intros; rw [onC, resC, outG, (run_ok o ..).1, ih]
  | ask q k ih =>
    intro s D; obtain ⟨g, u, e⟩ := resC_peek (S := S) (ω := ω) N _
    have w := sm_eq (f := mixC N f0 fun z => g z.1 z.2.1) (g := ω) (T := s.2) (q := q) (fun z y => if_ctx_congr Iff.rfl (fun m => (u _ m _).trans ((if_pos m).trans (congrArg (fun b => f (z.1, z.2.1, b)) (y.resolve_right (by have := t.k z m; omega)).symm))) fun _ => rfl) (s.1.headD default)
    rw [onC, e, outG, ← ih _ _ D, anF, w.1, ← anF]
theorem unlC (y) {sm : ∀ r, _ → Θ → Rl} (law : ∀ r h (G : Rl → ℝ), (av fun g => G (S.vc f0 (y, r) g h).1) = av fun θ => G (sm r h θ)) {A : GmC Rq Rl _} {q} (b : A.Bd q n) :
    |pr (fun z : (Rq → _) × ro.Ω => (S.resC (mixC N f0 z.2) (y, z.1) A ∅).1 = ∅) - av (SP N f0 (S.tc nu nm opn pt) sm A fun _ => none)| ≤ n * (2 * q + n * l) * (1 / 2 ^ 256) := by
  let gs : Finset Ent × Finset Ent → List Key := fun z => if z.1 = ∅ then [y] else []
  have g : ∀ z, y ∈ gs z ↔ z.1 = ∅ := fun z => by simp [gs]
  have e : ∀ κ M D f, ShapeFamily.VS (S.sc nu nm opn f0 κ) (hc N f0 gs y y A M D) f = SP N f0 (S.tc nu nm opn pt) sm A M f := fun κ => by
    clear b; induction A with
    | ret x => exact fun _ _ _ => by simp only [hc, ShapeFamily.VS, SP, g, decide_eq_true_eq]
    | ask _ _ ih | peek _ _ _ ih => exact fun _ _ _ => ih ..
    | sign r k ih =>
      intro M D f; rw [hc, SP]; cases M r; swap; exact ih ..
      refine .trans ?_ (congrArg av (funext fun h => law r h fun l => SP N f0 _ sm (k l) (update M r l) (ov f (S.tc nu nm opn pt r h l))))
      rw [← av_ev (κ r)]; refine (av_prod _).trans ((av_const (X := Leaf.Dg) _).symm.trans (congrArg av (funext fun s => congrArg av (funext fun g => ?_)))).symm
      rw [show (S.sc nu nm opn f0 κ (y, r)).sim () (s, g) = _ from out_c o (y, r) s g]; exact (ih ..).symm
  rw [show pr _ = av fun κ => av fun f => ShapeFamily.VR (S.sc nu nm opn f0 κ) f (hc N f0 gs y y A (fun _ => none) ∅) by
    rw [pr_swap, pr_av, av_comm, ← av_equiv cur]; refine congrArg av (funext fun f => ?_)
    simp only [← g]; rw [← pr_equiv (Equiv.arrowProdEquivProdArrow ..).symm, pr_avg]; exact congrArg av (funext fun κ => hc_real o t _ (fun _ => none) ∅ nofun), ← av_const (X := Rq → Leaf.Dg) (av (SP N f0 _ sm A _))]
  exact av_abs fun κ => funext (e κ _ ∅) ▸ ShapeFamily.zk (sc_ok (f0 := f0) (κ := κ) o t) (fun r => (Fintype.card_sum.trans (congrArg _ Fintype.card_sum)).trans_le (o.len r.2)) (by positivity) (hc_bd b n le_rfl _ ∅)
attribute [local irreducible] pr av outG resC onC SP in
theorem indP {φ} (b : ∀ x r k, Only φ (S.run x r k) d) (h : A.Bd a n) (q0 : a + n * d ≤ 2 ^ 131) (y) {sm : _ → ∀ r, _ → Θ → Rl} (law : ∀ f0 r h (G : Rl → ℝ), (av fun g => G (S.vc f0 (y, r) g h).1) = av fun θ => G (sm f0 r h θ)) :
    let r := pr fun z : (Rq → _) × Cw => S.outG (y, z.1) (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) A () = true
    let s := av fun τ : Fin a → Out => av fun f0 => av (SP N f0 (S.tc nu nm opn pt) (sm f0) (onC N f0 A (.ofFn τ, ∅)) fun _ => none)
    let δ := n * (2 * (a * N.length : ℕ) + n * l) * (1 / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192); r ≤ ρ ^ (4 * (a + n * d)) * (s + δ) ∧ 1 - r ≤ ρ ^ (4 * (a + n * d)) * (1 - s + δ) := by
  intro r s δ; let u := fun v => pr fun z : (Fin a → Out) × (Rq → _) × ro.Ω => S.outG (y, z.2.1) z.2.2 (anF z.2.2) A (.ofFn z.1, ∅) = v
  have k : ∀ v, pr (fun z : (Rq → _) × Cw => S.outG (y, z.1) (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) A () = v) ≤ ρ ^ (4 * (a + n * d)) * (u v + a * ((ρ + 1) / 2 ^ 192)) := fun v => by
    refine (pr_av _).trans_le ((av_le fun κ => (transO (x := (y, κ)) b h v ∅ ∅ ⟨Subset.rfl, fun _ => .inl⟩ (by rw [card_empty]; omega)).all).trans_eq ((av_mul ..).trans (congrArg _ ?_)))
    simp only [av_add, av_const]; rw [show u v = _ from (pr_swap _).trans (pr_av _), av_prod]
  have e : |u true - s| ≤ _ := (congrArg (|· - s|) (pr_av _)).trans_le (av_abs fun τ => (congrArg (|· - _|) (pr_mixC N _)).trans_le (av_abs fun f0 =>
    (congrArg (|pr · - _|) (funext fun z : _ × ro.Ω => propext (onC_eq (x := (y, z.1)) (f := z.2) o t A (.ofFn τ, ∅) ∅).symm)).trans_le (unlC o t y (law f0) (onC_bd (N := N) (f0 := f0) h (.ofFn τ, ∅)))))
  have p := pow_nonneg (zero_le_one.trans rho1) (4 * (a + n * d)); have e := abs_le.1 e
  exact ⟨(k true).trans (mul_le_mul_of_nonneg_left (by unfold δ; linarith [e.2]) p), (pr_not _).ge.trans ((k false).trans (mul_le_mul_of_nonneg_left (by rw [show u false = 1 - u true from pr_not _]; unfold δ; linarith [e.1]) p))⟩
end Sgn
open PT SlotPrograms CompiledCircuits.BlakeRowVerifier
open LedgerRules.ChainCircuits (W4 encW decW hashT)
variable {c : Par} {net : UInt64} {chw : W4} {m : ℕ} (t : okD c net chw m = true)
variable (c) in
/-- THE SIMULATOR under the cipher: it reads the words x r = (f, u) alone, and plays the cipher itself -/
noncomputable def simP (x : Rq → List K) (a : ℕ) (A : GmP Unit X Rq (Dev.Rl c) Bool) : ℝ := let N := ctrs (nM c + 1) (c.s.t * 2 ^ c.s.d); av fun τ : Fin a → Out => av fun f0 => av (Sgn.SP N f0
  ((⟨fun r => CompiledCircuits.dg (x r) 0, fun _ j => j, fun _ _ => default, fun _ _ _ => default, fun _ _ _ _ => .ret default⟩ : Sgn Unit Rq _ (fun _ => Fin (nM c + 1)) (fun _ => Cl c) _).tc default (fun _ => Dev.nm c _) (fun _ => Dev.opn) fun _ => Dev.shown)
  (fun r h (τ : (FF c []).Tp (CC c [])) => let h := fun j => (h (.inr j) (h (.inl j) (CompiledCircuits.dg (x r) 0)).1).1; (play (stg (coB c (x r) h) (ro.ans f0)) ((FF c (x r)).gp ((FF c (x r)).sim (C := CC c (x r)) τ)) [], h))
  (Sgn.onC N f0 A (.ofFn τ, ∅)) fun _ => none)
include t
attribute [local irreducible] Fr.gp Fr.colH Fr.hon Fr.mask Fr.sim play pr stg av Sgn.SP Sgn.onC Sgn.outG SqueezeOracle.all in
/-- ROWS HIDE UNDER THE CIPHER: A picks every ask, al, f, nu and calls both ways; k is a uniform function of the request -/
theorem row_indC (w5 : c.s.w = 5) (w : Rq → (Leaf.Dg × Leaf.Dg) × Req) {A : GmP Unit X Rq (Dev.Rl c) Bool} {a n} (h : A.Bd a n) : let Q := a + n * all c; Q ≤ 2 ^ 131 →
    let r := pr fun z : (Rq → _) × Cw => (sgU c net chw m w fun _ v => v).outG ((), z.1) (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) A () = true
    let s := simP c (fun r => (signerB c net chw m).x (tkB net chw (w r).1) (w r).2) a A
    let δ := n * (2 * (a * priv c : ℕ) + n * priv c) * (1 / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192); r ≤ ρ ^ (4 * Q) * (s + δ) ∧ 1 - r ≤ ρ ^ (4 * Q) * (1 - s + δ) := fun q0 => by
  have K := signerB_ok t; have o := Dev.ok5 K w5
  rw [show a * priv c = a * _ from congrArg _ (ctrs_len ..).symm]
  refine Sgn.indP (S := sgU c net chw m w fun _ v => v) (F := id) (N := ctrs (nM c + 1) (c.s.t * 2 ^ c.s.d)) (nu := fun r => (w r).2.nu) ⟨fun r => o.len (w r).2, fun r v => o.km (w r).2 _, fun r => o.kc (w r).2, fun _ r => o.pub _ _, fun r => o.ms _, fun _ r => o.new _ _,
    fun f _ r => o.pt f _ _, fun f _ r => o.hid f _ _, fun _ _ _ _ _ _ _ => rfl⟩ ⟨fun _ _ _ => rfl, fun r _ i => List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩),
    fun r _ _ j => List.mem_append_right _ (List.mem_append.2 (by obtain j | j := j <;> [left; right] <;> exact List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩)), ctrs_kind⟩ (fun _ r k => run_only t (w r).1 (w r).2 k) h q0 () fun f0 r h G => ?_
  show (av fun g => G ((signerB c net chw m).sgn.vw f0 (w r).1 (w r).2 g fun j => h (.inr j) (h (.inl j) (encW (w r).2.f)).1).1) = _
  simp only [Dev.vw_eq K]; exact Dev.law K f0 _ _ _ fun v => G (v, _)
omit t in
/-- the reply carries U r -/
def Gm.tell (U : Rq → X) : Gm Rq (X × Rl) Bool → Gm Rq Rl Bool
  | .ret b => .ret b
  | .ask z k => .ask z fun e => (k e).tell U
  | .sign r k => .sign r fun l => (k (U r, l)).tell U
attribute [local irreducible] pr av simU hashT in
/-- REAL AND DUMMY ROWS: asks, al, nu and k hang on a hidden coin θ in any two ways w 0, w 1, on the same labels f; the reply is (u, row). What is left is D, a test that reads the values u alone -/
theorem row_indU [Fintype X] [Nonempty X] [Nonempty Θ] (f : Rq → W4) (w : Bool → X → Rq → (Leaf.Dg × Leaf.Dg) × W4 × Leaf.Dg) (k : Bool → X → Rq → Θ → Leaf.Dg × Leaf.Dg) {p : ℝ} (l : 1 / 2 ^ 384 ≤ p) (g : ∀ b θ r z, pr (k b θ r · = z) ≤ p) (f0)
    {A : Gm Rq (W4 × Dev.Rl c) Bool} {q n} (b : A.Bd q n) : let u := fun b θ r => hashT net chw 202 [(w b θ r).2.1, decW (tkB net chw (w b θ r).1)]
    let R := fun b => av fun θ => pr fun x : ro.Ω × (Fin n → Θ) => ∃ y, (sgU c net chw m (fun r => ((w b θ r).1, ⟨f r, (w b θ r).2.1, (w b θ r).2.2⟩)) (k b θ)).res (mix f0 x.1) () (A.tell (u b θ)) (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true
    let D := fun U : Rq → W4 => av (simU c (fun r => (encW (f r)).l ++ (encW (U r)).l) f0 (A.tell U))
    |R false - R true| ≤ |(av fun θ => D (u false θ)) - av fun θ => D (u true θ)| + 2 * (n * (2 * q + n * priv c) * p) := by
  intro u R D
  have e : ∀ U, (A.tell U).Bd q n := fun U => by clear R D; induction b; exacts [.ret, .ask ‹_›, .sign fun _ => ‹∀ _, (Gm.tell ..).Bd ..› _]
  have v := fun b => abs_le.1 (show |R b - av fun θ => D (u b θ)| ≤ _ from av_abs fun θ => row_indB _ _ t l (g b θ) f0 (e _))
  have := v false; have := v true; have := le_abs_self ((av fun θ => D (u false θ)) - av fun θ => D (u true θ)); have := neg_abs_le ((av fun θ => D (u false θ)) - av fun θ => D (u true θ))
  exact abs_le.2 ⟨by linarith, by linarith⟩
omit t in
/-- The premise g of row_indU fails for a mask secret that θ and the request fix, as a dummy's is: it then forces p ≥ 1. -/
theorem fixed_guess [Nonempty Θ] {k : Θ → Leaf.Dg × Leaf.Dg} {z p} (e : ∀ v, k v = z) (g : ∀ z, pr (k · = z) ≤ p) : 1 ≤ p :=
  ((pr_eq _).trans ((congrArg av (funext fun v => if_pos (e v))).trans (av_const _))).ge.trans (g z)
omit t in
/-- the reply carries U r -/
def GmP.tell (U : Rq → σ) : GmP Unit X Rq (σ × Rl) Bool → GmP Unit X Rq Rl Bool
  | .ret b => .ret b
  | .ask z k => .ask z fun e => (k e).tell U
  | .sign i r k => .sign i r fun l => (k (U r, l)).tell U
  | .leak i k => .leak i fun x => (k x).tell U
attribute [local irreducible] pr av simP hashT Sgn.outG SqueezeOracle.all priv in
/-- REAL AND DUMMY ROWS THAT REPEAT: as row_indU, under the cipher, but the mask secret is a hidden uniform function of the request, so that a repeated request gets the same row on both sides -/
theorem row_indUC [Nonempty Θ] (w5 : c.s.w = 5) (f : Rq → W4) (w : Bool → Θ → Rq → (Leaf.Dg × Leaf.Dg) × W4 × Leaf.Dg) {A : GmP Unit X Rq (W4 × Dev.Rl c) Bool} {a n} (h : A.Bd a n) : let Q := a + n * all c; Q ≤ 2 ^ 131 →
    let u := fun b θ r => hashT net chw 202 [(w b θ r).2.1, decW (tkB net chw (w b θ r).1)]
    let R := fun b => av fun θ => pr fun z : (Rq → _) × Cw => (sgU c net chw m (fun r => ((w b θ r).1, ⟨f r, (w b θ r).2.1, (w b θ r).2.2⟩)) fun _ v => v).outG ((), z.1) (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) (A.tell (u b θ)) () = true
    let D := fun b => av fun θ => simP c (fun r => (encW (f r)).l ++ (encW (u b θ r)).l) a (A.tell (u b θ))
    let δ := n * (2 * (a * priv c : ℕ) + n * priv c) * (1 / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192)
    |R false - R true| ≤ ρ ^ (4 * Q) * (|D false - D true| + 2 * δ + 1) - 1 := by
  intro Q q0 u R D δ
  have e : ∀ U, (A.tell U).Bd a n := fun U => by
    clear R D δ q0 Q; induction h; exacts [.ret, .ask ‹_›, .sign fun _ => ‹∀ _, (GmP.tell ..).Bd ..› _, .leak ‹_›]
  have n1 : ∀ g : Θ → ℝ, (av fun θ => 1 - g θ) = 1 - av g := fun g => eq_sub_of_add_eq ((av_add ..).symm.trans ((congrArg av (funext fun _ => sub_add_cancel ..)).trans (av_const _)))
  have v := fun b θ => row_indC t w5 (fun r => ((w b θ r).1, ⟨f r, (w b θ r).2.1, (w b θ r).2.2⟩)) (e (u b θ)) q0
  have x : ∀ b, R b ≤ ρ ^ (4 * Q) * (D b + δ) := fun b => (av_le fun θ => (v b θ).1).trans_eq ((av_mul ..).trans (congrArg _ ((av_add ..).trans (congrArg _ (av_const _)))))
  have y : ∀ b, 1 - R b ≤ ρ ^ (4 * Q) * (1 - D b + δ) := fun b => (n1 _).ge.trans ((av_le fun θ => (v b θ).2).trans_eq ((av_mul ..).trans (congrArg _ ((av_add ..).trans (congrArg₂ (· + ·) (n1 _) (av_const _))))))
  have p := pow_nonneg (zero_le_one.trans rho1) (4 * Q)
  have := mul_le_mul_of_nonneg_left (le_abs_self (D false - D true)) p; have := mul_le_mul_of_nonneg_left (neg_abs_le (D false - D true)) p
  have := x false; have := x true; have := y false; have := y true
  exact abs_le.2 ⟨by linarith, by linarith⟩
#print axioms row_indC
#print axioms row_indU
#print axioms row_indUC
#print axioms fixed_guess
end TowerProofs.SqueezeOracle
