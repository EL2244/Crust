import SignerRow.DeviceUnforgeability
/-! row_zk, zero knowledge of the rows under a live draw (not indistinguishability: the hop on u is the test D of row_indU): the attacker picks every ask, al, label and nu (any number of rows on one nu); the device draws dr. A simulator that reads (f, u) alone answers all requests. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding PT SlotPrograms CompiledCircuits.BlakeRowVerifier TowerField
open LedgerRules.ChainCircuits (W4)
attribute [local irreducible] instFintypeQ fK fD
variable {Key Tk Rq Rl Sd Θ : Type} {IM J : Rq → Type}
namespace Sgn
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype Θ]
/-- THE SIMULATED GAME: a request draws the answers h of all blocks and a tape, releases sm, and writes the table tb (the opened columns) into the function -/
noncomputable def SG (tb : ∀ r, (J r ⊕ J r → Out) → Rl → In → Option Out) (f0 : ro.Ω) (sm : ∀ r, (J r → Out) → Θ → Rl) : Gm Rq Rl Bool → ro.Ω → ℝ
  | .ret b, _ => if b then 1 else 0
  | .ask z k, f => SG tb f0 sm (k (ro.ans (mix f0 f) z)) f
  | .sign r k, f => av fun h => av fun θ => SG tb f0 sm (k (sm r (h ∘ .inr) θ)) (ov f (tb r h (sm r (h ∘ .inr) θ)))
theorem unl {S : Sgn Key Rq Rl IM J Sd} {F : Key → Tk} {nm opn pt p ℓ} (o : S.OK F nm opn pt p ℓ) (p0 : 0 ≤ p) (f0 a) {sm : ∀ r, (J r → Out) → Θ → Rl}
    (law : ∀ r h (G : Rl → ℝ), (av fun g => G (S.vw f0 a r g h).1) = av fun θ => G (sm r h θ)) {A : Gm Rq Rl Bool} {q n} (b : A.Bd q n) :
    |pr (fun x : ro.Ω × (Fin n → Sd) => ∃ y, S.res (mix f0 x.1) a A (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true) - av (SG (S.tbl nm opn pt) f0 sm A)| ≤ n * (2 * q + n * ℓ) * p := by
  let gs : Bool × List Rq × Finset Ent → List Key := fun y => if y.1 then [a] else []
  have g : ∀ y, a ∈ gs y ↔ y.1 = true := fun y => by simp [gs]
  have e : ∀ R D f, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a a A R D) f = SG (S.tbl nm opn pt) f0 sm A f := by
    clear b; induction A with
    | ret x => exact fun _ _ _ => by simp only [hy, ShapeFamily.VS, SG, g, Bool.decide_eq_true]
    | ask z _ ih => intro R D f; rw [SG, show ro.ans (mix f0 f) z = _ from ans_mix (g := fun _ => f z) rfl fun _ x => if_neg x]; exact ih _ _ _ _
    | sign r k ih =>
      intro R D f
      refine .trans ?_ (congrArg av (funext fun h => law r (h ∘ .inr) fun l => SG (S.tbl nm opn pt) f0 sm (k l) (ov f (S.tbl nm opn pt r h l))))
      rw [← av_sum2]; refine (av_prod _).trans ((av_const (X := Sd) _).symm.trans (congrArg av (funext fun s => congrArg av (funext fun g => ?_)))).symm
      rw [show (S.sch nm opn f0 (a, r)).sim () (s, g) = _ from out_eq o (a, r) s g]; exact (ih _ _ _ _).symm
  have := ShapeFamily.zk (sch_ok (f0 := f0) o p0) (fun r => (Fintype.card_sum.trans (congrArg _ Fintype.card_sum)).trans_le (o.len r.2)) p0 (hy_bd (f0 := f0) (gs := gs) (a := a) (b := a) b [] ∅)
  rw [funext (e [] ∅)] at this
  rw [pr_avg]; simp only [← g, hy_real o b]; exact this
end Sgn
variable (c : Par) (net : UInt64) (chw : W4) (m : ℕ) (w : Rq → (Leaf.Dg × Leaf.Dg) × Req) (k : Rq → Θ → Leaf.Dg × Leaf.Dg)
/-- the device's run on the ask and request w r, with the secret k r dr -/
noncomputable def sgU : Sgn Unit Rq (Dev.Rl c) (fun _ => Fin (nM c + 1)) (fun _ => Cl c) Θ := let S := (signerB c net chw m).sgn
  ⟨fun r => S.lab (w r).2, fun _ j => j, fun r v => S.mp (w r).2 (k r v), fun _ r => S.cb (w r).1 (w r).2, fun _ r => S.pub (w r).1 (w r).2⟩
theorem sgU_run (r v) : (sgU c net chw m w k).run () r v = (signerB c net chw m).sgn.run (w r).1 (w r).2 (k r v) := rfl
/-- THE SIMULATOR reads the words x r = (f, u); no ask, no al, no nu, no mask -/
noncomputable def simU (x : Rq → List K) (f0 : ro.Ω) : Gm Rq (Dev.Rl c) Bool → ro.Ω → ℝ :=
  Sgn.SG ((⟨fun r => CompiledCircuits.dg (x r) 0, fun _ j => j, fun _ _ => default, fun _ _ _ => default, fun _ _ _ _ => .ret default⟩ : Sgn Unit Rq _ (fun _ => Fin (nM c + 1)) (fun _ => Cl c) Unit).tbl (fun _ => Dev.nm c _) (fun _ => Dev.opn) fun _ => Dev.shown) f0
    fun r h (τ : (FF c []).Tp (CC c [])) => let h := fun j => (h j).1; (play (stg (coB c (x r) h) (ro.ans f0)) ((FF c (x r)).gp ((FF c (x r)).sim (C := CC c (x r)) τ)) [], h)
variable {c net chw m} [Fintype Θ] [Nonempty Θ]
attribute [local irreducible] Fr.gp Fr.colH Fr.hon Fr.mask Fr.sim play pr stg av Sgn.SG in
/-- ROWS HIDE from holders of all keys: q calls, n rows, ANY function f0 off columns and masks, refusals included; p = the best guess at k over the draw -/
theorem row_indB (t : okD c net chw m = true) {p : ℝ} (l : 1 / 2 ^ 384 ≤ p) (g : ∀ r z, pr (k r · = z) ≤ p) (f0) {A : Gm Rq (Dev.Rl c) Bool} {q n} (b : A.Bd q n) :
    |pr (fun x : ro.Ω × (Fin n → Θ) => ∃ y, (sgU c net chw m w k).res (mix f0 x.1) () A (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true) - av (simU c (fun r => (signerB c net chw m).x (tkB net chw (w r).1) (w r).2) f0 A)| ≤ n * (2 * q + n * priv c) * p := by
  have K := signerB_ok t; have o := Dev.sgn_ok K; have l2 := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
  refine Sgn.unl (S := sgU c net chw m w k) (F := id) ⟨fun r => o.len (w r).2, fun r v => o.km (w r).2 _, fun r => o.kc (w r).2, fun _ r => o.pub _ _, fun r i z => (pr_mono fun v e => e ▸ rfl).trans (g r (z.2.1, z.2.2.1)),
    fun _ r j z => (o.new _ _ j z).imp (·.trans l) (·.trans l2), fun f _ r => o.pt f _ _, fun f _ r h v j z x => (o.hid f _ _ h v j z x).imp (·.trans (mul_le_mul_of_nonneg_right l (pr_nonneg _))) (·.trans (mul_le_mul_of_nonneg_right l2 (pr_nonneg _))),
    fun _ _ _ _ _ _ _ => rfl⟩ (le_trans (by positivity) l) f0 () (fun r h G => ?_) b
  show (av fun g => G ((signerB c net chw m).sgn.vw f0 (w r).1 (w r).2 g h).1) = _
  simp only [Dev.vw_eq K]; exact Dev.law K f0 _ _ _ fun v => G (v, _)
/-- a draw of 32 bytes, k at most j-to-1 on it -/
theorem draw_ok {k : Leaf.Dg → Leaf.Dg × Leaf.Dg} {j : ℕ} {z} (i : #{v | k v = z} ≤ j) : pr (k · = z) ≤ j / 2 ^ 256 := (pr_card (Nat.cast_le.2 i)).trans_eq (by rw [cD, Nat.cast_pow, Nat.cast_ofNat])
theorem all_hit {I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y] (z : Y) : ∀ l : List I, l.Nodup → pr (fun κ : I → Y => ∀ i ∈ l, κ i = z) ≤ pr (· = z) ^ l.length
  | [], _ => pr_le_one _
  | i :: l, h => by
    have h := List.nodup_cons.1 h
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (all_hit z l h.2) (pr_nonneg (· = z))).trans_eq (pow_succ' ..).symm)
    rw [← pr_and, pr_swap, pr_avg, pr_eq, av_upd i]
    exact congrArg av (funext fun κ => (pr_eq _).symm.trans (congrArg pr (funext fun y => propext (List.forall_mem_cons.trans (and_congr (by rw [Function.update_self]) (forall₂_congr fun j m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m h.1)]))))))
attribute [local irreducible] pr in
/-- a uniform k, known to all, is at most j-to-1 on the draw at EVERY request, but for this chance (j = 1 fails; j = 16 serves requests of 3,500 bits) -/
theorem draw_all [Fintype Rq] (j) : pr (fun κ : Rq × Leaf.Dg → Leaf.Dg × Leaf.Dg => ¬ ∀ r z, #{v | κ (r, v) = z} ≤ j) ≤ Fintype.card Rq * 2 ^ 512 / (2 ^ 256) ^ (j + 1) := by
  refine (pr_mono (q := fun κ => ∃ x : (Rq × Leaf.Dg × Leaf.Dg) × (Fin (j + 1) → Leaf.Dg), x.2.Injective ∧ ∀ i ∈ List.ofFn fun i => (x.1.1, x.2 i), κ i = x.1.2) fun κ x => ?_).trans ((pr_any (b := (1 / 2 ^ 512) ^ (j + 1)) fun x => ?_).trans_eq ?_)
  · push Not at x; obtain ⟨r, z, x⟩ := x; obtain ⟨e, u⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (j + 1)) ((Fintype.card_fin _).trans_le x)
    exact ⟨((r, z), e), e.2, List.forall_mem_ofFn_iff.2 fun i => (mem_filter.1 (u ⟨i, rfl⟩)).2⟩
  · by_cases i : x.2.Injective; swap; exact (pr_false fun _ y => i y.1).trans_le (by positivity)
    refine (pr_mono fun _ => And.right).trans ((all_hit _ _ (List.nodup_ofFn.2 fun _ _ e => i (congrArg (·.2) e))).trans ?_)
    rw [List.length_ofFn]; exact pow_le_pow_left₀ (pr_nonneg _) (one _ (by rw [Fintype.card_prod, cD, ← pow_add])) _
  · simp only [Fintype.card_prod, Fintype.card_fun, cD, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show 512 = 256 + 256 from rfl, pow_add 2, one_div_pow, mul_pow]; generalize 256 = b; field_simp
attribute [local irreducible] pr av simU in
/-- ZERO KNOWLEDGE UNDER A LIVE DRAW: k = κ (request, dr), κ uniform and shown to A whole -/
theorem row_zk [Fintype Rq] (t : okD c net chw m = true) (j : ℕ) (f0) {A : _ → Gm Rq (Dev.Rl c) Bool} {q n} (b : ∀ κ, (A κ).Bd q n) : pr (fun κ : Rq × Leaf.Dg → Leaf.Dg × Leaf.Dg => ¬
    |pr (fun x : ro.Ω × (Fin n → Leaf.Dg) => ∃ y, (sgU c net chw m w fun r v => κ (r, v)).res (mix f0 x.1) () (A κ) (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true) - av (simU c (fun r => (signerB c net chw m).x (tkB net chw (w r).1) (w r).2) f0 (A κ))| ≤
      n * (2 * q + n * priv c) * ((j + 1 : ℕ) / 2 ^ 256)) ≤ Fintype.card Rq * 2 ^ 512 / (2 ^ 256) ^ (j + 1 + 1) :=
  (pr_mono fun κ => mt fun i => row_indB w _ t (div_le_div₀ (by positivity) (by exact_mod_cast Nat.succ_pos j) (by positivity) (pow_le_pow_right₀ one_le_two (by omega))) (fun r z => draw_ok (i r z)) f0 (b κ)).trans (draw_all _)
#print axioms row_zk
#print axioms row_indB
end TowerProofs.SqueezeOracle
