import SignerRow.ManyFormats
/-! NO STATE: the secret of a run is a random FUNCTION of the request (the PRF's ideal), so repeats, clones and dead coins are inside the game. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
set_option linter.unusedSectionVars false
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf TowerField
attribute [local irreducible] fK fD
variable {Key Tk Rq Rl Sd ι α β W : Type} {IM J : Rq → Type}
/-- a repeated request is answered from the table M -/
noncomputable def Gm.memo : Gm Rq Rl α → (Rq → Option Rl) → Gm Rq Rl α
  | .ret a, _ => .ret a
  | .ask z k, M => .ask z fun e => (k e).memo M
  | .sign r k, M => (M r).elim (.sign r fun l => (k l).memo (update M r l)) fun l => (k l).memo M
theorem Gm.Bd.memo {A : Gm Rq Rl α} {q n} (h : A.Bd q n) : ∀ M, (A.memo M).Bd q n := by
  induction h with
  | ret => exact fun _ => .ret
  | ask _ ih => exact fun _ => .ask fun _ => ih ..
  | @sign r _ _ _ _ ih => intro M; rw [Gm.memo]; cases M r; exacts [.sign fun _ => ih .., (ih ..).le le_rfl (Nat.le_succ _)]
theorem pr3 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (E : X → Y → Z → Prop) : pr (fun x : (X × Y) × Z => E x.1.1 x.1.2 x.2) = av fun x => av fun z => pr (E x · z) := by
  rw [← pr_equiv (Equiv.prodAssoc ..).symm, pr_avg]; exact congrArg av (funext fun x => (pr_swap _).trans (pr_avg _))
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι] [Fintype Rq]
namespace Sgn
variable (S : Sgn Key Rq Rl IM J Sd) (x : ι → Key × (Rq → Sd))
noncomputable def resF (ω : ro.Ω) (a : Key × (Rq → Sd)) : Gm Rq Rl α → Finset Ent → α × Finset Ent
  | .ret y, D => (y, D)
  | .ask z k, D => resF ω a (k (ro.ans ω z)) (insert (ro.ans ω z) D)
  | .sign r k, D => let v := S.vr ω a.1 r (a.2 r); resF ω a (k v.1) (D ∪ v.2)
/-- THE GAME; x i = key and secret function of device i. Result: output, requests, leaked devices, the attacker's own calls -/
noncomputable def gameF : GmN ι (Key × (Rq → Sd)) Rq Rl α → List (ι × Rq) → List ι → Finset Ent → OP In Ent (α × List (ι × Rq) × List ι × Finset Ent)
  | .ret a, R, L, D => .ret (a, R, L, D)
  | .ask z k, R, L, D => .ask z fun e => gameF (k e) R L (insert e D)
  | .sign i r k, R, L, D => (S.run (x i).1 r ((x i).2 r)).bind fun l => gameF (k l) ((i, r) :: R) L D
  | .leak i k, R, L, D => gameF (k (x i)) R (i :: L) D
noncomputable def onlyF (i : ι) : GmN ι (Key × (Rq → Sd)) Rq Rl α → Finset Ent → Gm Rq Rl (Finset Ent)
  | .ret _, D => .ret D
  | .ask z k, D => .ask z fun e => onlyF i (k e) (insert e D)
  | .sign j r k, D => if j = i then .sign r fun l => onlyF i (k l) D else Gm.of (fun l => onlyF i (k l) D) (S.run (x j).1 r ((x j).2 r))
  | .leak j k, D => if j = i then .ret ∅ else onlyF i (k (x j)) D
variable {S x}
theorem fresh {ω a} {E : α × Finset Ent → Prop} {A q n} (h : Gm.Bd A q n) : ∀ m ≥ n, ∀ (C : Rq → Option Sd) R D, (∀ r, ∀ s ∈ C r, (S.vr ω a r s).2 ⊆ D) →
    pr (fun κ => E (S.resF ω (a, ov κ C) A D)) = pr fun t : Fin m → Sd => ∃ y, S.res ω a (A.memo fun r => (C r).map (S.vr ω a r · |>.1)) (.ofFn t) R D = some y ∧ E (y.1, y.2.2) := by
  induction h with
  | ret => intros; simp [res, resF, Gm.memo, pr_eq, av_const]
  | ask _ ih => exact fun m l C R D c => ih _ m l C R _ fun r s u => (c r s u).trans (subset_insert ..)
  | @sign r k _ n _ ih =>
    intro m l C R D c; rw [Gm.memo]
    cases e : C r with
    | some s => simp only [resF, ov, e, Option.getD_some, union_eq_left.2 (c r s e)]; exact ih _ m (by omega) C R D c
    | none =>
      obtain _ | m := m; omega
      rw [← pr_equiv (Fin.consEquiv fun _ => Sd), pr_avg, pr_eq, av_upd r, av_comm]
      refine congrArg av (funext fun s => ?_)
      have u : ∀ κ, ov (update κ r s) C = ov κ (update C r s) := fun κ => funext fun y => by by_cases v : y = r <;> simp [ov, v, e]
      have v : ∀ κ, ov κ (update C r s) r = s := fun κ => by simp [ov]
      simp only [u, resF, v, ← pr_eq, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, res, Option.map_none, Option.elim]
      rw [ih _ m (by omega) _ (r :: R) _ fun y t w => by by_cases z : y = r; (subst z; simp at w; exact w ▸ subset_union_right); exact (c y t (by simpa [z] using w)).trans subset_union_left]
      congr! with _ _ y; by_cases z : y = r <;> simp [z]
theorem onlyF_eq {i x'} (h : ∀ j ≠ i, x j = x' j) (A : GmN ι _ Rq Rl α) : S.onlyF x i A = S.onlyF x' i A := by
  induction A with
  | ret => rfl
  | ask _ _ ih => funext; simp only [onlyF, ih]
  | sign j r k ih | leak j k ih => funext; simp only [onlyF, ih]; exact if_ctx_congr Iff.rfl (fun _ => rfl) fun n => by rw [h j n]
theorem resF_of {ω a} {k : β → Gm Rq Rl α} (p) : ∀ D, S.resF ω a (Gm.of k p) D = S.resF ω a (k (p.run (ro.ans ω))) (ro.log ω p D) := by
  induction p with
  | ret => exact fun _ => rfl
  | ask _ _ ih => exact fun _ => ih _ _
theorem gameF_sub {ω} (A : GmN ι _ Rq Rl α) : ∀ R L D0 D, let P := S.gameF x A R L D0; let y := P.run (ro.ans ω); L ⊆ y.2.2.1 ∧ (D0 ⊆ D → y.2.2.2 ⊆ ro.log ω P D) := by
  induction A with
  | ret => exact fun _ _ _ _ => ⟨fun _ => id, id⟩
  | ask _ _ ih => exact fun _ _ _ _ => (ih ..).imp_right fun h u => h (insert_subset_insert _ u)
  | sign j r k ih => intro R L D0 D; simp only [gameF]; rw [run_bnd, Ideal.log_bnd]; exact (ih ..).imp_right fun h u => h (u.trans (Ideal.sub_log ..))
  | leak _ _ ih => exact fun _ _ _ _ => (ih ..).imp_left fun h _ m => h (.tail _ m)
theorem capF {φ d a n} {A : GmN ι _ Rq Rl α} (o : ∀ x r k, Only φ (S.run x r k) d) (h : A.Bd a n) : (∀ i D, (S.onlyF x i A D).Bd (a + n * d) n) ∧ ∀ R L D, Only (fun _ => True) (S.gameF x A R L D) (a + n * d) := by
  induction h with
  | ret => exact ⟨fun _ _ => .ret, fun _ _ _ => .ret⟩
  | ask _ ih => rw [add_right_comm]; exact ⟨fun _ _ => .ask fun _ => (ih _).1 .., fun _ _ _ => .ask trivial fun _ => (ih _).2 ..⟩
  | leak _ ih => exact ⟨fun _ _ => by rw [onlyF]; split; exacts [.ret, (ih _).1 ..], fun _ _ _ => (ih _).2 ..⟩
  | sign _ ih =>
    rw [Nat.succ_mul, ← add_assoc]
    refine ⟨fun _ _ => ?_, fun _ _ _ => ((o ..).mono (fun _ _ => trivial) le_rfl).bind fun _ => (ih _).2 ..⟩
    rw [onlyF]; split; exacts [.sign fun _ => ((ih _).1 ..).le (by omega) le_rfl, ((o ..).of fun _ => (ih _).1 ..).le le_rfl (by omega)]
variable {F : Key → Tk} {nm opn pt} {p ε : ℝ} {l : ℕ} (o : S.OK F nm opn pt p l)
include o
theorem linkF {ω i} (A : GmN ι _ Rq Rl α) : ∀ R L D0 D D', let P := S.gameF x A R L D0; let y := P.run (ro.ans ω); let z := S.resF ω (x i) (S.onlyF x i A D0) D'
    i ∉ y.2.2.1 → S.Rec i R D D' → z.1 = y.2.2.2 ∧ S.Rec i y.2.1 (ro.log ω P D) z.2 := by
  induction A with
  | ret => exact fun _ _ _ _ _ _ u => ⟨rfl, u⟩
  | ask _ _ ih => exact fun _ _ _ _ _ e u => ih _ _ _ _ _ _ e ⟨insert_subset_insert _ u.1, (forall_mem_insert ..).2 ⟨.inl (mem_insert_self ..), fun e m => (u.2 e m).imp mem_insert_of_mem (·.mono (fun _ => id) (subset_insert ..))⟩⟩
  | leak j k ih => intro R L D0 D D' _ _ z e u; rw [show z = _ from congrArg (S.resF ω _ · _) (if_neg fun v : j = i => e ((gameF_sub (k _) _ _ _ D).1 (v ▸ .head _)))]; exact ih _ _ _ _ _ _ e u
  | sign j r k ih =>
    intro R L D0 D D'; simp only [gameF, onlyF]; rw [run_bnd, Ideal.log_bnd]; intro e u
    have w := fun E (s : D ⊆ E) e m => (u.2 e m).imp_right (·.mono (R' := (∃ q, (i, q) ∈ (j, r) :: R ∧ S.lab q = ·)) (fun _ => .imp fun _ => .imp_left (.tail _)) s)
    split
    · subst j
      have v := run_ok o ω (x i).1 r ((x i).2 r)
      rw [resF, ← v.1]
      refine ih _ _ _ _ _ _ e ⟨union_subset (u.1.trans (Ideal.sub_log ..)) (v.2 D).1, fun e m => ((v.2 D).2 e m).elim (fun m => ?_) fun m => .inr ?_⟩
      exacts [(mem_union.1 m).elim (fun m => (w _ (Ideal.sub_log ..) e m).imp_left (mem_union_left _)) fun m => .inl (mem_union_right _ m), m.mono (fun _ z => ⟨r, .head _, z⟩) Subset.rfl]
    · rw [resF_of]
      refine ih _ _ _ _ _ _ e ?_
      rw [Ideal.log_cup, Ideal.log_cup _ _ _ D']
      exact ⟨union_subset_union_left u.1, fun e m => (mem_union.1 m).elim (fun m => (w _ subset_union_left e m).imp_left (mem_union_left _)) fun m => .inl (mem_union_right _ m)⟩
variable {R : ℕ → Fm β W} {G : ℕ} (key : ℕ → W → Key)
attribute [local irreducible] Ideal.log gameF onlyF resF Ideal.Pr pr Fm.dec OP.run Sig.Col Ln.Know in
/-- euf for devices with no state: a calls and n requests in all, d calls a run -/
theorem eufF [Nonempty β] (p0 : 0 ≤ p) (e0 : 0 ≤ ε) (k : ∀ g < G, (R g).OK ε) {φ d a n} (b : ∀ x r k, Only φ (S.run x r k) d) {A : _ → GmN ι _ Rq Rl α} (h : ∀ e, (A e).Bd a n) : let Q := a + n * d
    pr (fun z : (ι → Key × (Rq → Sd)) × ro.Ω => let P := S.gameF z.1 (A fun j => F (z.1 j).1) [] [] ∅; let y := P.run (ro.ans z.2); ¬ Good R G S.lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 y.2.2.2 (ro.log z.2 P ∅)) ≤
    Q * (G * ε) + 3 / 2 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * Q + n * l) * p + Fintype.card Tk * (G * Q : ℕ) / Fintype.card Key) := by
  intro Q; let P := fun z : ι → Key × (Rq → Sd) => S.gameF z (A fun j => F (z j).1) [] [] ∅
  have q : ∀ z ω, ((P z).calls (ro.ans ω)).length ≤ Q := fun _ _ => ((capF b (h _)).2 ..).len _
  have v : ∀ z ω, ((P z).run (ro.ans ω)).2.2.2 ⊆ ro.log ω (P z) ∅ := fun _ _ => (gameF_sub _ _ _ _ ∅).2 Subset.rfl
  let gs := fun y : Finset Ent × Finset Ent => (List.range G ×ˢ y.1.toList.take Q).map fun x => key x.1 ((R x.1).dec y.2 x.2 (epsilon ((R x.1).Acc y.1 x.2)))
  refine (pr_or (p := fun z => let D := ro.log z.2 (P z.1) ∅; ¬ (¬ sig.Col (· ∈ D) ∧ ∀ g < G, (R g).N.Know (R g).V (fun x T a => (R g).Rel x ((R g).ex x T a)) D))
    (q := fun z => ∃ i, (z.1 i).1 ∈ gs (S.resF z.2 (z.1 i) (S.onlyF z.1 i (A fun j => F (z.1 j).1) ∅) ∅)) fun z u => or_iff_not_imp_left.2 fun c => by_contra fun x => u ⟨v .., fun g l e w s => ⟨?_, fun j m t d => x ⟨j, ?_⟩⟩⟩).trans
    (add_le_add (pr_prod (by positivity) fun z => (Pr_eq ro _).trans_le (knowB (fun g => (R g).N) (fun g l => (k g l).safe) e0 _ (q z))) ((pr_mix _).trans_le ((av_le fun f0 => pr_any fun i => pr_upd i fun z => ?_).trans (av_const _).le)))
  rotate_left
  · have := (not_not.1 c).2 g l; have s := s.mono (v ..); unfold Ln.Know at this; unfold Fm.dec; exact this _ _ _ _ s.1 s.2.1 s.2.2
  · obtain ⟨y1, y2⟩ := linkF (ω := z.2) o (A fun j => F (z.1 j).1) [] [] ∅ ∅ ∅ m ⟨Subset.rfl, fun _ => .inl⟩; have c := (not_not.1 c).1
    refine List.mem_map.2 ⟨(g, e), List.mem_product.2 ⟨List.mem_range.2 l, ?_⟩, ?_⟩ <;> rw [y1]
    · rw [List.take_of_length_le ((length_toList _).trans_le ((card_le_card (v ..)).trans ((log_card ..).trans ((zero_add _).trans_le (q ..)))))]; exact mem_toList.2 s.2.1
    · rw [((epsilon_spec ⟨w, s⟩).mono (v ..)).uniq c (s.mono (v ..)), ← Fm.dec_cut (k g l) c y2.1 y2.2 fun ⟨r, a, b⟩ => t r a b]; exact d
  let B := fun e => S.onlyF z i (A (update (fun j => F (z j).1) i e)) ∅
  refine le_trans (le_of_eq ?_) (same (gs := fun y => gs (y.1, y.2.2)) (A := fun e => (B e).memo fun _ => none) o p0
    (fun _ => by rw [List.length_map, List.length_product, List.length_range]; exact Nat.mul_le_mul_left _ (List.length_take_le ..)) (fun e => ((capF b (h _)).1 ..).memo _) f0)
  refine .trans (congrArg pr (funext fun y => ?_)) ((pr3 fun a κ f => a ∈ gs (S.resF (mix f0 f) (a, κ) (B (F a)) ∅)).trans (.trans (congrArg av (funext fun a => congrArg av (funext fun f =>
    fresh (E := (a ∈ gs ·)) ((capF b (h _)).1 ..) n le_rfl (fun _ => none) [] ∅ nofun))) (pr3 fun a t f => ∃ y, S.res (mix f0 f) a ((B (F a)).memo fun _ => none) (.ofFn t) [] ∅ = some y ∧ a ∈ gs (y.1, y.2.2)).symm))
  simp only [update_self]
  rw [show (fun j => F (update z i y.1 j).1) = update (fun j => F (z j).1) i (F y.1.1) from funext fun j => by simp only [update_apply]; split <;> rfl, onlyF_eq (x' := z) fun j n => update_of_ne n ..]
end Sgn
noncomputable instance fR : Fintype Req := .ofInjective (fun r => (LedgerRules.ChainCircuits.encW r.f, LedgerRules.ChainCircuits.encW r.al, r.nu)) fun _ _ e => congrArg (fun x : Leaf.Dg × Leaf.Dg × Leaf.Dg => (⟨LedgerRules.ChainCircuits.decW x.1, LedgerRules.ChainCircuits.decW x.2.1, x.2.2⟩ : Req)) e
end TowerProofs.SqueezeOracle
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
attribute [-instance] Sigma.instDecidableEqSigma instDecidableEqSigma
attribute [local irreducible] fK fD fR pr Sgn.gameF okD SqueezeOracle.all priv Fm.Acc Fm.dec OP.run Ideal.log
theorem goodX {ι B c net chid m φ G a L D0 f} {D : Finset Ent} {U : List (ι × Σ _ : B, TowerProofs.SqueezeOracle.Req)} (r : ∀ e ∈ D, SQ.cell f e.1 = e.2) (g : SqueezeOracle.Good (fmB c net chid m ∘ φ) G (encW ·.2.f) (fun _ => askB m) a U L D0 D) : GoodX a (U.map fun x => (x.1, x.2.2)) L c net chid m φ G D0 D :=
  ⟨⟨f, fun e m => r e (g.1 m)⟩, g.imp_right fun g j a e y b => (g j a e y b).imp_right fun w i s v => w i s fun _ x => v _ (List.mem_map_of_mem x)⟩
attribute [local irreducible] SqueezeOracle.Good GoodX
/-- THE STEP. A request is (b, f, al, nu); b names format, build and draw, all at A's will; k is a uniform function of device and request; a leak shows ask and function -/
theorem step_F {ι B α : Type} [Fintype ι] [Fintype B] {c net chid m φ G a n l d} {κ : B → CompiledCircuits.BlakeRowVerifier.Par × ℕ} (t : okD c net chid m = true) (y : ∀ g < G, (c.at (φ g).1).lay = true)
    (k : ∀ b, okD (κ b).1 net chid (κ b).2 = true ∧ priv (κ b).1 ≤ l ∧ SqueezeOracle.all (κ b).1 ≤ d) {A : _ → GmN ι _ _ _ α} (h : ∀ e, (A e).Bd a n) : let S := Sgn.sum fun b => (signerB (κ b).1 net chid (κ b).2).sgn; let Q := a + n * d
    pr (fun z : (ι → _ × ((Σ _ : B, TowerProofs.SqueezeOracle.Req) → _)) × ro.Ω => let P := S.gameF z.1 (A fun j => tkB net chid (z.1 j).1) [] [] ∅; let y := P.run (ro.ans z.2)
      ¬ GoodX (fun j => (z.1 j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (ro.log z.2 P ∅)) ≤
    Q * (G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * Q + n * l) * (1 / 2 ^ 384) + G * Q / 2 ^ 256) := by
  intro S Q; have u := t; unfold okD at u; simp only [Bool.and_eq_true] at u
  obtain ⟨_, _, _, o⟩ := Sgn.sum_ok (F := tkB net chid) (l := l) _ (by positivity) fun b => ⟨_, _, _, (Dev.sgn_ok (signerB_ok (k b).1)).le (by have := (k b).2.1; unfold priv at this; exact this)⟩
  have := Sgn.eufF (R := fmB c net chid m ∘ φ) (φ := fun _ => True) (d := d) o (fun _ => askB m) (by positivity) (by positivity) (fun g l => fmB_ok u.1.1 u.2.1 (y g l)) (fun a r s => by
    rw [Sgn.sum_run fun b => (signerB (κ b).1 net chid (κ b).2).sgn]; exact ((run_only (k r.1).1 a r.2 s).bind (m := 0) fun _ => .ret).mono (fun _ => id) ((zero_add _).trans_le (k _).2.2)) h
  rw [Fintype.card_prod, cD, Nat.cast_mul (2 ^ 256)] at this; dsimp only at this
  rw [mul_div_mul_left _ _ (by positivity), Nat.cast_mul G, Nat.cast_pow, Nat.cast_ofNat] at this
  exact le_trans (pr_mono fun z => mt fun g => goodX (fun e m => ro.log_gr _ _ _ (fun _ m => (notMem_empty _ m).elim) e m) g) this
#print axioms step_F
end LedgerRules.RecursiveRows.RecursiveSoundness
